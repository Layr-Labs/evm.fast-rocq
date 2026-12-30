From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0001 ProofBatch0002 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0068 ProofBatch0154 ProofBatch0041 ProofBatch0044 ProofBatch0043 ProofBatch0020 ProofBatch0042 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0024 ProofBatch0023 ProofBatch0038 ProofBatch0013 ProofBatch0003 ProofBatch0076 ProofBatch0155 ProofBatch0172 ProofBatch0012 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0009 ProofBatch0029 ProofBatch0051 ProofBatch0087 ProofBatch0118 ProofBatch0163 ProofBatch0171 ProofBatch0158 ProofBatch0170 ProofBatch0077 ProofBatch0061 ProofBatch0045 ProofBatch0084 ProofBatch0022 ProofBatch0075 ProofBatch0050 ProofBatch0034 ProofBatch0157 ProofBatch0058 ProofBatch0156 ProofBatch0120 ProofBatch0119 ProofBatch0159 ProofBatch0039 ProofBatch0060 ProofBatch0047 ProofBatch0031 ProofBatch0040 ProofBatch0035 ProofBatch0049 ProofBatch0037 ProofBatch0036 ProofBatch0139 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0054 ProofBatch0085 ProofBatch0067 ProofBatch0112 ProofBatch0105 ProofBatch0093 ProofBatch0078 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0134 ProofBatch0115 ProofBatch0126 ProofBatch0130 ProofBatch0111 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0138 ProofBatch0150 ProofBatch0103 ProofBatch0073 ProofBatch0063 ProofBatch0055 ProofBatch0065 ProofBatch0131 ProofBatch0129 ProofBatch0125 ProofBatch0070 ProofBatch0113 ProofBatch0046 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0053 ProofBatch0071 ProofBatch0091 ProofBatch0132 ProofBatch0089 ProofBatch0140 ProofBatch0059 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0127 ProofBatch0124 ProofBatch0097 ProofBatch0116 ProofBatch0133 ProofBatch0106 ProofBatch0135 ProofBatch0142 ProofBatch0094 ProofBatch0141 ProofBatch0152 ProofBatch0153 ProofBatch0083 ProofBatch0066 ProofBatch0030 ProofBatch0148 ProofBatch0064 ProofBatch0164 ProofBatch0015 ProofBatch0016 ProofBatch0160 ProofBatch0162 ProofBatch0048 ProofBatch0027 ProofBatch0161 ProofBatch0146 ProofBatch0151 ProofBatch0128 ProofBatch0099 ProofBatch0100 ProofBatch0121 ProofBatch0147 ProofBatch0145 ProofBatch0169 ProofBatch0167.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop pan_simp pan_globals pan_to_crep crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceDeclarations SourceOrder SourceFacts SourceAllocation.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Lia ZArith FunctionalExtensionality.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission BaselineCertificate.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.cakeml.compiler.backend.semantics Require targetProps targetSem.
From Galette.cakeml.semantics.proofs Require semanticsProps.
Module Qdrf.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb QFS Qdre.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Section Here.
Context {F:Type}.
Variables C Extra:N.
Local Abbreviation once:=(@YWS F C Extra).
Lemma Ylo7 key sh e q n(s:state 64 F):(forall v,eval s e=Some v ->once(set_var key v s)q n) ->mapped s ->has_heap s ->once s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+spare Extra o+C*room s);lia|exact G].
Qed.
Lemma seq_here p q a b(s:state 64 F):once s p a ->(forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->once u q b) ->mapped s ->has_heap s ->once s(Seq p q) (1+(a+b)).
Proof.
intros P Q M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof P as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+spare Extra(Some z)+C*room s);lia|exact Y].
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes spare spared]in X.
destruct(Q u ltac:(first[exact L|reflexivity]) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+spare Extra r+C*room s);lia|exact Y2].
Qed.
Lemma Ylo8 key sh f args q a b(s:state 64 F):
(forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylo1 C Extra(set_locals ls(dec_clock s))body a) ->
(forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact B|reflexivity])Mz(Y eq_refl)o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma Ylo9 key sh f args q a b(s:state 64 F):
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->@Yci F YI body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->
(forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Ok Q M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YgT _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:@Yci F YI body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body(set_locals ls(dec_clock s))_ _ _ M Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact Bd|reflexivity])Mz Y o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Here.
End Qdrf.
Module Qdrg.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3 Qdrb Qdrc.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM Qfg QeO QdPz Qdmh Qdpj Qdrd Qdre Qdrf QcFG Qa7j QqL.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Definition YI6:N:=251658240.
Definition Yyl:N:=Eval vm_compute in record_step.
Definition YloA:N:=Eval vm_compute in 1000+count_steps YI6+540*YI6.
Lemma YloB k(n len:word 64):w2n len<=YI6 ->w2n n<=w2n len ->k<=1000+count_steps(w2n len)+540*w2n n ->k<=YloA.
Proof.
intros Len Hn Hk;pose proof(count_mono(w2n len)YI6 Len)as C;pose proof(N.le_trans _ _ _ Hn Len)as Nn.
assert(Eq:YloA=1000+count_steps YI6+540*YI6)by(vm_compute;reflexivity);rewrite Eq.
generalize dependent(count_steps YI6);generalize dependent YI6;intros;lia.
Qed.
Section ListLoop.
Context {F:Type}.
Variables(row:prog 64) (width gain cheap dear rate:N).
Definition YloC:=While Yb99 row.
Definition YloD:=DecCall(strlit "lst")(Comb[One;One])(strlit "rlp_list_to_slices")[Var Local(strlit "p");Var Local(strlit "len")]
(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YE3;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YloC Y5j))).
Definition standing(hp fp sp arr cnt recs i:word 64)lo hi(s:state 64 F):Prop:=mapped s/\YaK s hp fp sp/\Ybz hp fp sp/\Ya s(strlit "recs")recs/\Ya s(strlit "i")i/\
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) /\YsT s arr(w2n cnt)lo hi/\
hi<=w2n arr/\w2n arr+w2n cnt*16<=w2n recs/\w2n recs+w2n cnt*width<=w2n hp.
Hypothesis Short:width<=120.
Hypothesis Gain:1<=gain.
Hypothesis Ordinary:ordinary_or_raise row=true.
Hypothesis Alloc_floor:floor_ok(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YE3;panLang.Const(n2w width)]]panLang.Skip)=true.
Hypothesis Floor:floor_ok row=true.
Hypothesis Keeps_recs:QaO.framed(strlit "recs")row=true.
Hypothesis Keeps_lst:QaO.framed(strlit "lst")row=true.
Hypothesis Stride:nested_stride(strlit "i")row=Some 1.
Hypothesis Row_cost:forall hp fp sp arr cnt recs i lo hi s t k,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->hi-lo<=YI6 ->evaluate(row,s)=(None,t) ->source_work YI row s=Some k ->k<=cheap.
Hypothesis Row_keeps:forall hp fp sp arr cnt recs i lo hi s t,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->evaluate(row,s)=(None,t) ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\(forall a,w2n a+8<=w2n recs ->memory t a=memory s a).
Hypothesis Row_dear:@Yci F YI row dear.
Hypothesis Dear:dear<=cheap+Yyl.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(row,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+gain<=room s.
Hypothesis Rate:YI YloC+cheap<=rate*gain.
Lemma YloE(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s Yb99=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold Yb99,YE3 in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Definition stand lo hi(s:state 64 F):=exists hp fp sp arr cnt recs i,standing hp fp sp arr cnt recs i lo hi s.
Theorem loop_paid lo hi s:hi-lo<=YI6 ->stand lo hi s ->has_heap s ->YWS rate Yyl s YloC(2*YI YloC+cheap).
Proof.
intros Len St H.
refine(Ylo5 0 Yyl rate gain Yb99 row cheap(stand lo hi)Floor Gain Rate _ _ s St _ H).
- intros u v(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz.
destruct St' as(M' &P&O&R&I&L&D&Rest).
pose proof(YloE u i arr cnt v I L G Nz)as Lt.
apply Ylo4;[exact Floor|exact M|exact Hu|];intros r t k E Nt W0.
pose proof(Yun row Ordinary _ _ _ E)as Exit.
destruct r as[o|];[|cbn[spare];pose proof(Row_cost hp fp sp arr cnt recs i lo hi(dec_clock u)t k(conj M'(conj P(conj O(conj R(conj I(conj L(conj D Rest)))))))Lt Len E W0);lia].
pose proof(Row_dear(dec_clock u)_ _ _ M E Nt W0);destruct o;cbn[QfN.YaBb]in Exit;try contradiction;cbn[spare];lia.
- intros u v r z(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz E Res.
split;[exact(Shrinks(dec_clock u)r z M Hu E Res)|].
destruct St' as(M' &P&O&R&I&L&D&B0&B1&B2).
pose proof(YloE u i arr cnt v I L G Nz)as Lt.
pose proof(Yun row Ordinary _ _ _ E)as Exit.
destruct Res as[->| ->];[|destruct Exit].
assert(Sd:standing hp fp sp arr cnt recs i lo hi(dec_clock u))by exact(conj M'(conj P(conj O(conj R(conj I(conj L(conj D(conj B0(conj B1 B2))))))))).
destruct(Row_keeps hp fp sp arr cnt recs i lo hi(dec_clock u)z Sd Lt E)as(next&Pz&Oz&Grow&Mem).
exists next,fp,sp,arr,cnt,recs,(i+n2w 1)%w.
pose proof(w2n_lt hp)as Fit.
split;[exact(YQ _(dec_clock u)_ _ E M)|split;[exact Pz|split;[exact Oz|split;[|split;[|split;[|split;[|split;[exact B0|split;[exact B1|lia]]]]]]]]].
+unfold Ya;rewrite(QaO.Ybi _ row Keeps_recs _ _ _ E Logic.I);exact R.
+pose proof(YhO(strlit "i")row 1 Stride(dec_clock u)i I)as Next;rewrite E in Next;exact Next.
+rewrite(QaO.Ybi _ row Keeps_lst _ _ _ E Logic.I);exact L.
+apply(descriptors_frame(dec_clock u)z arr(w2n cnt)lo hi D ltac:(lia));intros a A B;apply Mem;lia.
- destruct St as(? & ? & ? & ? & ? & ? & ? & (M&_));exact M.
Qed.
Definition YloF:N:=YI YloD+(YloA+(20+(84+(20+(1+((2*YI YloC+cheap)+YI Y5j)))))).
Lemma YloG(s:state 64 F)p len:mapped s ->has_heap s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YI6 ->Ylo1 rate Yyl s(Yi guestFn_rlp_list_to_slices)YloA.
Proof.
intros M H P L Ls Len;apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
pose proof(slices_price F _ _ _ _ M E Nt W0)as Any.
assert(Dr:slices_cost<=Yyl)by(vm_compute;discriminate).
destruct r as[[]|];cbn[spared];try lia.
pose proof(run_paid F _ _ _ _ _ s t[ValWord p;ValWord len]_ k(fun _ k=>k<=YloA)(Ylnk F)slices_lookup M Ls eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hn Hk=>YloB k n len Len Hn Hk))E W0)as Q;cbv beta in Q;lia.
Qed.
Lemma YloH:forall ps body rt,FLOOKUP Yh(strlit "alloc")=Some(ps,(body,rt)) ->@Yci F YI body 84.
Proof. intros ps body rt D;refine(YamQ _ _ _ _ _ D _);vm_compute;reflexivity. Qed.
Lemma YloI(s:state 64 F):mapped s ->has_heap s ->YWS rate Yyl s Y5j(YI Y5j).
Proof.
intros M H;apply Ylo4;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold Y5j in*;rewrite Ya7 in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Theorem YloJ hp fp sp p len(s:state 64 F):mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YI6 ->has_heap s ->YWS rate Yyl s YloD YloF.
Proof.
intros M P0 O0 Ps Ls Lim Len H.
assert(Arg:forall vs,extra.OPT_MMAP(eval s)[Var Local(strlit "p");Var Local(strlit "len")]=Some vs ->vs=[ValWord p;ValWord len]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-;reflexivity. }
refine(Y74 _ _ _ _ _ _(Ylo8 rate Yyl(strlit "lst")_ _ _ _ YloA(20+(84+(20+(1+((2*YI YloC+cheap)+YI Y5j)))))s _ _ M H)_);[| |unfold YloF,YloD;apply N.le_refl].
- intros vs pc ls rt A L;rewrite(Arg vs A)in L.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch goal with|-Ylo1 _ _ ?st _ _=>refine(YloG st p len M H _ _ eq_refl Len)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros vs pc ls rt sl mid A L Call Mm Hm;rewrite(Arg vs A)in L;clear vs A Arg.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")p)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycnl c0 mid hp fp sp p len sl M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBF c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord&_).
injection Sl as<-.
lazymatch goal with|-YWS _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yh)by exact(proj1 Mm).
assert(Cnt:eval bound YE3=Some(ValWord n))by(unfold bound,YE3;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Arg:forall vs,extra.OPT_MMAP(eval bound)[Panop Mul[YE3;panLang.Const(n2w width)]]=Some vs ->vs=[ValWord(n*n2w width)%w]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;rewrite Cnt in A;injection A as<-;reflexivity. }
refine(Y74 _ _ _ _ _ _(Ylo9 rate Yyl(strlit "recs")_ _ _ _ 84(20+(1+((2*YI YloC+cheap)+YI Y5j)))bound _ _ _ Mm Hm)_);
[| | |assert(YI(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YE3;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YloC Y5j)))<=20)by(unfold YE3,YI;cbn[operand_steps List.fold_right];lia);lia].
+exact YloH.
+exact Alloc_floor.
+intros vs pc ls rt rv z A L Alloc Mz Hz;rewrite(Arg vs A)in L;rewrite C in L.
set(q:=Yab hp(n2w(w2n n*16)))in*.
destruct(YzZ _ _ _ _(dec_clock bound)z q fp sp rv C At Ord L Alloc)as(-> &Room&Ptr&Ok&AllocMem).
lazymatch goal with|-YWS _ _ ?st _ _=>set(st1:=st)in*end.
refine(Y74 _ _ _ _ _ _(Ylo7 rate Yyl _ _ _ _(1+((2*YI YloC+cheap)+YI Y5j))st1 _ Mz Hz)_);
[|assert(Sd:YI(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YloC Y5j))<=20)by(unfold YI;cbn[operand_steps];lia);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YWS _ _ ?st _ _=>set(entry:=st)in*end.
assert(Size:w2n(n*n2w width)%w=w2n n*width).
{ change(w2n n<=1944059872)in Bnd;assert(Wd:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold word_mul;rewrite Wd,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;nia. }
rewrite Size in Room.
refine(seq_here rate Yyl YloC Y5j _ _ entry _ _ Mz Hz).
*refine(loop_paid(w2n p)(w2n p+w2n len)entry ltac:(lia)_ Hz).
exists(Yab q(n*n2w width)%w),fp,sp,hp,n,q,(n2w 0).
split;[exact Mz|split;[exact Ptr|split;[exact Ok|split;[|split;[|split;[|split;[|split;[exact Lim|split;[exact Start|exact Room]]]]]]]]].
-- unfold entry,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold YsT,descriptor in*;change(memory entry)with(memory z);rewrite AllocMem;exact D0.
*intros u _ Mu Hu;exact(YloI u Mu Hu).
Qed.
End ListLoop.
End Qdrg.
Module Qdrh.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw QwV QdIs QdYP QdYS QdYU Qdmh Qdph Qdpi Qdo3 Q5N Qir Qa7a Qa7c QmS QcFF Qdrb Qdrc.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Definition YloK n:N:=6000+count_steps n+(540+key_step)*n.
Definition blob_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>(forall k,kx k) /\
forall v w' k,k<=YloK(w2n n) ->kr v w' k|_=>False end.
Definition YloL(E:env)n c a0(l:env)(_:world)(a:N):Prop:=exists j:word 64,w2n j<=w2n(n:word 64) /\l=upd(strlit "i")(ValWord j)E/\a<=a0+c*w2n j.
Theorem YloM F:@spec_ok F(strlit "decode_blob_hashes")blob_spec.
Proof.
apply(body_ok F row_specs 60 _ _ _ _ _(row_specs_ok F)hashes_decl eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[a0]|?|? ?][|[[n]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_decode_blob_hashes,row_specs;cbn[Yi body].
freed Hx.
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(strlit "lst",panSem.RStruct[_;panSem.Val(Word ?m)])]=>assert(Few:w2n m<=w2n n)by assumption;assert(Start:a<=2000+count_steps(w2n n)+540*w2n m)by(unfold after in*;lia);revert Start;generalize a;intros a1 Start;apply(Yfm(YloL E m key_step a1));[exists(n2w 0);split;[change(w2n(n2w 0:word 64))with 0;lia|split;[reflexivity|lia]]|]end end.
intros l u b(j&Lj& -> &Pay);match type of Lj with _<=w2n ?x=>rename x into m end;reduce;split;[apply Hx|split;intro G].
all:freed Hx.
1:{ tests;assert(E:w2n(j+n2w 1)%w=w2n j+1)by(apply YkRY;pose proof(Ymh m);lia).
exists(j+n2w 1)%w;split;[rewrite E;lia|split;[reflexivity|rewrite E;unfold after,key_step in*;lia]]. }
all:apply Hr;unfold after,YloK,key_step in*;clear -Few Pay Start Lj;nia.
Qed.
End Qdrh.
Module Qdri.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw QwV QdIs QdYP QdYS QdYU Qdmh Qdph Qdpi Qdo3 Q5N Qir Qa7a Qa7c QmS QcFF Qdrb Qdrc.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Local Transparent Yh guestAst.
Lemma YloN:YlN(strlit "tx_to_item") [(strlit "arr",One);(strlit "i",One)] (Yi guestFn_tx_to_item)One.
Proof. look_up. Qed.
Lemma YloO:YlN(strlit "tx_bytes_item") [(strlit "arr",One);(strlit "i",One)] (Yi guestFn_tx_bytes_item) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yh guestAst.
Theorem YloP F:@spec_ok F(strlit "tx_to_item") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)YloN eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_to_item,item_specs;cbn[Yi body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem YloQ F:@spec_ok F(strlit "tx_bytes_item") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)YloO eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_bytes_item,item_specs;cbn[Yi body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Lemma YloR F:@Yci F YI(Yi guestFn_tx_list_item)field_cost.
Proof.
refine(YsU F item_specs 60 _(List.map strlit["arr";"i"])_(item_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
assert(Hr:forall v w' k,k<=field_cost ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_tx_list_item,item_specs;cbn[Yi body].
all:iwalk;unfold after,field_cost in*;first[apply Hx;lia|apply Hr;lia].
Qed.
Definition YloS:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_fail",fails 10)].
Lemma YloT F:@specs_ok F YloS.
Proof. apply specs_cons;[apply item_split_ok|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Lemma YloU F:@Yci F YI(Yi guestFn_rlp_decode_fully)field_cost.
Proof.
refine(YsU F YloS 60 _(List.map strlit["p";"len"])_(YloT F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
assert(Hr:forall v w' k,k<=field_cost ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_rlp_decode_fully,YloS;cbn[Yi body].
all:repeat first[progress iwalk|progress unfold fails];unfold after,field_cost in*;first[apply Hx;lia|apply Hr;lia].
Qed.
End Qdri.
Module Qdrj.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb QFS.
Import Qdre Qdrf QaN.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Section Walk.
Context {F:Type}.
Variables C Extra:N.
Local Abbreviation once:=(@YWS F C Extra).
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+c*room z<=rhs)end;cbn[spare];rewrite ?N.add_0_r;nia.
Lemma YloV key sh e q n(s:state 64 F):(forall v,eval s e=Some v ->sh=shape_of v ->once(set_var key v s)q n) ->mapped s ->has_heap s ->once s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+spare Extra o+C*room s);lia|exact G].
Qed.
Lemma YloW key sh f args q a b(s:state 64 F):
(forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylo1 C Extra(set_locals ls(dec_clock s))body a) ->
(forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->clock s<>0 ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact B|reflexivity])ltac:(congruence)ltac:(congruence)Z Mz(Y eq_refl)o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma YloX kind f args a(s:state 64 F):
(forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylo1 C Extra(set_locals ls(dec_clock s))body a) ->Yhm(panLang.Call kind f args)=true ->(forall dst h,kind<>Some(dst,Some h)) ->mapped s ->has_heap s ->once s(panLang.Call kind f args) (YI(panLang.Call kind f args)+a).
Proof.
intros P Pure Hd M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- assert(W0:Some(YI(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[settle C z|intros _;exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold Yhm in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[Yayz]in D;apply bool_decide_spec in D;congruence. }
destruct(YkgO low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[owed C _ ?u]=>assert(Au:YaJ(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkgP _ u Au)as Ru end.
split;[cbn[owed resumes spare spared];nia|intros _;eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;[exact(False_ind _(Hd _ _ eq_refl))| |].
all:injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)].
Qed.
Lemma YloY e p q a b(s:state 64 F):(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->once s p a) ->(eval s e=Some(ValWord(n2w 0)) ->once s q b) ->once s(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
rewrite<-?Ya7 in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(YaL YI q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q ltac:(apply bool_decide_spec in Z;subst w;first[exact G|reflexivity])_ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
- destruct(YaL YI p s)as[j J];rewrite J in W;injection W as<-.
destruct(P w ltac:(first[exact G|reflexivity])ltac:(intro Zw;rewrite(proj2(bool_decide_spec _)Zw)in Z;discriminate Z)_ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Definition leaf(p:prog 64):bool:=match p with panLang.Skip|panLang.Assign _ _ _|panLang.Store _ _|panLang.Raise _ _|panLang.Return _=>true|_=>false end.
Lemma leaf_here p(s:state 64 F):leaf p=true ->floor_ok p=true ->mapped s ->has_heap s ->once s p(YI p).
Proof.
intros L Ok M H;apply Ylo4;[exact Ok|exact M|exact H|];intros r t k E Nt W.
rewrite Ya7 in W;destruct p;try discriminate L;cbn[work_layer]in W;injection W as<-;lia.
Qed.
Definition entry_env(T:mlstring ->option N):=forall f n,T f=Some n ->forall(s:state 64 F)vs body ls rt,mapped s ->has_heap s ->lookup_code Yh f vs=Some(body,(ls,rt)) ->Ylo1 C Extra(set_locals ls(dec_clock s))body n.
Variable T:mlstring ->option N.
Variable Env:entry_env T.
Fixpoint walk(p:prog 64):option N:=match p with|Dec _ _ _ q=>match walk q with Some n=>Some(YI p+n)|None=>None end|Seq a b=>match walk a,walk b with Some x,Some y=>Some(1+(x+y))|_,_=>None end|If _ a b=>match walk a,walk b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end|DecCall _ _ f _ q=>match T f,walk q with Some x,Some y=>Some(YI p+(x+y))|_,_=>None end|panLang.Call(Some(_,None))f _=>if Yhm p then match T f with Some x=>Some(YI p+x)|None=>None end else None|_=>if leaf p&&floor_ok p then Some(YI p)else None end.
Theorem walk_ok p:forall n(s:state 64 F),walk p=Some n ->mapped s ->has_heap s ->once s p n.
Proof.
induction p;intros n0 st Q M H;cbn[walk]in Q;try solve[destruct(_&&_)%bool eqn:B in Q;[|discriminate Q];apply andb_true_iff in B as(B1&B2);injection Q as<-;exact(leaf_here _ st B1 B2 M H)].
- destruct(walk p)as[x|]eqn:W;[|discriminate Q];injection Q as<-;apply Ylo7;[|exact M|exact H];intros v _;exact(IHp x(set_var _ v st)eq_refl M H).
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(walk p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply seq_here;[exact(IHp1 x st eq_refl M H)|intros u _ Mu Hu;exact(IHp2 y u eq_refl Mu Hu)|exact M|exact H].
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(walk p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply YloY;[intros w _ _;exact(IHp1 x st eq_refl M H)|intros _;exact(IHp2 y st eq_refl M H)].
- destruct o as[[dst[h|]]|];try discriminate Q.
destruct(Yhm _)eqn:Wr;[|discriminate Q];destruct(T m)as[x|]eqn:Tm;[|discriminate Q];injection Q as<-.
apply YloX;[|exact Wr|intros d h Bad;discriminate Bad|exact M|exact H].
intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
- destruct(T m0)as[x|]eqn:Tm;[|discriminate Q];destruct(walk p)as[y|]eqn:W;[|discriminate Q];injection Q as<-.
apply Ylo8;[|intros vs body ls rt v z _ _ _ Mz Hz;apply(IHp y);[reflexivity|exact Mz|exact Hz]|exact M|exact H].
intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
Qed.
Variable mk:prog 64 ->bool.
Fixpoint spine(n:N)(p:prog 64):option N:=if mk p then Some n else match p with|Dec _ _ _ q=>match spine n q with Some x=>Some(YI p+x)|None=>None end|Seq a b=>match walk a,spine n b with Some x,Some y=>Some(1+(x+y))|_,_=>None end|DecCall _ _ f _ q=>match T f,spine n q with Some x,Some y=>Some(YI p+(x+y))|_,_=>None end|_=>None end.
Theorem spine_ok n p:forall m(s:state 64 F),spine n p=Some m ->mapped s ->has_heap s ->
(forall target u,caller_path mk target u p s ->mapped u ->has_heap u ->once u target n) ->once s p m.
Proof.
induction p;intros total st Q M H At;cbn[spine]in Q;match type of Q with context[mk ?q]=>destruct(mk q)eqn:Mk;[injection Q as<-;exact(At _ st(at_mark _ _ _ Mk)M H)|]end;try discriminate Q.
- destruct(spine n p)as[x|]eqn:W;[|discriminate Q];injection Q as<-;apply YloV;[|exact M|exact H];intros v V Sh.
apply(IHp x);[reflexivity|exact M|exact H|];intros tg u Path Mu Hu;exact(At tg u(after_dec _ _ _ _ _ _ _ _ _ Mk V Sh Path)Mu Hu).
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(spine n p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply seq_here;[exact(walk_ok p1 x st W1 M H)| |exact M|exact H];intros z E Mz Hz.
refine(IHp2 y z eq_refl Mz Hz _);intros tg u Path Mu Hu;exact(At tg u(after_seq _ _ _ _ _ _ _ Mk E Path)Mu Hu).
- destruct(T m0)as[x|]eqn:Tm;[|discriminate Q];destruct(spine n p)as[y|]eqn:W;[|discriminate Q];injection Q as<-.
apply YloW;[| |exact M|exact H].
+intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
+intros vs body ls rt v z A L E S1 S2 Ck Mz Hz;apply(IHp y);[reflexivity|exact Mz|exact Hz|];intros tg u Path Mu Hu.
exact(At tg u(after_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mk(ex_intro _ vs(conj A(conj L Ck)))E S1 S2 Path)Mu Hu).
Qed.
End Walk.
End Qdrj.
Module Qdrk.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3 Qdrb Qdrc.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM Qfg QeO QdPz Qdmh Qdpj Qdrd Qdre Qdrf QcFG Qa7j.
Import Qdrg Qdrh Qdri Qdrj QcFH Qa0b Qb3D QNL Qdph QqL.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Section Called.
Context {F:Type}.
Variable C:N.
Local Abbreviation called:=(@Ylo1 F C Yyl).
Lemma field_low:field_cost<=Yyl.
Proof. vm_compute;discriminate. Qed.
Lemma entry_facts f ps body sh vs b ls rt:FLOOKUP Yh f=Some(ps,(body,sh)) ->lookup_code Yh f vs=Some(b,(ls,rt)) ->b=body/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\List.map snd ps=List.map(shape_of(a:=64))vs.
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B;split;[reflexivity|split;[reflexivity|]].
clear -B;induction B as[|x y l m H _ IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]].
Qed.
Lemma YloZ f ps body sh n:FLOOKUP Yh f=Some(ps,(body,sh)) ->@Yci F YI body n ->floor_ok body=true ->forall(s:state 64 F)vs b ls rt,mapped s ->has_heap s ->lookup_code Yh f vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b n.
Proof.
intros D Fine Fl s vs b ls rt M H L;destruct(entry_facts _ _ _ _ _ _ _ _ D L)as(-> & -> &_).
apply call_split;[exact Fl|exact M|exact H|];intros r t k E Nt W0;lazymatch type of E with evaluate(_,?st)=_=>pose proof(Fine st r t k M E Nt W0)as Any end;lia.
Qed.
Lemma Yloa f ps body sh cheap:FLOOKUP Yh f=Some(ps,(body,sh)) ->@spec_ok F f(field field_cost cheap(fun _=>True)) ->floor_ok body=true ->cheap<=field_cost ->forall(s:state 64 F)vs b ls rt,mapped s ->has_heap s ->lookup_code Yh f vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b cheap.
Proof.
intros D Ok Fl Le s vs b ls rt M H L;destruct(entry_facts _ _ _ _ _ _ _ _ D L)as(-> & -> &Sh).
apply call_split;[exact Fl|exact M|exact H|];intros r t k E Nt W0;pose proof field_low as Low.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(Ok _ _ _ D st _ vs(fun k=>k<=field_cost)(fun _ _ k=>k<=cheap)M(YJf _ st)eq_refl Sh(conj(fun k Hk=>Hk)(fun v w' k Hk _ _=>Hk))_ _ _ E Nt W0)as Q end.
destruct r as[[]|];cbn[spared];cbv beta iota in Q;try lia;destruct Q as(? &_&Q);lia.
Qed.
Definition clear_cost:N:=2590459777786.
Definition Ylob:list(mlstring*N):=[(strlit "memzero",clear_cost);(strlit "tx_scalar_word",5000);(strlit "tx_scalar_u256",12000);(strlit "tx_fixed_bytes",2000);
(strlit "tx_to_item",2000);(strlit "tx_bytes_item",2000)].
Definition fields(f:mlstring):option N:=match List.find(fun x=>bool_decide(fst x=f))Ylob with Some x=>Some(snd x)|None=>None end.
Local Transparent Yh guestAst.
Lemma clear_decl:exists ps body sh,FLOOKUP Yh(strlit "memzero")=Some(ps,(body,sh)) /\floor_ok body=true.
Proof. do 3 eexists;split;vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Theorem Yloc:@entry_env F C Yyl fields.
Proof.
intros f n Q s vs b ls rt M H L;unfold fields,Ylob in Q;cbn[List.find fst snd]in Q.
repeat match type of Q with context[bool_decide(?x=f)]=>destruct(bool_decide(x=f))eqn:Eq;[apply bool_decide_spec in Eq;subst f;injection Q as<-|clear Eq]end;[..|discriminate Q].
- destruct clear_decl as(ps&body&sh&D&Fl);refine(YloZ _ _ _ _ _ D _ Fl s vs b ls rt M H L);refine(YamQ _ _ _ _ _ D _);vm_compute;reflexivity.
- refine(Yloa _ _ _ _ _ scalar_word_decl(scalar_word_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yloa _ _ _ _ _ scalar_wide_decl(scalar_wide_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yloa _ _ _ _ _ fixed_item_decl(fixed_item_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yloa _ _ _ _ _ YloN(YloP F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yloa _ _ _ _ _ YloO(YloQ F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
Qed.
 
Definition Ylod:N:=Eval vm_compute in 1300+count_steps YI6.
Definition Yloe:N:=Eval vm_compute in YloK YI6.
Definition Ylof(v:panSem.v 64)(k:N):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>k<=1300+count_steps(w2n n)|_=>True end.
Definition Ylog(v:panSem.v 64)(k:N):Prop:=match v with panSem.RStruct[panSem.Val(Word f);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _)]=>k<=1100+Ylis f n|_=>True end.
Lemma Yloh(s:state 64 F)arr idx p n lo hi vs b ls rt:mapped s ->has_heap s ->vs=[ValWord arr;ValWord idx] ->descriptor s arr idx p n ->lo<=w2n p ->w2n p+w2n n<=hi ->hi<dimword 64 ->hi-lo<=YI6 ->lookup_code Yh(strlit "tx_list_item")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b Ylod.
Proof.
intros M H ->Ds Lo Hi Top Len L;destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(-> & -> &Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(YloR F st r t k M E Nt W0)as Any end;pose proof field_low as Low;destruct r as[[]|];cbn[spared];try lia.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(I:Ya entry(strlit "i")idx)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhnL entry t arr idx p n hi v M A I Ds Hi Top E)as(a&m& -> &P1&P2).
pose proof(run_paid F _ _ _ _ _ entry t[ValWord arr;ValWord idx]_ k Ylof(Ylnv F)list_item_decl M eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hk=>Hk))E W0)as Q;cbn[Ylof ValWord]in Q.
pose proof(count_mono(w2n m)YI6 ltac:(lia))as Mo;assert(Eq:Ylod=1300+count_steps YI6)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
Lemma Yloi(s:state 64 F)p n vs b ls rt:mapped s ->has_heap s ->vs=[ValWord p;ValWord n] ->w2n p+w2n n<dimword 64 ->w2n n<=YI6 ->lookup_code Yh(strlit "rlp_decode_fully")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b Ylod.
Proof.
intros M H ->Top Len L;pose proof L as L0;destruct(entry_facts _ _ _ _ _ _ _ _ Yliy L)as(-> &Els&Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(YloU F st r t k M E Nt W0)as Any end;pose proof field_low as Low;destruct r as[[]|];cbn[spared];try lia.
pose proof(YaAs p n _ _ _(dec_clock s)t v M L0 E)as Full.
destruct(YaAt _ _ _ Full Top)as(flag&a&m& -> &P1&P2).
pose proof(run_paid F _ _ _ _ _(set_locals ls(dec_clock s))t[ValWord p;ValWord n]_ k Ylog(Ylj0 F)Yliy M Els eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n t w' k Hk=>Hk))E W0)as Q;cbn[Ylog ValWord]in Q.
pose proof(Ylns flag m);pose proof(count_mono(w2n m)YI6 ltac:(lia))as Mo;assert(Eq:Ylod=1300+count_steps YI6)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
Lemma Yloj(s:state 64 F)p n vs b ls rt:mapped s ->has_heap s ->vs=[ValWord p;ValWord n] ->w2n n<=YI6 ->lookup_code Yh(strlit "decode_blob_hashes")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b Yloe.
Proof.
intros M H ->Len L;destruct(entry_facts _ _ _ _ _ _ _ _ hashes_decl L)as(-> &Els&Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(hashes_work F st r t k M E Nt W0)as Any end;assert(Low:hashes_price<=Yyl)by(vm_compute;discriminate);destruct r as[[]|];cbn[spared];try lia.
pose proof(run_paid F _ _ _ _ _(set_locals ls(dec_clock s))t[ValWord p;ValWord n]_ k(fun _ k=>k<=YloK(w2n n))(YloM F)hashes_decl M Els eq_refl(fun w=>conj(fun _=>Logic.I)(fun v w' k Hk=>Hk))E W0)as Q;cbv beta in Q.
assert(Mo:YloK(w2n n)<=YloK YI6)by(pose proof(count_mono(w2n n)YI6 Len);unfold YloK;generalize dependent(count_steps YI6);generalize dependent YI6;intros;nia).
assert(Eq:Yloe=YloK YI6)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
End Called.
End Qdrk.
Module Qdrl.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3 Qdrb Qdrc.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM Qfg QeO QdPz Qdmh Qdpj Qdrd Qdre Qdrf QcFG Qa7j QqL Qdrg.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Definition Ylok:N:=Eval vm_compute in Ylnz YI6.
Definition Ylol:N:=Eval vm_compute in 200+Ylnw YI6.
Definition YDb:N:=Eval vm_compute in(YI(While Yb99 YJk)+Ylok)/32+1.
Definition Ylom:N:=Eval vm_compute in YloF YJk 24 Ylok.
Definition Ylon:N:=Eval vm_compute in YloF auth_row 120 Ylol.
Lemma Yloo a b:a<=b ->Ylnz a<=Ylnz b.
Proof. intro H;pose proof(count_mono a b H);pose proof(Ylny a b H);unfold Ylnz;lia. Qed.
Lemma Ylop a b:a<=b ->Ylnw a<=Ylnw b.
Proof. intro H;pose proof(count_mono a b H);unfold Ylnw;lia. Qed.
Section Lists.
Context {F:Type}.
Theorem Yloq hp fp sp p len(s:state 64 F):mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YI6 ->has_heap s ->YWS YDb Yyl s(Yi guestFn_decode_access_list)Ylom.
Proof.
change(Yi guestFn_decode_access_list)with(YloD YJk 24).
refine(YloJ YJk 24 32 Ylok record_step YDb _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(Ylo0 u t hp0 fp0 sp0 i arr cnt lo hi k M P O I L D Lt ltac:(lia)E W0)_).
exact(Yloo _ _ Small).
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
destruct(YbBa u t hp0 fp0 sp0 M P O E)as(next&Pn&On&Grow).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;refine(YbBU u t hp0 fp0 sp0 recs i a M P O R I _ ltac:(lia)E).
intros off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(w2n_lt hp0);pose proof(YbBc recs i off ltac:(lia)Sm)as B;rewrite<-Eq in B;lia.
- exact(record_work F).
- intros u r z M H E Res;exact(Yl2g F u r z M H E Res).
Qed.
Theorem Ylor hp fp sp p len(s:state 64 F):mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YI6 ->has_heap s ->YWS YDb Yyl s(Yi guestFn_decode_authorizations)Ylon.
Proof.
change(Yi guestFn_decode_authorizations)with(YloD auth_row 120).
refine(YloJ auth_row 120 96 Ylol grant_step YDb _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(Ylnx u t hp0 fp0 sp0 i arr cnt lo hi _ _ _ k M P O I L D Lt ltac:(lia)E W0)_).
pose proof(Ylop _ _ Small)as Le.
assert(Eq:Ylol=200+Ylnw YI6)by(vm_compute;reflexivity);rewrite Eq.
lazymatch goal with|-100+?x+_<=_=>assert(x<=20)by(vm_compute;discriminate)end;lia.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
assert(Fit:w2n recs+120*w2n cnt<=dimword 64)by(pose proof(w2n_lt hp0);lia).
destruct(YbCS u t recs i(w2n cnt)arr M R I Lt Fit ltac:(lia)E hp0 fp0 sp0 P O ltac:(lia))as(next&Pn&On&Grow&_).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;destruct(YbCS u t recs i(w2n cnt)a M R I Lt Fit Low E hp0 fp0 sp0 P O ltac:(lia))as(_&_&_&_&Same);exact Same.
- exact(grant_work F).
- intros u r z M H E Res;exact(Yl2h F u r z M H E Res).
Qed.
End Lists.
End Qdrl.
Module Qdrm.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3 Qdrb Qdrc.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM Qfg QeO QdPz Qdmh Qdpj Qdrd Qdre Qdrf QcFG Qa7j.
Import Qdrg Qdrh Qdri Qdrj QcFH Qa0b Qb3D QNL Qdph QqL Qdrk Qdrl Qah0 Qb3E QoZ Qa7f Q7X Q6m Qa7g QaP Qa7i QaXL QcFK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Lemma Ylos(v:panSem.v 64):One=shape_of v ->exists w,v=ValWord w.
Proof. destruct v as[[w]|vs|? ?];intro H;[exists w;reflexivity|discriminate H|discriminate H]. Qed.
Section Arms.
Context {F:Type}.
Local Abbreviation once:=(@YWS F YDb Yyl).
Definition fielded(tx arr cnt:word 64)lo hi(hp fp sp:word 64)(s:state 64 F):Prop:=YaK s hp fp sp/\Ybz hp fp sp/\Ya s(strlit "tx")tx/\Ya s(strlit "arr")arr/\YsT s arr(w2n cnt)lo hi/\
w2n tx+400<=w2n arr/\w2n arr+w2n cnt*16<=w2n hp/\hi<=w2n hp/\hi-lo<=YI6.
Definition Ylot k1 k2 g idx tail:prog 64:=DecCall k1(Comb[One;One])(strlit "tx_list_item")[Var Local(strlit "arr");idx]
(DecCall k2(Comb[One;One])g[RField 0(Var Local k1);RField 1(Var Local k1)]tail).
Definition Ylou g n:=forall(z:state 64 F)p len hp fp sp vs b ls rt,mapped z ->has_heap z ->YaK z hp fp sp ->Ybz hp fp sp ->w2n p+w2n len<=w2n hp ->w2n len<=YI6 ->vs=[ValWord p;ValWord len] ->lookup_code Yh g vs=Some(b,(ls,rt)) ->Ylo1 YDb Yyl(set_locals ls(dec_clock z))b n.
Lemma Ylov:Ylou(strlit "decode_access_list")Ylom.
Proof.
intros z p len hp fp sp vs b ls rt M H P O Lim Len ->L;destruct(entry_facts _ _ _ _ _ _ _ _ access_decl L)as(-> & -> &_).
apply Ylo3;lazymatch goal with|-YWS _ _ ?st _ _=>refine(Yloq hp fp sp p len st M P O _ _ Lim Len H)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ylow:Ylou(strlit "decode_authorizations")Ylon.
Proof.
intros z p len hp fp sp vs b ls rt M H P O Lim Len ->L;destruct(entry_facts _ _ _ _ _ _ _ _ authorizations_decl L)as(-> & -> &_).
apply Ylo3;lazymatch goal with|-YWS _ _ ?st _ _=>refine(Ylor hp fp sp p len st M P O _ _ Lim Len H)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ylox:Ylou(strlit "decode_blob_hashes")Yloe.
Proof. intros z p len hp fp sp vs b ls rt M H _ _ _ Len Eq L;exact(Yloj YDb z p len vs b ls rt M H Eq Len L). Qed.
Lemma Yloy k1 k2 g idx tail n m tx arr cnt lo hi hp fp sp(s:state 64 F):Ylou g n ->walk fields tail=Some m ->YI(Ylot k1 k2 g idx tail)<=1000 ->mapped s ->has_heap s ->fielded tx arr cnt lo hi hp fp sp s ->(forall i,eval s idx=Some(ValWord i) ->w2n i<w2n cnt) ->once s(Ylot k1 k2 g idx tail)(3000+(Ylod+(n+m))).
Proof.
intros En W Few_steps M H(P&O&Tx&A&D&T0&T1&T2&T3)Few;unfold Ylot;pose proof(w2n_lt hp)as Top.
assert(Arg:forall vs b ls rt,extra.OPT_MMAP(eval s)[Var Local(strlit "arr");idx]=Some vs ->lookup_code Yh(strlit "tx_list_item")vs=Some(b,(ls,rt)) ->exists i,vs=[ValWord arr;ValWord i] /\w2n i<w2n cnt).
{ intros vs b ls rt V L;cbn[extra.OPT_MMAP eval]in V;unfold Ya in A;rewrite A in V;destruct(eval s idx)as[vi|]eqn:I;[|discriminate V];injection V as<-.
destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(_&_&Sh);cbn[List.map snd]in Sh;injection Sh as Sh;destruct(Ylos vi Sh)as(i& ->).
exists i;split;[reflexivity|exact(Few i eq_refl)]. }
refine(Y74 _ _ _ _ _ _(Ylo8 YDb Yyl k1 _ _ _ _ Ylod(1000+(n+m))s _ _ M H)_).
- intros vs b ls rt V L;rewrite(proj1 M)in L;destruct(Arg _ _ _ _ V L)as(i& -> &Lt);destruct(D(w2n i)Lt)as(p&q&Ds&D1&D2&D3).
rewrite n2w_w2n in Ds;refine(Yloh YDb s arr i p q lo hi _ _ _ _ M H eq_refl Ds _ _ _ T3 L);lia.
- intros vs b ls rt v z V L Call Mz Hz;rewrite(proj1 M)in L;destruct(Arg _ _ _ _ V L)as(i& -> &Lt);destruct(D(w2n i)Lt)as(p&q&Ds&D1&D2&D3).
rewrite n2w_w2n in Ds;pose proof L as L0;destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(-> & -> &_).
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in*end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")i)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhnL c1 z arr i p q hi v M Ac Ic Ds ltac:(lia)ltac:(lia)Call)as(a&r& -> &R1&R2).
assert(Pre:QrU.framed c1 c1 hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBP _ _ _ _ L0 _ _ _ _ _ _ _ Pre Call)as(_&_&Pm&_).
lazymatch goal with|-YWS _ _ ?st _ _=>set(bound:=st)in*end.
refine(Y74 _ _ _ _ _ _(Ylo8 YDb Yyl k2 _ _ _ _ n m bound _ _ Mz Hz)_).
+intros vs2 b2 ls2 rt2 V2 L1;rewrite(proj1 Mz:code bound=Yh)in L1.
assert(Vs:vs2=[ValWord a;ValWord r]).
{ cbn[extra.OPT_MMAP eval]in V2;unfold bound in V2;cbn[set_var set_locals locals]in V2;rewrite FLOOKUP_UPDATE in V2;destruct(decide _)as[_|Ne]in V2;[|contradiction].
cbn in V2;injection V2 as<-;reflexivity. }
exact(En bound a r hp fp sp vs2 b2 ls2 rt2 Mz Hz Pm O ltac:(lia)ltac:(lia)Vs L1).
+intros vs2 b2 ls2 rt2 v2 z2 _ _ _ Mz2 Hz2;apply(walk_ok YDb Yyl fields(Yloc YDb)tail m _ W);[exact Mz2|exact Hz2].
+unfold YI;cbn[operand_steps List.fold_right];lia.
- unfold Ylot in Few_steps;lia.
Qed.
Lemma Yloz(s t:state 64 F)tx hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbC9,s)=(None,t) ->forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Above Low.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ access_decl L)as(-> &_&_).
destruct(YbBr(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCD _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame(YiE a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Lemma Ylp0 tx arr cnt lo hi hp fp sp next(s t:state 64 F):fielded tx arr cnt lo hi hp fp sp s ->YaK t next fp sp ->Ybz next fp sp ->w2n hp<=w2n next ->FLOOKUP(locals t)(strlit "tx")=FLOOKUP(locals s)(strlit "tx") ->FLOOKUP(locals t)(strlit "arr")=FLOOKUP(locals s)(strlit "arr") ->
(forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->fielded tx arr cnt lo hi next fp sp t.
Proof.
intros(P&O&Tx&A&D&T0&T1&T2&T3)Pt Ot Up Lt La Mem;pose proof(w2n_lt hp).
split;[exact Pt|split;[exact Ot|split;[unfold Ya;rewrite Lt;exact Tx|split;[unfold Ya;rewrite La;exact A|split;[|repeat split;first[assumption|lia]]]]]].
apply(descriptors_frame s t arr(w2n cnt)lo hi D ltac:(lia));intros a B1 B2;apply Mem;lia.
Qed.
Lemma Ylp1 tx arr cnt lo hi hp fp sp(s t:state 64 F):mapped s ->fielded tx arr cnt lo hi hp fp sp s ->evaluate(YDz,s)=(None,t) ->exists next,fielded tx arr cnt lo hi next fp sp t.
Proof.
intros M Fi E;pose proof Fi as(P&O&Tx&A&D&T0&T1&T2&T3).
assert(Keep:exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ pose proof E as E1;unfold YDz in E1;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E1;try discriminate E1.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E1.
2:{ rewrite evaluate_eqn in E1;injection E1 as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhf _ _ _ _ _ _ _ E1)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QrU.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBP _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YQ _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCE bound last _ _ _ _ Mb Pm O Tb ltac:(lia)Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]];intros a A1 A2.
change(memory last a=memory s a);rewrite(Yloz bound last _ _ _ _ Mb Pm O Tb ltac:(lia)Body a A1 A2).
apply Below;destruct O as(_&O1&O2&_);lia. }
destruct Keep as(next&P1&O1&Up&Mem);exists next;refine(Ylp0 _ _ _ _ _ _ _ _ _ s t Fi P1 O1 Up _ _ Mem).
- exact(QaO.Ybi(strlit "tx")YDz eq_refl _ _ _ E Logic.I).
- exact(QaO.Ybi(strlit "arr")YDz eq_refl _ _ _ E Logic.I).
Qed.
Definition Ylp2:=match YOu with If _(Seq a(Seq b _))_=>Seq a b|_=>panLang.Skip end.
Definition Ylp3:=match YOu with If _(Seq _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))_=>q|_=>panLang.Skip end.
Definition YPV:exp 64:=match YOu with If _(Seq _(Seq _(DecCall _ _ _[_;e]_)))_=>e|_=>panLang.Const(n2w 0)end.
Example blob_shape:exists a b,Ylp2=Seq a b/\YOu=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w 3)))(Seq a(Seq b(Ylot(strlit "bl")(strlit "bh")(strlit "decode_blob_hashes")YPV Ylp3)))panLang.Skip/\
YPV=Op asm.Add[Var Local(strlit "k");panLang.Const(n2w 1)].
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Definition Ylp4:=match YVX with If _(DecCall _ _ _ _(DecCall _ _ _ _ q))_=>q|_=>panLang.Skip end.
Example grant_shape:YVX=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w 4)))(Ylot(strlit "aul")(strlit "au")(strlit "decode_authorizations")(Var Local(strlit "k"))Ylp4)panLang.Skip.
Proof. reflexivity. Qed.
Example access_shape:YbCA=Ylot(strlit "al")(strlit "acc")(strlit "decode_access_list")(Var Local(strlit "k"))YbC8.
Proof. reflexivity. Qed.
Lemma Ylp5(s t:state 64 F)tx hp fp sp:mapped s ->YaK s hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(Ylp2,s)=(None,t) ->YaK t hp fp sp/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P Tx Room E;pose proof(w2n_lt hp)as Hfit;destruct(Ya3 _ _ _ _ E)as(a&Scalar&Put).
destruct(YbC0 _ _ _ _(proj1 M)Tx Scalar)as(Ta&MG&val&V&Len).
destruct(YepO a t _ _(tx+n2w 224)%w val(YQ _ _ _ _ Scalar M)(Ybe _ _ _ _ Ta)V Put)as(G&Keep).
split;[unfold YaK;rewrite G,(f_equal snd MG:globals a=globals s);exact P|].
intros c L1 L2;rewrite Keep;[exact(f_equal(fun mg=>fst mg c)MG)|rewrite Yq by lia;lia].
Qed.
Definition Ylp6 p:N:=match walk fields p with Some n=>n|None=>0 end.
Definition Ylp7:N:=Eval vm_compute in 3000+(Ylod+(Ylom+Ylp6 YbC8)).
Definition Ylp8:N:=Eval vm_compute in 1+(Ylp6(match Ylp2 with Seq a _=>a|_=>panLang.Skip end)+(1+(Ylp6(match Ylp2 with Seq _ b=>b|_=>panLang.Skip end)+(3000+(Ylod+(Yloe+Ylp6 Ylp3)))))).
Definition Ylp9:N:=Eval vm_compute in 3000+(Ylod+(Ylon+Ylp6 Ylp4)).
Definition YlpA:N:=Eval vm_compute in Ylp6 YbBl.
Definition YlpB:N:=100+(Ylp7+(Ylp8+(Ylp9+YlpA))).
Lemma YlpC(s:state 64 F):mapped s ->has_heap s ->once s panLang.Skip 1.
Proof. intros M H;exact(leaf_here YDb Yyl panLang.Skip s eq_refl eq_refl M H). Qed.
Lemma seq_run(a b:prog 64)(s u v:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,v) ->evaluate(Seq a b,s)=(None,v).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma YlpD(s:state 64 F)key c w tag:eval s(Cmp asm.Equal(Var Local key)(panLang.Const c))=Some(ValWord w) ->w<>n2w 0 ->Ya s key tag ->tag=c.
Proof.
intros E Nz T;cbn[eval]in E;unfold Ya in T;rewrite T in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(tag=c))eqn:B in E;[apply bool_decide_spec in B;exact B|injection E as<-;contradiction].
Qed.
Theorem YlpE tx arr cnt lo hi hp fp sp tag(s:state 64 F):mapped s ->has_heap s ->fielded tx arr cnt lo hi hp fp sp s ->Ya s(strlit "t")tag ->(forall k,Ya s(strlit "k")k ->w2n k<=8) ->9<=w2n cnt ->(tag=n2w 3 \/tag=n2w 4 ->11<=w2n cnt) ->once s(Seq YDz after_access)YlpB.
Proof.
intros M H Fi Tg K Nine Late.
assert(C:code s=Yh)by exact(proj1 M).
refine(Y74 _ _ _ _ _ _(seq_here YDb Yyl YDz after_access(10+Ylp7)(60+(Ylp8+(Ylp9+YlpA)))s _ _ M H)_);[| |unfold YlpB;lia].
{ refine(Y74 _ _ _ _ _ _(YloY YDb Yyl _ YbCA panLang.Skip Ylp7 1 s _ _)_).
- intros w _ _;rewrite access_shape;refine(Y74 _ _ _ _ _ _(Yloy _ _ _ _ _ _(Ylp6 YbC8)tx arr cnt lo hi hp fp sp s Ylov _ _ M H Fi _)_);[vm_compute;reflexivity|vm_compute;discriminate| |vm_compute;discriminate].
intros i I;cbn[eval]in I;pose proof(K i I);lia.
- intros _;exact(YlpC s M H).
- unfold YI,Ylp7;cbn[operand_steps];lia. }
intros u E Mu Hu;destruct(Ylp1 _ _ _ _ _ _ _ _ s u M Fi E)as(next&Fu).
assert(Tu:Ya u(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybi(strlit "t")YDz eq_refl _ _ _ E Logic.I);exact Tg).
assert(Ku:forall k,Ya u(strlit "k")k ->w2n k<=9).
{ intros k Hk;destruct(classical_dec(tag=n2w 0))as[Z|Nz].
- assert(u=s).
{ unfold YDz in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in Tg;rewrite Tg,Z in E;cbn in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity. }
subst u;pose proof(K k Hk);lia.
- destruct(YhnT s u tag M Tg Nz E)as(k0&Hk0).
assert(Arm:evaluate(YbCA,s)=(None,u)).
{ unfold YDz in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in Tg;rewrite Tg in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(tag=n2w 0))eqn:B in E;[apply bool_decide_spec in B;contradiction|exact E]. }
pose proof(YhO(strlit "k")YbCA 1 eq_refl s k0 Hk0)as Next;rewrite Arm in Next;cbn[snd]in Next;unfold Ya in Hk;pose proof(eq_trans(eq_sym Hk)Next)as Eq;injection Eq as ->.
pose proof(K k0 Hk0);rewrite Yq by(pose proof(w2n_lt(n2w 0:word 64));change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite following_access.
refine(Y74 _ _ _ _ _ _(seq_here YDb Yyl YOu(Seq YVX YbBl)(10+Ylp8)(30+(Ylp9+YlpA))u _ _ Mu Hu)_);[| |lia].
{ destruct blob_shape as(a&b&Bs&Sh&Ix);rewrite Sh.
refine(Y74 _ _ _ _ _ _(YloY YDb Yyl _ _ panLang.Skip Ylp8 1 u _ _)_).
- intros w G Nz;pose proof(Late(or_introl(YlpD _ _ _ _ _ G Nz Tu)))as Many.
pose proof Bs as Bs';unfold Ylp2 in Bs';cbv[YOu after_access prefix_target YbCB YyW Yi guestFn_decode_transaction_rlp body]in Bs'.
injection Bs' as Ea Eb.
refine(Y74 _ _ _ _ _ _(seq_here YDb Yyl a _(Ylp6 a) (1+(Ylp6 b+(3000+(Ylod+(Yloe+Ylp6 Ylp3)))))u _ _ Mu Hu)_).
+apply(walk_ok YDb Yyl fields(Yloc YDb)a);[rewrite<-Ea;vm_compute;reflexivity|exact Mu|exact Hu].
+intros u1 E1 M1 H1;apply seq_here;[apply(walk_ok YDb Yyl fields(Yloc YDb)b);[rewrite<-Eb;vm_compute;reflexivity|exact M1|exact H1]| |exact M1|exact H1].
intros u2 E2 M2 H2;pose proof(seq_run _ _ _ _ _ E1 E2)as Run;rewrite<-Bs in Run.
pose proof Fu as(P&O&Tx&A&D&T0&T1&T2&T3).
destruct(Ylp5 u u2 tx next fp sp Mu P Tx ltac:(lia)Run)as(P2&Mem).
refine(Yloy _ _ _ _ _ _(Ylp6 Ylp3)tx arr cnt lo hi next fp sp u2 Ylox _ _ M2 H2 _ _);[vm_compute;reflexivity|vm_compute;discriminate| |].
*refine(Ylp0 _ _ _ _ _ _ _ _ _ u u2 Fu P2 O ltac:(lia)_ _ Mem);[exact(QaO.Ybi(strlit "tx")Ylp2 eq_refl _ _ _ Run Logic.I)|exact(QaO.Ybi(strlit "arr")Ylp2 eq_refl _ _ _ Run Logic.I)].
*intros i I;rewrite Ix in I;cbn[extra.OPT_MMAP eval]in I;rewrite(QaO.Ybi(strlit "k")Ylp2 eq_refl _ _ _ Run Logic.I)in I.
destruct(FLOOKUP(locals u)(strlit "k"))as[[[k]| |]|]eqn:Kk in I;try discriminate I.
cbn in I;injection I as<-;pose proof(Ku k Kk);lazymatch goal with|-w2n(k+?x)%w<_=>change x with(n2w 1:word 64)end;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite<-Ea,<-Eb;vm_compute;discriminate.
- intros _;exact(YlpC u Mu Hu).
- unfold YI,Ylp8;cbn[operand_steps];lia. }
intros v Ev Mv Hv.
refine(Y74 _ _ _ _ _ _(seq_here YDb Yyl YVX YbBl(10+Ylp9)YlpA v _ _ Mv Hv)_);[| |lia].
2:{ intros z _ Mz Hz;apply(walk_ok YDb Yyl fields(Yloc YDb)YbBl);[vm_compute;reflexivity|exact Mz|exact Hz]. }
rewrite grant_shape;refine(Y74 _ _ _ _ _ _(YloY YDb Yyl _ _ panLang.Skip Ylp9 1 v _ _)_).
- intros w G Nz.
assert(Tv:Ya v(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybi(strlit "t")YOu eq_refl _ _ _ Ev Logic.I);exact Tu).
pose proof(YlpD _ _ _ _ _ G Nz Tv)as Four;pose proof(Late(or_intror Four))as Many;subst tag.
rewrite(YbCY u Tu)in Ev;injection Ev as<-.
refine(Y74 _ _ _ _ _ _(Yloy _ _ _ _ _ _(Ylp6 Ylp4)tx arr cnt lo hi next fp sp u Ylow _ _ Mv Hv Fu _)_);[vm_compute;reflexivity|vm_compute;discriminate| |vm_compute;discriminate].
intros i I;cbn[eval]in I;pose proof(Ku i I);lia.
- intros _;exact(YlpC v Mv Hv).
- unfold YI,Ylp9;cbn[operand_steps];lia.
Qed.
End Arms.
End Qdrm.
Module Qdrn.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3 Qdrb Qdrc.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM Qfg QeO QdPz Qdmh Qdpj Qdrd Qdre Qdrf QcFG Qa7j.
Import Qdrg Qdrh Qdri QcFH Qa0b QNL Qdph QqL Qdrk Qdrl Qah0 Qb3E QoZ Qa7f Q7X Q6m Qa7g QaP Qa7i QaXL Qdrm Qdrj Qzp Qmw Q2Q Qcf QaN Qkg Qe8 QcFK Qb3D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Fixpoint first_marked mk(p:prog 64):option(prog 64):=if mk p:bool then Some p else match p with|Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>first_marked mk q|_=>None end.
Lemma YlpF {F} mk target(u:state 64 F)p s q:caller_path mk target u p s ->first_marked mk p=Some q ->target=q.
Proof. intro Path;induction Path as[Mk|k sh e b s v Mk V Sh Path IH|a b s mid Mk E Path IH|k sh f args b s pc ls rt v mid Mk En E S1 S2 Path IH];intro Q;[destruct target|..];cbn[first_marked]in Q;rewrite Mk in Q;first[injection Q as<-;reflexivity|exact(IH Q)]. Qed.
Fixpoint through(mk mk2:prog 64 ->bool)p:bool:=if mk p then true else negb(mk2 p) &&match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>through mk mk2 q|_=>true end.
Lemma YlpG {F} mk mk2 target target2(x u:state 64 F)p s:caller_path mk target x p s ->through mk mk2 p=true ->caller_path mk2 target2 u target x ->caller_path mk2 target2 u p s.
Proof.
intros Path;induction Path as[Mk|k sh e b s v Mk V Sh Path IH|a b s mid Mk E Path IH|k sh f args b s pc ls rt v mid Mk En E S1 S2 Path IH];intros T P2;[exact P2|..];cbn[through]in T;rewrite Mk in T;apply andb_true_iff in T as(T1&T2);apply negb_true_iff in T1.
- exact(after_dec _ _ _ _ _ _ _ _ _ T1 V Sh(IH T2 P2)).
- exact(after_seq _ _ _ _ _ _ _ T1 E(IH T2 P2)).
- exact(after_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1 En E S1 S2(IH T2 P2)).
Qed.
 
Definition YlpH c m:prog 64:=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w c)))(panLang.Assign Local(strlit "nfields")(panLang.Const(n2w m)))panLang.Skip.
Definition YlpI:prog 64:=Seq(panLang.Assign Local(strlit "t")(Var Local(strlit "b0")))(Seq(YlpH 1 11)(Seq(YlpH 2 12)(Seq(YlpH 3 14)(YlpH 4 13)))).
Definition YlpJ {F}(s:state 64 F):=exists tag nf:word 64,Ya s(strlit "t")tag/\Ya s(strlit "nfields")nf/\9<=w2n nf/\(tag=n2w 3 \/tag=n2w 4 ->11<=w2n nf).
Lemma YlpK {F} c m(s u:state 64 F)tag nf:c<=4 ->evaluate(YlpH c m,s)=(None,u) ->Ya s(strlit "t")tag ->Ya s(strlit "nfields")nf ->Ya u(strlit "t")tag/\Ya u(strlit "nfields")(if decide(tag=n2w c)then n2w m else nf).
Proof.
intros Small E T N;unfold YlpH in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in T,N;rewrite T in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(tag=n2w c))as[Eq|Ne].
- rewrite(proj2(bool_decide_spec _)Eq)in E;change(evaluate(panLang.Assign Local(strlit "nfields")(panLang.Const(n2w m)),s)=(None,u))in E.
destruct(YcY _ _ _ _ E)as(x&X& ->);cbn[eval]in X;injection X as<-;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity].
- destruct(bool_decide(tag=n2w c))eqn:B in E;[apply bool_decide_spec in B;contradiction|].
change(evaluate(panLang.Skip,s)=(None,u))in E;rewrite evaluate_eqn in E;injection E as<-;split;assumption.
Qed.
Lemma YlpL {F}(s u:state 64 F)nf:Ya s(strlit "nfields")nf ->9<=w2n nf ->evaluate(YlpI,s)=(None,u) ->YlpJ u.
Proof.
intros N Nine E;destruct(Ya3 _ _ _ _ E)as(s0&A&E1);destruct(YcY _ _ _ _ A)as(x&X& ->);cbn[eval]in X;assert(Word_x:exists b,x=ValWord b).
{ destruct(Ya3 _ _ _ _ E1)as(s1&F1&_);unfold YlpH in F1;rewrite evaluate_eqn in F1;cbn[evaluate_body eval set_var set_locals locals]in F1;rewrite FLOOKUP_UPDATE in F1.
destruct(decide _)as[_|Ne]in F1;[|contradiction];destruct x as[[b]| |];[exists b;reflexivity|discriminate F1|discriminate F1]. }
destruct Word_x as(b& ->).
lazymatch type of E1 with evaluate(_,?st)=_=>assert(T0:Ya st(strlit "t")b)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(N0:Ya st(strlit "nfields")nf)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N)end.
destruct(Ya3 _ _ _ _ E1)as(s1&F1&E2);destruct(YlpK 1 _ _ _ _ _ ltac:(lia)F1 T0 N0)as(T1&N1).
destruct(Ya3 _ _ _ _ E2)as(s2&F2&E3);destruct(YlpK 2 _ _ _ _ _ ltac:(lia)F2 T1 N1)as(T2&N2).
destruct(Ya3 _ _ _ _ E3)as(s3&F3&E4);destruct(YlpK 3 _ _ _ _ _ ltac:(lia)F3 T2 N2)as(T3&N3).
destruct(YlpK 4 _ _ _ _ _ ltac:(lia)E4 T3 N3)as(T4&N4).
do 2 eexists;split;[exact T4|split;[exact N4|]].
repeat match goal with|-context[decide ?P]=>destruct(decide P)end;split;try solve[assumption|vm_compute;discriminate|intros _;vm_compute;discriminate];intros[Eq|Eq];contradiction.
Qed.
Section Decoder.
Context {F:Type}.
Local Abbreviation once:=(@YWS F YDb Yyl).
Definition YlpM(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition YlpN:N:=Eval vm_compute in YlpM(spine fields YbCB YlpB YJo).
Theorem YlpO tx h cnt lo hi hp fp sp(s:state 64 F):mapped s ->has_heap s ->Ysd small s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n h ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) ->YsT s h(w2n cnt)lo hi ->hi<=w2n h ->w2n h+w2n cnt*16<=w2n hp ->hi-lo<=YI6 ->YlpJ s ->once s YJo YlpN.
Proof.
intros M H Good P O Tx T0 Lst D Hi T1 Len(tag&nf0&Tg&Nf0&Nine&Late).
refine(spine_ok YDb Yyl fields(Yloc YDb)YbCB YlpB YJo YlpN s _ M H _);[vm_compute;reflexivity|].
intros target pre Path Mp Hp;assert(target=Seq YDz after_access)as->by(exact(YlpF _ _ _ _ _ _ Path eq_refl)).
destruct(YfJ _ _ _ _ _ Path)as(z&Run&Same).
destruct(Yepa s z tx hp fp sp M Good P O Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaK pre hp fp sp)by(unfold YaK in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(YfZT(strlit "tx")_ _ _ _ _ Path ltac:(vm_compute;reflexivity));exact Tx).
assert(Gp:Ya pre(strlit "t")tag)by(unfold Ya;rewrite(YfZT(strlit "t")_ _ _ _ _ Path ltac:(vm_compute;reflexivity));exact Tg).
destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfZT _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhnS _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0;unfold Ya in Nf0;rewrite Nf0 in G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf0).
{ destruct(decide(cnt=nf0))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf0))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf0.
pose proof(YfZS(strlit "k")_ _ _ _ _ Path 0 18446744073709551615 6 8 k_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
pose proof(w2n_lt hp)as Hfit.
assert(Dp:YsT pre h(w2n cnt)lo hi)by(apply(descriptors_frame s pre h(w2n cnt)_ _ D ltac:(lia));intros a A1 A2;apply Kp;lia).
refine(YlpE tx h cnt lo hi hp fp sp tag pre Mp Hp _ Gp _ Nine Late).
- split;[exact Pp|split;[exact O|split;[exact Tp|split;[exact Arr|split;[exact Dp|repeat split;lia]]]]].
- intros kk Hk;pose proof(Kr kk Hk);lia.
Qed.
Definition YlpP:N:=100+(YloA+YlpN).
Definition YlpQ:N:=Eval vm_compute in match first_marked(fun p=>match p with Seq(panLang.Store _ _)(Seq(If _ _ _)q)=>Yfd "lst" q|_=>false end)YPl with Some q=>YlpM(spine fields(Yfd "lst")YlpP q)|None=>0 end.
Definition YlpR:N:=1000+Ylod.
Definition YlpS(p:prog 64):=match p with Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "rlp_decode_fully")|_=>false end.
Definition clear_flat:N:=Eval vm_compute in YlpM(spine fields YlpS(1+(YlpR+YlpQ))YPl).
Definition YlpT:N:=Eval vm_compute in YlpM(spine fields(Yfd "tx")(100+(84+clear_flat))YyW).
Example tags_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 sh3 g1 g2 er ea st3a st3b eg ega,YPl=Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1(Dec(strlit "t")sh2(panLang.Const(n2w 0))(Dec(strlit "nfields")sh3(panLang.Const(n2w 9))
(Seq(YepG g1 YlpI g2 er ea)
(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbD1))))))))
/\QaO.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true/\YI(YepG g1 YlpI g2 er ea)<=200/\YI(If g2(YepF(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea))<=200/\YI(Raise er ea)<=200/\floor_ok(Raise er ea)=true/\spine fields(Yfd "lst")YlpP(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbD1))=Some YlpQ.
Proof. do 18 eexists;split;[reflexivity|repeat split;vm_compute;first[reflexivity|discriminate]]. Qed.
Lemma YlpU mk target(u:state 64 F)p s:caller_path mk target u p s ->mapped s ->decls_good small p=true ->Ysd small s ->Ysd small u.
Proof. intros Path M D G;exact(proj1(YcM6 small YepK p s target u(proj1 M)D G(cut_path_reaches _ _ _ _ _ Path))). Qed.
Lemma YlpV(s:state 64 F)p len:mapped s ->has_heap s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YI6 ->Ylo1 YDb Yyl s(Yi guestFn_rlp_list_to_slices)YloA.
Proof. refine(YloG panLang.Skip 0 1 0 0 YDb _ _ _ _ s p len);vm_compute;discriminate. Qed.
Lemma YlpW tx ta tm flag rem lo hi hp fp sp(s:state 64 F):mapped s ->has_heap s ->Ysd small s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct[ValWord flag;ValWord ta;ValWord tm;ValWord rem]) ->lo<=w2n ta ->w2n ta+w2n tm<=hi ->hi<=w2n hp ->hi-lo<=YI6 ->YlpJ s ->once s YbD1 YlpP.
Proof.
intros M H Good P O Tx T0 Top Lo Hi Hh Len Kinds.
change YbD1 with(DecCall(strlit "lst")(Comb[One;One])(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]YJo).
assert(Arg:forall vs,extra.OPT_MMAP(eval s)[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]=Some vs ->vs=[ValWord ta;ValWord tm]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;rewrite Top in A;cbn in A;injection A as<-;reflexivity. }
refine(Y74 _ _ _ _ _ _(Ylo8 YDb Yyl(strlit "lst")_ _ _ _ YloA YlpN s _ _ M H)_);[| |unfold YlpP;apply N.add_le_mono_r;vm_compute;discriminate].
- intros vs b ls rt A L;rewrite(Arg vs A)in L;rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ Qb3D.slices_lookup L)as(-> & -> &_).
lazymatch goal with|-Ylo1 _ _ ?st _ _=>refine(YlpV st ta tm M H _ _ eq_refl ltac:(lia))end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros vs b ls rt out mid A L Call Mm Hm;rewrite(Arg vs A)in L;rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ Qb3D.slices_lookup L)as(-> & -> &_).
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in Call end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycnl c mid _ fp sp ta tm out M P O Pc Lc ltac:(lia)Call)as(cnt& -> &D).
destruct(YbBF c mid _ fp sp _ M P O Call)as(cnt' &Eq&_&SliceRoom&P2&O2&_).
injection Eq as<-.
lazymatch goal with|-YWS _ _ ?st _ _=>set(second:=st)in*end.
refine(YlpO tx hp cnt lo hi _ fp sp second Mm Hm _ P2 O2 _ T0 _ _ Hh SliceRoom Len _).
+unfold second;cbn[set_var set_locals locals];exact(YcM0 small(locals s)(strlit "lst")_ Good eq_refl).
+unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx.
+unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exact(YepJ second _ _ _ _ _ _ D Lo Hi).
+destruct Kinds as(tag&nf&K1&K2&K3);exists tag,nf;split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K1|split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K2|exact K3]].
Qed.
Lemma YlpX a1 a2 st rm(s:state 64 F):mapped s ->has_heap s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->w2n st+w2n rm<dimword 64 ->w2n rm<=YI6 ->once s(YepF a1 a2)(YI(YepF a1 a2)+Ylod).
Proof.
intros M H E1 E2 Fit Len;unfold YepF;apply YloX;[|vm_compute;reflexivity|intros d h Bad;discriminate Bad|exact M|exact H].
intros vs b ls rt A L;cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as<-;rewrite(proj1 M)in L.
exact(Yloi YDb s st rm _ b ls rt M H eq_refl Fit Len L).
Qed.
Lemma YlpY src n g1 g2 er ea(s:state 64 F):mapped s ->has_heap s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->1<=w2n n ->w2n src+w2n n<dimword 64 ->w2n n<=YI6 ->YI(YepG g1 YlpI g2 er ea)<=200 ->YI(If g2(YepF(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea))<=200 ->YI(Raise er ea)<=200 ->floor_ok(Raise er ea)=true ->once s(YepG g1 YlpI g2 er ea)YlpR.
Proof.
intros M H Ps Ls One_n Fit Len S1 S2 S3 Fl;unfold YepG in*.
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
assert(W1:w2n(src+n2w 1)%w=w2n src+1)by(rewrite Yq by lia;reflexivity).
assert(W2:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);reflexivity).
refine(Y74 _ _ _ _ _ _(YloY YDb Yyl _ _ _(400+Ylod)(500+Ylod)s _ _)_).
- intros w _ _;refine(Y74 _ _ _ _ _ _(seq_here YDb Yyl _ YlpI _(YlpM(walk fields YlpI))s(YlpX _ _ _ _ s M H E1 E2 ltac:(lia)ltac:(lia))_ M H)_).
+intros u _ Mu Hu;apply(walk_ok YDb Yyl fields(Yloc YDb)YlpI);[vm_compute;reflexivity|exact Mu|exact Hu].
+assert(T:YlpM(walk fields YlpI)<=200)by(vm_compute;discriminate);assert(U:YI(YepF(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))<=100)by(vm_compute;discriminate);lia.
- intros _;refine(Y74 _ _ _ _ _ _(YloY YDb Yyl _ _ _(100+Ylod)200 s _ _)_).
+intros w _ _;refine(Y74 _ _ _ _ _ _(YlpX(Var Local(strlit "p"))(Var Local(strlit "len"))src n s M H Ps Ls Fit Len)_).
assert(U:YI(YepF(Var Local(strlit "p"))(Var Local(strlit "len")))<=100)by(vm_compute;discriminate);lia.
+intros _;refine(Y74 _ _ _ _ _ _(leaf_here YDb Yyl(Raise er ea)s eq_refl Fl M H)S3).
+lia.
- unfold YlpR;lia.
Qed.
Theorem YlpZ src n tx hp fp sp(s:state 64 F):mapped s ->has_heap s ->Ysd small s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->1<=w2n n ->w2n n<=YI6 ->w2n src+w2n n<=w2n tx ->w2n tx+400<=w2n hp ->once s YPl clear_flat.
Proof.
intros M H Good P O Tx Ps Ls Pos Len Low T0;pose proof(w2n_lt hp)as Hfit.
destruct tags_shape as(mr&ma&s1a&s1b&s2a&s2b&e1&sh1&sh2&sh3&g1&g2&er&ea&st3a&st3b&eg&ega&Sh&Fp&Fl&S1&S2&S3&Fr&Rs).
refine(spine_ok YDb Yyl fields(Yloc YDb)YlpS(1+(YlpR+YlpQ))YPl clear_flat s _ M H _);[vm_compute;reflexivity|].
intros target x PathX Mx Hx.
pose proof PathX as Q;rewrite Sh in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1&Mz&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2&St1&Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3&St2&Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1&_&Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2&V2&Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3&V3&Q6).
cbn[eval]in V2,V3;injection V2 as<-;injection V3 as<-.
pose proof(YlpF _ _ _ _ _ _ Q6 eq_refl)as Tg;subst target.
pose proof(YSE _ _ _ _ Q6 eq_refl)as Ex.
destruct(Ybl _ _ _ _ St1)as(K1&_);destruct(Ybl _ _ _ _ St2)as(K2&_).
assert(Px:Ya x(strlit "p")src).
{ rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;change(FLOOKUP(locals u1)(strlit "p")=Some(ValWord src));rewrite(QaO.Ybi _ _ Fp _ _ _ Mz Logic.I);exact Ps. }
assert(Lx:Ya x(strlit "len")n).
{ rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;change(FLOOKUP(locals u1)(strlit "len")=Some(ValWord n));rewrite(QaO.Ybi _ _ Fl _ _ _ Mz Logic.I);exact Ls. }
assert(Tx0:Ya x(strlit "t")(n2w 0))by(rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Nx:Ya x(strlit "nfields")(n2w 9))by(rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
clear Ex Q Q1 Q2 Q3 Q4 Q5 Q6.
apply seq_here;[exact(YlpY src n g1 g2 er ea x Mx Hx Px Lx Pos ltac:(lia)Len S1 S2 S3 Fr)| |exact Mx|exact Hx].
intros y Disp My Hy.
destruct(YepI x y src n g1 YlpI g2 er ea Mx Px Lx ltac:(vm_compute;reflexivity)Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Kinds:YlpJ y).
{ pose proof Disp as D0;unfold YepG in D0;rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(eval x g1)as[[[w]|fs|nm fs]|];try discriminate D0;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya3 _ _ _ _ D0)as(u&C&R);refine(YlpL u y(n2w 9)_ ltac:(vm_compute;discriminate)R).
unfold Ya;rewrite(QaO.Ybi(strlit "nfields")(YepF _ _)eq_refl _ _ _ C Logic.I);exact Nx.
- rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(eval x g2)as[[[w2]|fs|nm fs]|];try discriminate D0;destruct(negb(bool_decide(w2=n2w 0))).
+exists(n2w 0),(n2w 9);split;[unfold Ya;rewrite(QaO.Ybi(strlit "t")(YepF _ _)eq_refl _ _ _ D0 Logic.I);exact Tx0|split;[unfold Ya;rewrite(QaO.Ybi(strlit "nfields")(YepF _ _)eq_refl _ _ _ D0 Logic.I);exact Nx|split;[vm_compute;discriminate|]]].
intros[Bad|Bad];apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad.
+rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(FLOOKUP(eshapes x)er),(eval x ea);try discriminate D0;destruct(_&&_)%bool in D0;discriminate D0. }
refine(spine_ok YDb Yyl fields(Yloc YDb)(Yfd "lst")YlpP _ YlpQ y Rs My Hy _).
intros target b PathB Mb Hb;pose proof(YlpF _ _ _ _ _ _ PathB eq_refl)as Tg;subst target.
assert(Path2:caller_path(Yfd "lst")YbD1 b YPl s).
{ refine(YlpG YlpS(Yfd "lst")_ _ x b YPl s PathX ltac:(vm_compute;reflexivity)_).
exact(after_seq _ _ _ _ _ _ _ eq_refl Disp PathB). }
destruct(path_seq _ _ _ _ _ _ PathB eq_refl)as(y2&St3&Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3&Gd&Q9).
pose proof(YSE _ _ _ _ Q9 slices_marked)as Eb;pose proof(guard_skip _ _ _ _ _ Gd)as E3;rewrite E3 in Eb.
destruct(Ybl _ _ _ _ St3)as(K3&_).
assert(Lb:locals b=locals y)by(rewrite Eb;exact K3).
destruct decoder_prefix_checks as(_&Second&_&Heap2&_).
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path2 Second M(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P O)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD2 _ _ _ _ _ Path2(proj1 M)Heap2)as H1.
assert(Hh:h=hp).
{ pose proof(proj1 Pb)as G;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in G;rewrite H1 in G;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in G;rewrite(proj1 P)in G;injection G;auto. }
subst h.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yq by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAt st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
refine(YlpW tx ta tm flag rm(w2n src)(w2n src+w2n n)hp f sp' b Mb Hb _ Pb Ob _ T0 _ ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)_).
- exact(YlpU _ _ _ _ _ Path2 M ltac:(vm_compute;reflexivity)Good).
- unfold Ya;rewrite(YfZT(strlit "tx")_ _ _ _ _ Path2 ltac:(vm_compute;reflexivity));exact Tx.
- rewrite Lb;exact Ty.
- destruct Kinds as(tag&nf&A1&A2&A3);exists tag,nf;unfold Ya in*;rewrite Lb;auto.
Qed.
Theorem Ylpa src n hp0 fp0 sp0(s:state 64 F):mapped s ->has_heap s ->Ysd small s ->YaK s hp0 fp0 sp0 ->Ybz hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->w2n n<=YI6 ->once s YyW YlpT.
Proof.
intros M H Good P0 O0 Ps Ls Room Len.
refine(spine_ok YDb Yyl fields(Yloc YDb)(Yfd "tx")(100+(84+clear_flat))YyW YlpT s _ M H _);[vm_compute;reflexivity|].
intros target a Path1 Ma Ha.
assert(Pos:1<=w2n n).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof Path1 as Q;rewrite Sh in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u&G&_);pose proof(YhnS _ _ _ _ _ G)as G0.
destruct(N.eq_dec(w2n n)0)as[Z|];[|lia];exfalso;assert(n=n2w 0)as->by(rewrite<-(n2w_w2n n),Z;reflexivity).
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite(proj2(bool_decide_spec _)eq_refl)in G0;injection G0 as G0;vm_compute in G0;discriminate G0. }
pose proof(YlpF _ _ _ _ _ _ Path1 tx_alloc_path)as Tg;subst target.
destruct decoder_prefix_checks as(First&_).
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path1 First M(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P0 O0)))))as(tx&fp&sp&P&O).
pose proof(YbD2 _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as G;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in G;rewrite H0 in G;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in G;rewrite(proj1 P0)in G;injection G;auto. }
subst tx.
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(YfZT(strlit "p")_ _ _ _ _ Path1 ltac:(vm_compute;reflexivity));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(YfZT(strlit "len")_ _ _ _ _ Path1 ltac:(vm_compute;reflexivity));exact Ls).
pose proof(YlpU _ _ _ _ _ Path1 M ltac:(vm_compute;reflexivity)Good)as Ga.
refine(Y74 _ _ _ _ _ _(Ylo9 YDb Yyl(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YPl 84 clear_flat a YloH _ _ Ma Ha)_);[vm_compute;reflexivity| |apply N.add_le_mono_r;vm_compute;discriminate].
intros vs pc ls rt v allocated Args L Alloc Mz Hz;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YzZ _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch goal with|-YWS _ _ ?st _ _=>set(first:=st)in*end.
change(w2n(n2w 400:word 64))with 400 in RoomT.
refine(YlpZ src n hp0 _ fp sp first Mz Hz _ P1 O1 _ _ _ Pos Len Room RoomT).
- unfold first;cbn[set_var set_locals locals];exact(YcM0 small(locals a)(strlit "tx")_ Ga eq_refl).
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa.
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La.
Qed.
End Decoder.
End Qdrn.
Module Qdro.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3 Qdrb Qdrc.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM QdPz Qdmh Qdpj Qdrd QcFG Qa7j.
Import Qdrg Qdrh Qdri QcFH Qa0b QNL Qdph QqL Qdrk Qdrl Qah0 Qb3E QoZ Qa7f Q7X Q6m Qa7g QaP Qa7i QaXL Qdrm Qdrj Qzp Q2Q Qcf QaN Qkg Qe8 QcFK Qb3D Qdrn QaV5 QcFo Qmw QaTi QaUy QaUx Qan Qa4y QaXV QdKI Qdpl QdMw QFS QaO QfW QaFJ Q26 Qhv QdLI QdQ0 Qfg QeO Qdre Qdrf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Section Wrapper.
Context {F:Type}.
Variables C Extra:N.
Lemma Ylpb key tag ev er ea f args a(s:state 64 F):
(forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylo1 C Extra(set_locals ls(dec_clock s))body a) ->mapped s ->has_heap s ->let p:=panLang.Call(Some(Some(Local,key),Some(tag,(ev,Raise er ea))))f args in YWS C Extra s p(YI p+(a+YI(Raise er ea))).
Proof.
intros P M H p r t k E good W;unfold p in*.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
pose proof(P vs body ls rt eq_refl L)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev0]|];cbn beta iota in W,E;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
- cbn[YoM Yji]in W;injection W as<-.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]|].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);split;[lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+C*room z<=rhs)end;cbn[spare];nia|intros _;exists low;exact Al].
- assert(Hz:has_heap z)by(exact(Y eq_refl)).
assert(Lv:forall w:state 64 F,room w=room z ->has_heap w ->forall r0 t0 k0,evaluate(Raise er ea,w)=(r0,t0) ->source_work YI(Raise er ea)w=Some k0 ->k0=YI(Raise er ea) /\spare Extra r0=Extra/\owed C r0 t0<=C*room z/\(resumes r0=true ->has_heap t0)).
{ intros w Rw Hw r0 t0 k0 E0 W0;rewrite Ya7 in W0;cbn[work_layer]in W0;injection W0 as<-;split;[apply N.add_0_r|].
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0.
destruct(FLOOKUP(eshapes w)er),(eval w ea);try(injection E0 as<- <-;split;[reflexivity|split;[cbn[owed resumes];lia|discriminate]]).
destruct(_&&_)%bool in E0;injection E0 as<- <-;(split;[reflexivity|split;[cbn[owed resumes];try change(room(empty_locals w))with(room w);rewrite ?Rw;lia|try discriminate;intros _;exact Hw]]). }
destruct(bool_decide(eid=tag))eqn:Tag.
+destruct(FLOOKUP(eshapes s)eid)as[sh|]eqn:Es;[|cbn[YoM Yji]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
destruct(_&&_)%bool in W,E;[|cbn[YoM Yji]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
rewrite<-?Ya7 in W.
lazymatch type of E with evaluate(_,?w)=_=>destruct(YaL YI(Raise er ea)w)as[h Hh];rewrite Hh in W;destruct(Lv w eq_refl Hz _ _ _ E Hh)as(-> &Sp&Ow&Hv)end.
cbn[YoM Yji]in W;injection W as<-;split;[rewrite Sp;nia|exact Hv].
+cbn[YoM Yji]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];change(room(empty_locals z))with(room z);nia|intros _;exact Hz].
Qed.
End Wrapper.
Section Rounds.
Context {F:Type}.
Local Abbreviation once:=(YWS YDb Yyl).
Definition Ylpc:N:=Eval vm_compute in 100+YlpT.
Lemma Ylpd src n hp fp sp vs b ls rt(s:state 64 F):mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->vs=[ValWord src;ValWord n] ->w2n src+w2n n<=w2n hp ->w2n n<=YI6 ->lookup_code Yh(strlit "decode_transaction")vs=Some(b,(ls,rt)) ->b=Yi guestFn_decode_transaction/\Ylo1 YDb Yyl(set_locals ls(dec_clock s))b Ylpc.
Proof.
intros M P O ->Fit Len L;destruct(entry_facts _ _ _ _ _ _ _ _ transaction_decl L)as(-> &Els&_);split;[reflexivity|].
assert(H:has_heap s)by(exists(w2n hp),hp;split;[exact(proj1 P)|split;[lia|exact(proj1(proj2 O))]]).
lazymatch goal with|-Ylo1 _ _ ?st _ _=>set(en:=st)end.
assert(Pe:Ya en(strlit "p")src)by(unfold en,Ya;rewrite Els;reflexivity).
assert(Le:Ya en(strlit "len")n)by(unfold en,Ya;rewrite Els;reflexivity).
assert(Me:mapped en)by exact M;assert(He:has_heap en)by exact H;assert(Ae:YaK en hp fp sp)by exact P.
clearbody en;apply Ylo3;unfold Yi,guestFn_decode_transaction;cbn[body].
refine(Y74 _ _ _ _ _ _(Ylo7 _ _ _ _ _ _ _ en _ Me He)_);[|shelve].
intros v0 V0;cbn[eval]in V0;injection V0 as<-.
apply Ylo7;[|exact Me|exact He];intros v1 V1;cbn[eval]in V1;injection V1 as<-.
apply seq_here;[| |exact Me|exact He].
- apply Ylpb with(a:=YlpT);[|exact Me|exact He].
intros vs b ls0 rt0 A L0;cbn[extra.OPT_MMAP eval set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A;cbn in A;unfold Ya in Pe,Le;rewrite Pe,Le in A;injection A as<-.
change(lookup_code(code en)(strlit "decode_transaction_rlp")[ValWord src;ValWord n]=Some(b,(ls0,rt0)))in L0;rewrite(proj1 Me)in L0.
destruct(entry_facts _ _ _ _ _ _ _ _ transaction_rlp_decl L0)as(-> &E0&_);apply Ylo3.
lazymatch goal with|-YWS _ _ ?st _ _=>refine(Ylpa src n hp fp sp st Me He _ Ae O _ _ Fit Len)end.
+unfold Ysd;cbn[set_locals locals];rewrite E0;exact(YcM0 small _(strlit "len")_(YcM0 small _(strlit "p")_(YcLz small)eq_refl)eq_refl).
+unfold Ya;cbn[set_locals locals];rewrite E0;reflexivity.
+unfold Ya;cbn[set_locals locals];rewrite E0;reflexivity.
- intros u _ Mu Hu;lazymatch goal with|-YWS _ _ _ ?p _=>exact(leaf_here YDb Yyl p u eq_refl eq_refl Mu Hu)end.
Unshelve. vm_compute;discriminate.
Qed.
Definition Ylpe:=match versioned_round with DecCall _ _ _ l _=>l|_=>[]end.
Definition Ylpf:=match versioned_round with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Ylpg:versioned_round=DecCall(strlit "tx")One(strlit "decode_transaction")Ylpe Ylpf.
Proof. vm_compute;reflexivity. Qed.
Definition Ylph:N:=Eval vm_compute in known(loop_quote 0[]scan_known Ylpf).
Lemma tail_quote:loop_quote 0[]scan_known Ylpf=Some Ylph.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_once(s:state 64 F):mapped s ->has_heap s ->once s Ylpf Ylph.
Proof.
intros M H;apply Ylo4;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W.
assert(Q:Yb3 0 Ylpf s Yl2p scan_known).
{ apply Yyu;[vm_compute;reflexivity|];apply Ye1;pose proof(Yl2x F)as K;change scan_price with scan_known in K;exact K. }
pose proof(loop_quote_ok Ylpf s 0[]scan_known Ylpf Ylph Yl2p(no_rate _ _ _) (or_introl eq_refl)Q tail_quote)as P.
pose proof(YkgR _ _ _ _ _ P s r t k(reached_root _ _)M H E Nt W);lia.
Qed.
Definition Ylpi arr n pl(s:state 64 F):=exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp/\w2n arr+16*n<=w2n hp/\w2n pl<=w2n hp/\
Y9J s arr n pl/\Ya s(strlit "txs")arr/\Ya s(strlit "ntx")(n2w n) /\
exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma Ylpj(s:state 64 F)arr n j pl vs:Ya s(strlit "txs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->Y9J s arr n pl ->extra.OPT_MMAP(eval s)Ylpe=Some vs ->exists p len,vs=[ValWord p;ValWord len] /\w2n YG<=w2n p/\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&Lo&Range);unfold Ya in Arr,I.
set(a1:=(Op asm.Add[Var Local(strlit "txs");Panop panLang.Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]:panLang.exp 64)).
set(a2:=(Op asm.Add[Var Local(strlit "txs");Panop panLang.Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:panLang.exp 64)).
assert(Pa:eval s a1=Some(ValWord(arr+n2w(16*j))%w)).
{ cbn[a1 eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w(16*j))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s a2=Some(ValWord(YpY arr j))).
{ cbn[a2 eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(YpY arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold YpY;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One a1;panLang.Load One a2]=Some vs)in Args;clearbody a1 a2.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One a1))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One a2))as[b|]eqn:B;[|discriminate].
pose proof(YcgE s _ _ _ _ Pa P A)as ->;pose proof(YcgE s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
Qed.
Definition round_flat:N:=Eval vm_compute in 100+(Ylpc+Ylph).
Lemma Ylpk(s:state 64 F)j n v:n<1073741824 ->Ya s(strlit "ntx")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=n ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->j<n.
Proof.
intros Bn N0 I Le G Nz.
assert(Sm:forall x,x<=n ->w2n(n2w x:word 64)=x)by(intros x X;change(w2n(n2w x:word 64))with(x mod dimword 64);change(dimword 64)with 18446744073709551616;apply N.mod_small;lia).
pose proof(Ybrg s _ _ _ _ v I N0 ltac:(rewrite Sm by lia;change(INT_MIN 64)with 9223372036854775808;lia)ltac:(rewrite Sm by lia;change(INT_MIN 64)with 9223372036854775808;lia)G Nz)as Lt.
rewrite !Sm in Lt by lia;exact Lt.
Qed.
Lemma Ylpl(hp fp sp pl p len:word 64):Ybz hp fp sp ->w2n pl<=w2n hp ->w2n YG<=w2n p ->w2n p+w2n len+8<=w2n pl ->w2n p+w2n len<=w2n hp/\w2n len<=YI6.
Proof. intros O A B C;pose proof(proj1(proj2 O))as Hi;change(w2n hp<=2952790016)in Hi;change(2701132496<=w2n p)in B;unfold YI6;lia. Qed.
Lemma Ylpm arr n pl(s:state 64 F)v:n<1073741824 ->Ylpi arr n pl s ->mapped s ->has_heap s ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->once(dec_clock s)versioned_round round_flat.
Proof.
intros Bn(hp&fp&sp&P&O&Ea&Ep&Rows&Tx&Nx&j&Le&I)M H G Nz;pose proof(Ylpk s j n v Bn Nx I Le G Nz)as J;rewrite Ylpg.
refine(Y74 _ _ _ _ _ _(Ylo8 YDb Yyl _ _ _ _ _ Ylpc Ylph(dec_clock s)_ _ M H)_);[| |vm_compute;discriminate].
- intros vs b ls rt A L;destruct(Ylpj(dec_clock s)arr n j pl vs Tx I J Rows A)as(p&len& -> &Lo&R).
destruct(Ylpl _ _ _ _ _ _ O Ep Lo R)as(Fit&Len);change(code(dec_clock s))with(code s)in L;rewrite(proj1 M)in L.
exact(proj2(Ylpd p len hp fp sp _ b ls rt(dec_clock s)M P O eq_refl Fit Len L)).
- intros vs b ls rt w z _ _ _ Mz Hz;apply tail_once;[exact Mz|exact Hz].
Qed.
Lemma Ylpn arr n pl(s:state 64 F)v r u:n<1073741824 ->Ylpi arr n pl s ->mapped s ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->evaluate(versioned_round,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->Ylpi arr n pl u.
Proof.
intros Bn(hp&fp&sp&P&O&Ea&Ep&Rows&Tx&Nx&j&Le&I)M G Nz E R;pose proof(Ylpk s j n v Bn Nx I Le G Nz)as J.
assert(Iu:Ya u(strlit "i")(n2w(j+1))).
{ pose proof(YhO(strlit "i")versioned_round 1 ltac:(vm_compute;reflexivity)(dec_clock s)(n2w j)I)as St;rewrite E in St;rewrite word_add_n2w in St;destruct R as[->| ->];cbn[YuN]in St;first[exact St|contradiction|discriminate St|idtac "ST"]. }
assert(Ms:mapped(dec_clock s))by exact M;change(YaK(dec_clock s)hp fp sp)in P;change(Y9J(dec_clock s)arr n pl)in Rows.
change(Ya(dec_clock s)(strlit "txs")arr)in Tx;change(Ya(dec_clock s)(strlit "ntx")(n2w n))in Nx;clear I Le G M;revert P Rows Tx Nx E Ms;generalize(dec_clock s);clear s;intros s P Rows Tx Nx E M.
assert(Tu:Ya u(strlit "txs")arr)by(unfold Ya;rewrite(Ybi(strlit "txs")versioned_round ltac:(vm_compute;reflexivity)_ _ _ E ltac:(destruct R as[->| ->];exact Logic.I));exact Tx).
assert(Nu:Ya u(strlit "ntx")(n2w n))by(unfold Ya;rewrite(Ybi(strlit "ntx")versioned_round ltac:(vm_compute;reflexivity)_ _ _ E ltac:(destruct R as[->| ->];exact Logic.I));exact Nx).
rewrite Ylpg in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|destruct R as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct R as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct R as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[q|]z]eqn:B;[destruct q|];try solve[destruct R as[->| ->];discriminate E].
destruct(_&&_)%bool in E;[|destruct R as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>set(first:=st)in E;destruct(evaluate(q,first))as[r1 last]eqn:Body end.
injection E as -> <-.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)transaction_decl L)as ->.
pose proof(YQ _(set_locals ls(dec_clock s))_ _ B M)as Mz.
destruct(Yhon(set_locals ls(dec_clock s))z arr n pl hp fp sp _ M P O Ea Rows B)as(Rz&next&Pz&Oz&Grow).
pose proof(Yf7 Ycrs Ycrt Ylpf ltac:(vm_compute;reflexivity)first last r(proj1 Mz)Body)as Same.
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory last=memory z)in Mem;change(globals last=globals z)in Gl.
exists next,fp,sp;split;[unfold YaK;change(globals(set_locals _ last))with(globals last);rewrite Gl;exact Pz|split;[exact Oz|split;[lia|split;[lia|split;[|split;[exact Tu|split;[exact Nu|exists(j+1);split;[lia|exact Iu]]]]]]]].
unfold Y9J;change(memory(set_locals _ last))with(memory last);rewrite Mem;exact Rz.
Qed.
Definition Ylpo:N:=Eval vm_compute in(YI(While versioned_test versioned_round)+round_flat)/400+1.
Definition Ylpp:N:=Eval vm_compute in 2*YI(While versioned_test versioned_round)+round_flat.
Definition scan_rate:N:=Eval vm_compute in YDb+Ylpo.
Theorem Ylpq arr n pl(s:state 64 F):n<1073741824 ->Ylpi arr n pl s ->mapped s ->has_heap s ->YWS scan_rate Yyl s(While versioned_test versioned_round)Ylpp.
Proof.
intros Bn Sp M H;assert(Fl:floor_ok versioned_round=true)by(vm_compute;reflexivity).
pose proof(Ylo5 YDb Yyl Ylpo 400 versioned_test versioned_round round_flat(Ylpi arr n pl)Fl ltac:(lia)ltac:(vm_compute;discriminate))as K.
change scan_rate with(YDb+Ylpo);change Ylpp with(2*YI(While versioned_test versioned_round)+round_flat).
intros r t k E Nt W;refine(K _ _ s Sp M H r t k E Nt W).
- intros x v Sx Mx Hx G Nz;exact(Ylpm arr n pl x v Bn Sx Mx Hx G Nz).
- intros x v r0 u Sx Mx Hx G Nz E0 R;split;[|exact(Ylpn arr n pl x v r0 u Bn Sx Mx G Nz E0 R)].
destruct(YgT versioned_round(dec_clock x)u r0 Fl Mx Hx E0 ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room x u Hx Hu(Ykvs(dec_clock x)u r0 R(proj1 Mx)E0)).
Qed.
Lemma field_load(s:state 64 F)x(a w e:word 64)v:Ya s x a ->memory s(a+e)%w=Word w ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const e]))=Some v ->v=ValWord w.
Proof.
intros X M E;refine(YcgE s _ _ _ _ _ M E);cbn[eval extra.OPT_MMAP];unfold Ya in X;rewrite X;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition Ylpr:=match YDi with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))))))=>q|_=>panLang.Skip end.
Definition Ylps:N:=Eval vm_compute in 200+Ylpp.
Theorem Ylpt si pl hdr hp fp sp(s:state 64 F):mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n hdr<=w2n hp ->Ya s(strlit "si")si ->memory s si=Word pl ->YKd s pl hdr ->YWS scan_rate Yyl s YDi Ylps.
Proof.
intros M P O Low Si Obj(Room&arr&n&Arr&Num&Bn&_&Size&Rows).
assert(H:has_heap s)by(exists(w2n hp),hp;split;[exact(proj1 P)|split;[lia|exact(proj1(proj2 O))]]).
assert(Obj0:memory s(si+n2w 0)%w=Word pl)by(rewrite(proj1 WORD_ADD_0);exact Obj).
unfold YDi,Yi,guestFn_is_valid_versioned_hashes;cbn[body].
refine(Y74 _ _ _ _ _ _(Ylo7 _ _ _ _ _ _ _ s _ M H)_);[|shelve];intros v1 V1;pose proof(field_load s _ _ _ _ _ Si Obj0 V1)as ->;clear V1.
apply Ylo7;[|exact M|exact H];intros v2 V2.
lazymatch type of V2 with eval ?st _=_=>pose proof(field_load st(strlit "pl")pl arr(n2w 32)v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Arr V2)as ->end;clear V2.
apply Ylo7;[|exact M|exact H];intros v3 V3.
lazymatch type of V3 with eval ?st _=_=>pose proof(field_load st(strlit "pl")pl(n2w n)(n2w 40)v3 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Num V3)as ->end;clear V3.
apply Ylo7;[|exact M|exact H];intros v4 _.
apply Ylo7;[|exact M|exact H];intros v5 _.
apply Ylo7;[|exact M|exact H];intros v6 _.
apply Ylo7;[|exact M|exact H];intros v7 V7;cbn[eval]in V7;injection V7 as<-.
apply seq_here;[| |exact M|exact H].
- lazymatch goal with|-YWS _ _ ?st _ _=>refine(Ylpq arr n pl st Bn _ M H)end.
exists hp,fp,sp;split;[exact P|split;[exact O|split;[lia|split;[lia|split;[exact Rows|]]]]].
split;[|split;[|exists 0;split;[lia|]]];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros u _ Mu Hu;exact(walk_ok scan_rate Yyl fields(Yloc scan_rate)Ylpr _ u ltac:(vm_compute;reflexivity)Mu Hu).
Unshelve. vm_compute;discriminate.
Qed.
End Rounds.
End Qdro.
Module Qdrp.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3 Qdrb Qdrc.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM QdPz Qdmh Qdpj Qdrd QcFG Qa7j.
Import Qdrg Qdrh Qdri QcFH Qa0b QNL Qdph QqL Qdrk Qdrl Qah0 Qb3E QoZ Qa7f Q7X Q6m Qa7g QaP Qa7i QaXL Qdrm Qdrj Qzp Q2Q Qcf QaN Qkg Qe8 QcFK Qb3D Qdrn QaV5 QcFo Qmw QaTi QaUy QaUx Qan Qa4y QaXV QdKI Qdpl QdMw QFS QaO QfW QaFJ Q26 Qhv QdLI QdQ0 Qfg QeO Qdre Qdrf Qdro Qb1T Q7Z QHP Qao QJ Qke Qel Qe4.
Import QdRf Qc8 Qav Qel Qch Qai Qfg QeO Qdre.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Definition Ylpu(p:prog 64):bool:=Qdpg.hashes_mark p.
Example versioned_once:YcEL Ylpu(strlit "is_valid_versioned_hashes")YsQ/\Ylpu YDi=true.
Proof. Local Transparent Yh guestAst. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh guestAst.
Example vvh_shape:YsQ=DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes")[Var Local(strlit "si")]Ycry.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylpv:FLOOKUP Yh(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(YDi,One)).
Proof. Local Transparent Yh guestAst. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Theorem Ylpw input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->mapped start ->reached QG.entry_call start YDi u ->YWS scan_rate Yyl u YDi Ylps.
Proof.
intros D start Un Sv M At;destruct versioned_once as(Once&Mk).
destruct(YcEM _ _ _ _ start u Once Mk(proj1 M)At)as(b&args&ls&rt&Rb&Call& (vs&Args&Look&_) & ->).
rewrite vvh_shape in Call;destruct Call as(_&Eargs);subst args.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
destruct(Yejj input ctxt s0 k b 0 D Un Sv(N.le_0_l _)Rb)as((hp&fp&sp&Ptr&Order) &si&pl&hdr&_&Si&_&_&Obj& (floor&Hp&Low&_) &Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Si;rewrite Si in Args;injection Args as<-.
rewrite(proj1 Mb)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ Ylpv Look)as(_&Els&_).
refine(Ylpt si pl hdr hp fp sp(set_locals ls(dec_clock b))Mb Ptr Order Low _ Obj Rows).
unfold Ya;cbn[set_locals locals];rewrite Els;reflexivity.
Qed.
 
Definition Ylpx:N:=Eval vm_compute in Ylps+Yyl.
Theorem Ylpy input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->mapped start ->reached QG.entry_call start YDi u ->Yff scan_rate u YDi Ylpx.
Proof.
intros D start Un Sv M At r t j E Nt W;destruct(Ylpw input ctxt s0 k u D Un Sv M At r t j E Nt W)as(Le&G);split;[|exact G].
assert(spare Yyl r<=Yyl)by(destruct r as[[]|];cbn[spare];lia);change Ylpx with(Ylps+Yyl);lia.
Qed.
Definition length_price:N:=Eval vm_compute in Ylps+Yyl+scan_rate*251658241.
Theorem Ylpz:Yjx YDi length_price.
Proof.
refine(YbT _ _ _(Yav _ _ YgS YcZ)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdpg.hashes_heap _ u M B U P At)as[Heap Cap].
destruct(Ylpw input ctxt s0 k u D U P M At r z j E Nt W)as(Le&_).
pose proof(N.mul_le_mono_l _ _ scan_rate Cap);assert(spare Yyl r<=Yyl)by(destruct r as[[]|];cbn[spare];lia).
change length_price with(Ylps+Yyl+scan_rate*251658241);lia.
Qed.
End Qdrp.
Module Qdrq.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec QdKW QbR Qjn QaO QdP Qds Qat QaE.
Local Abbreviation row:=QagB.bloom_log_row.
Local Abbreviation rows:=QagB.bloom_rows.
Import QdKX QDv QcT QlK Qw9 QI6 QdIr QdJ6 Qgt QdPA QdPG QdKY.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:YRT s hp out st pad front ->Ya s(strlit "logs")logs ->Yl05 s logs(Ysl front out) ->Ynl s logs<=31457280 ->QcT.YbM s(Yi guestFn_logs_bloom)41000000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=41000000000000000000000-2000000).
assert(Q:QcT.YbM s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzq;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPC s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:Yl05 u logs(Ysl front out)).
{ refine(Yl06 s u _ _ Data _);intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:Ynl u logs<=31457280).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_& (_& [Lo|Lo]) &_);apply Keep;[left;exact Lo|right;lia]. }
unfold Ynl,Qby.Yaa in Count|-*;rewrite Q;exact Count. }
apply YWn;intros n Nv p Pv i[= <-].
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe u _ _(n2w 8)Lu)(Qby.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe d _ _(n2w 0)Ld)(Qby.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoI u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoI u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(Ynl u logs)(Ynl u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynl;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzq rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qdrq.
Module Qdrr.
Import Qb8x Q4n QHn Q1x Qac QCs.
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
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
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
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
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
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
Import Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 QdP6.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
Import QarI QOf.
Import Qaf Qcg QbE Qbz QkA QDn QgC Qxc Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QoN Qlp QcIG Qct.
Import QZp QXI Qr5 Qael Qaeu Qao QU Qac Qaep Qaex Qaey QBS Qaf0 Qaf2.
Import Qaet QafK QafO.
Import QahU Qrr QGO Qi0 QnJ QAP QaJU.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2.
Import Qw7 Qrk QAF QMR Qju Qagy QahP QahO Qagn QafJ Qmx Qaeh Qaei Qaf1.
Import Qv5 Qek Qel QHj Qe4 Qim Qke IRBackCapBuilderShift QaM QuC Qaa SiteTracker QahS QagC QagD QdP9.
Import Qcq8 Qcpx Qcpw Qcd QdKV QdPA QdPH QdPM QdPN QaE Qat.
Local Opaque evaluate Yh guestAst source_work.
 
Import Qdrq.
Definition bloom_price:N:=41000000000000000000000.
Lemma bloom_lookup:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YDP(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yh.
Lemma no_bloom_body f ps p sh:FLOOKUP Yh f=Some(ps,(p,sh)) ->YDP p=false.
Proof.
intro D;unfold Yh in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yh.
 
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Yy4/\u=s) \/exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YI Yy4+bloom_price.
Lemma call_quote:QbM.normal_quote_using(fun _ _=>None)bloom_only Yy4=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->QcT.YbM(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->QcT.YbM s Yy4 bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)YDP _(fun _ _=>None)bloom_only _ Yy4 bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Yy4,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps Yy4 sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YDP p))(Qci.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Ykzl t raw safe ->Yl05 t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry(start e s:S)he bo raw data m cap:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start YBd e ->reached QG.entry_call start Yy4 s ->Yo e he ->w2n he<=w2n Yz ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->Ykzj e bo raw data m cap ->lreach YBd e Yy4 s ->QcT.YbM s Yy4 bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdUk start s Yy4 M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo e p)in Hp;unfold Yo in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(Qeq.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(Qeq.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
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
match goal with|- QcT.YbM ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yo entry(Yab he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yab he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YRT entry(Yab he(n2w 256))he Yc9 Yc8 YG).
{ unfold YRT;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Ykzm e entry bo raw data m cap he He Rows(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yz)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>Yjg d s0 k ->Ykzn(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjx Yy4 bloom_call_price.
Proof.
intros Two Exits;refine(YkhS d _ _ _).
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YkOE(Yav _ _ Yfy Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:Yda1 start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0p input ctxt s0 k D Roots Next)as Records.
destruct(Yhtd input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSZ start).
{ apply(YdY9 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdZy input ctxt s0 k D Sites Entries)as Inputs.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl04 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkhT d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaE _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(Yl00 input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl0L input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl0O start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Rest r t j E Ok W).
Qed.
End Qdrr.
Module Qdrs.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR.
Definition chunks(x:N):=(heapEnd-x+63)/64.
Lemma Ylq0 x:x<heapEnd ->chunks(x+64)<chunks x.
Proof.
intros L;unfold chunks;pose proof(N.div_mod(heapEnd-x+63)64 ltac:(lia));pose proof(N.mod_lt(heapEnd-x+63)64 ltac:(lia)).
pose proof(N.div_mod(heapEnd-(x+64)+63)64 ltac:(lia));lia.
Qed.
Definition Ylq1 {F} (s:state 64 F) :=match eval s YFu with Some(Val(Word w))=>chunks(w2n w) |_=>0 end.
Local Opaque Yh evaluate.
Lemma Ylq2 {F} (s t:state 64 F) :mapped s ->evaluate(YVN,s)=(None,t) ->Ylq1 t<Ylq1 s.
Proof.
intros M E;pose proof E as Run;unfold YVN in E;destruct(Ya3 _ _ _ _ E)as(u&C&S).
destruct(YxZ _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(Var Global(strlit "sha_st"))),(eval s YFu)as[actual|]eqn:ptr;try discriminate args.
cbn[YFu local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(Ya5w s "p" base idx B I)as A.
pose proof(YaD1 s u _ YFu _ M A C)as Valid.
pose proof(Yo2(strlit "p")YVN 0 eq_refl s base B)as K.
pose proof(Yo2(strlit "i")YVN 64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold Ylq1,YFu;rewrite A,(Ya5w _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn[ValWord];unfold YIv in Valid;unfold word_add at 1;rewrite w2n_n2w;change(w2n(n2w 64:word 64))with 64;rewrite N.mod_small;
[apply Ylq0;lia|change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qdrs.
Module Qdrt.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qdrs QDi QnG QdIw Qa0 QFV.
 
Definition sha_loop_guard:exp 64:=match Y4r with Seq _(Dec _ _ _(Seq(While g _)_))=>g|_=>Const(n2w 0)end.
Lemma sha_shape:Y4r=Seq(match Y4r with Seq a _=>a|_=>panLang.Skip end) (Dec(strlit "i")One(Const(n2w 0)) (Seq(While sha_loop_guard YVN) (match Y4r with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end))).
Proof. reflexivity. Qed.
Definition sha_loop_work:N:=4290000000000.
Lemma Ylq3 F:@Yci F YI YVN 8100.
Proof.
intros s r t k M E G W;refine(N.le_trans _ _ _(Ye8 _(YkVK F)YVN 8078 _ s r t k M E G W)_);vm_compute;first[reflexivity|discriminate].
Qed.
Lemma sha_loop_fine F:@Yci F YI(While sha_loop_guard YVN)sha_loop_work.
Proof.
intros s r t k M E Ok W.
set(inv:=fun(st:state 64 F)n=>mapped st/\ n=1+Ylq1 st).
eapply N.le_trans.
- eapply(Ynt YI sha_loop_guard YVN inv 8100);[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st n v ret u[T ->]guard nz pos Run Good;split.
+intros j;exact(Ylq3 F(dec_clock st)ret u j T Run Good).
+destruct ret as[ex|];[destruct ex|];try lia.
*exfalso;exact(Ya3x YVN eq_refl _ _ Run).
*exists(1+Ylq1 u);split;[|split;[exact(YQ _ _ _ _ Run T)|reflexivity]].
apply N.add_lt_mono_l;exact(Ylq2(dec_clock st)u T Run).
- assert(Cap:Ylq1 s<=chunks 0)by(unfold Ylq1;destruct(eval s YFu)as[[[w]| | ]|];try lia;unfold chunks;apply N.Div0.div_le_mono;lia).
apply N.le_trans with(m:=YI(While sha_loop_guard YVN)+(YI(While sha_loop_guard YVN)+8100)*(1+chunks 0));[apply N.add_le_mono_l,N.mul_le_mono_l;lia|vm_compute;discriminate].
Qed.
Definition sha_env(f:mlstring):=if bool_decide(f=strlit "sha256_finish")then Some 417 else YkVH f.
Lemma sha_env_sound F:@Ydt F sha_env.
Proof.
intros f args p sh n D;unfold sha_env;destruct(bool_decide _)eqn:B;[|exact(YkVK F f args p sh n D)].
apply bool_decide_spec in B;subst f;intros[= <-];exact(QdIw.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition sha_quote:=normal_quote_using(fun _ _=>Some sha_loop_work)sha_env Y4r.
Definition sha_price:N:=Eval vm_compute in match sha_quote with Some k=>k|None=>0 end.
Print sha_price.
Example sha_quote_checked:sha_quote=Some sha_price.
Proof. vm_compute;reflexivity. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem sha_work F:@Yci F YI Y4r sha_price.
Proof.
refine(@YBq F(fun _ _=>Some sha_loop_work)sha_env(sha_env_sound F)Y4r sha_price _ sha_quote_checked).
rewrite sha_shape;cbn[loop_obligations].
split;[vm_compute;repeat split|split;[|vm_compute;repeat split]].
intros extra H;apply some_value in H;subst extra;intros s r t k M E Nt W;pose proof(sha_loop_fine F s r t k M E Nt W);lia.
Qed.
Local Transparent Yh guestAst.
Lemma sha_decl:FLOOKUP Yh(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Y4r,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition requests_table:specs:=[(strlit "heap_mark",Ygf 2);(strlit "heap_release",Ygf 5);(strlit "alloc",Ygf 84);(strlit "sha256",Ygf sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkPs);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(YxX F _ _ _ _ _ sha_decl(sha_work F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y7G _ _ In)as Top;unfold Yje in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YkPR p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Yci F YI(Yi guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(YsU F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Yfm(slice_state z y o c m b))
| |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>apply(Yfm(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y7G _ _ In)as Top;unfold Yje in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
End Qdrt.
Module Qdru.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Definition bloom_marks(p:prog 64):option N:=if YDP p then Some bloom_call_price else None.
Section Marked.
Variable marks:prog 64->option N.
Variable symbolic:exp 64->prog 64->option Yam6.
Fixpoint marked_open(env:mlstring->option Yam6)(p:prog 64):option Yam6:=match marks p with Some n=>Some(Y2r n)|None=>YamB(YI p)(match p with|Dec _ _ _ q=>marked_open env q|Seq a b=>YamA(marked_open env a)(marked_open env b)
|If _ a b=>Yam9 Yam8(marked_open env a)(marked_open env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YamA(env f)(marked_open env q)
|panLang.Call _ f _=>env f|While g b=>symbolic g b|_=>Some(Y2r 0)end)end.
Theorem marked_correct loops prices env callee:(forall g b,YT8 prices(symbolic g b)(loops g b)) ->(forall f,YT8 prices(env f)(callee f)) ->forall p,YT8 prices(marked_open env p)(region_quote marks loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;cbn[marked_open region_quote];(destruct(marks _)as[n|];[exact(YamC prices(Some n))|]);apply YamD;try solve[exact(YamC prices(Some 0))|apply Loops|apply IH|apply YamF;apply IH|apply YamG;apply IH|apply YamF;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply YamF;[apply Calls|apply IH].
Qed.
End Marked.
Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qdrt.requests_hash_price else QdLc.block_known f.
Lemma block_known_sound F:@Ydt F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdLc.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdJ2.requests_decl in D;injection D as _<- _;exact(Qdrt.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))YanH then Some(0,[f])else option_map Y2r(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))YanH then Some(cost f)else block_known f.
Definition log_block_price:N:=Eval vm_compute in match marked_open bloom_marks(fun _ _=>Some(0,[YanI]))known_symbol YiU with Some(n,_)=>n|None=>0 end.
Print log_block_price.
Lemma log_structure:marked_open bloom_marks(fun _ _=>Some(0,[YanI]))known_symbol YiU=Some(log_block_price,YanJ).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma marked_regions_hold {F}(valid:prog 64->state 64 F->Prop)marks:(forall q n,marks q=Some n ->YBK valid q n) ->forall p,region_checks valid marks p.
Proof.
intro H;fix IH 1;intro p;destruct p;cbn[region_checks];(destruct(marks _)as[n|]eqn:E;[exact(H _ _ E)|]);try exact I;try solve[apply IH|split;apply IH].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Lemma loops_checks {F}root(start:state 64 F)loop:forall p,reached_loops root start loop p ->context_checks(reached root start)(fun _=>true)loop p.
Proof.
fix IH 1;intros p;destruct p;cbn[reached_loops context_checks];intro H;split;try reflexivity;try solve[exact H|apply IH,H|destruct H as[L R];split;apply IH;assumption].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH,H.
Qed.
Local Opaque block_known log_block_price bloom_call_price.
Theorem log_calculation cost:region_quote bloom_marks(fun _ _=>Some(cost YanI))(known_env cost)YiU=Some(open_value cost(log_block_price,YanJ)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ log_structure).
- intros;apply named_quote.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply YamC].
Qed.
Theorem log_block_work(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->Yb2 root start Yy4 bloom_call_price ->YanS root start cost ->Yb2 root start Yek(4+cost YanI) ->Yb2 root start YiU(open_value cost(log_block_price,YanJ)).
Proof.
intros root M Bloom Calls Loop.
refine(Y31 bloom_marks(fun _ _=>Some(cost YanI))(known_env cost)(reached root start)(fun _=>true)_ _ YiU _ _ _(log_calculation cost)).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ye1 root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YDP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yc4 YDP _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeY YDP QG.entry_call))in In;rewrite Yl01 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks;unfold YiU,Yi;cbn[guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply some_value' in H;subst extra;exact Loop.
Qed.
Import Qek Qel QhT Qoa Qni QvD.
Theorem log_block_phase_late d:2<=d ->covered_exit_facts_late d ->phase_ok Block log_block_price.
Proof.
intros Two Exits;refine(YbT _ _ _(Yav _ _ YgS(covered_bloom_call_late d Two Exits))).
intros input ctxt s0 k(D&Bloom);cbv zeta;intros cost Calls Loop.
unfold start_setup in D.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
exact(log_block_work _ cost M Bloom Calls Loop).
Qed.
Theorem log_block_closed:phase_ok Block log_block_price.
Proof. exact(log_block_phase_late 17 ltac:(lia) (QdPl.covered_exit_facts_hold Qe4.YcZ Qim.Yfy)). Qed.
End Qdru.
Module Qdrv.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>loops q|Seq a b|If _ a b=>loops a++loops b|While e q=>(e,q)::loops q|_=>[]end.
Definition tx_row:=Eval cbv[loops Yi guestFn_block_rlp_length body Datatypes.app List.nth snd]in snd(List.nth 0(loops(Yi guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition wd_row:=Eval cbv[loops Yi guestFn_block_rlp_length body Datatypes.app List.nth snd Datatypes.app]in snd(List.nth 1(loops(Yi guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition Ylq4 {F}(s:state 64 F) (e:exp 64):N:=match eval s e with Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Lemma Ylq5 {F}(s t:state 64 F)e w d:eval s e=Some(ValWord w)->eval t e=Some(ValWord(w+n2w d)%w)->w2n w<heapEnd->0<d<=64->Ylq4 t e<Ylq4 s e.
Proof.
intros A B H D;unfold Ylq4;rewrite A,B;cbn[ValWord].
unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616.
assert(heapEnd<1099511627776)by(vm_compute;reflexivity).
rewrite(N.mod_small d)by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem Ylq6 {F} g b e n:
@Yci F YI b n->
(forall(s t:state 64 F)r,mapped s->evaluate(b,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylq4 t e<Ylq4 s e)->
@Yci F YI(While g b) (YI(While g b)+(YI(While g b)+n)*(1+heapEnd)).
Proof.
intros Fee Step s r t k M E Nt W.
set(inv:=fun(u:state 64 F)j=>mapped u/\ j=1+Ylq4 u e).
eapply N.le_trans.
- refine(Ynt YI g b inv n _ _ s r t(conj M eq_refl)E Nt k W).
intros u l v o z(Map& ->)G Nz Cl B Good;split.
+exact(fun j=>Fee(dec_clock u)o z j Map B Good).
+assert(Q:o=None \/o=Some panSem.Continue ->exists m,m<1+Ylq4 u e/\ inv z m).
{ intro Active;exists(1+Ylq4 z e);split;[|exact(conj(YQ _ _ _ _ B Map)eq_refl)].
pose proof(Step(dec_clock u)z o Map B Active)as D;unfold Ylq4,dec_clock in D;rewrite eval_set_clock in D;apply N.add_lt_mono_l;exact D. }
destruct o as[o|];[destruct o;try lia|];apply Q;auto.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold Ylq4;destruct(eval s e)as[[[w]|fs|nm fs]|];lia.
Qed.
Print tx_row. Print wd_row.
End Qdrv.
Module Qdrw.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv.
Definition Ylq7(fn:decl 64):=snd(List.nth 0(Qdrv.loops(Yi fn)) (Const(n2w 0),Skip)).
Definition Ylq8:=Ylq7 guestFn_ssz_check_offsets.
Definition split_row:=Ylq7 guestFn_ssz_split_var_list.
Definition Ylq9:=Ylq7 guestFn_decode_bytes_list.
Definition YlqA:=Ylq7 guestFn_decode_requests.
Definition YlqB:=Ylq7 guestFn_decode_stateless_input.
Definition reading {F}(p:prog 64)byte a:=forall(s t:state 64 F)r,evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->exists v,eval s(Ya7H byte a)=Some v.
Lemma YlqC F x sh a es tail:
@reading F(Dec x sh(Op Or(LoadByte a::es))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma YlqD F dst a es tail:
@reading F(Seq(Store dst(Op Or(LoadByte a::es)))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s dst)as[[[w]|fs|nm fs]|];try solve[intros E[->| ->];discriminate].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma YlqE {F} p base d byte:
@reading F p byte(indexed_address base(strlit "i")d)->nested_stride base p=Some 0->nested_stride(strlit "i")p=Some 1->0<d<=64->forall(s t:state 64 F)r,mapped s->evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylq4 t(indexed_address base(strlit "i")d)<Ylq4 s(indexed_address base(strlit "i")d).
Proof.
intros Read Base Step D s t r M E A.
destruct(Read s t r E A)as(v&V).
destruct(Y7U _ _ s _(proj2 M)V)as(w&W&_&H).
refine(Ylq5 s t _ _ d W _ H D).
destruct(Ya7G _ _ _ _ _ W)as(b&i&B&I&J);injection J as ->.
pose proof(YhO _ _ _ Base s b B)as B'.
pose proof(YhO _ _ _ Step s i I)as I'.
rewrite E in B',I';destruct A as[->| ->];[|contradiction].
rewrite(proj1 WORD_ADD_0)in B';rewrite(YuA _ _ _ _ _ d B' I'),Ya9g,N.mul_1_l;reflexivity.
Qed.
Lemma YlqF F:@reading F Ylq8 false(indexed_address(strlit "offs")(strlit "i")8).
Proof. intros s t r;apply Ya9f;reflexivity. Qed.
Lemma YlqG F:@reading F split_row true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold split_row,Ylq7;cbn[Yi body guestFn_ssz_split_var_list loops List.nth snd app];apply YlqC. Qed.
Lemma YlqH F:@reading F YlqA true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold YlqA,Ylq7;cbn[Yi body guestFn_decode_requests loops List.nth snd app];apply YlqD. Qed.
Lemma YlqI F:@reading F YlqB true(indexed_address(strlit "wp")(strlit "i")4).
Proof. unfold YlqB,Ylq7;cbn[Yi body guestFn_decode_stateless_input loops List.nth snd app];apply YlqD. Qed.
End Qdrw.
Module Qdrx.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv.
Import Qdrw QaO.
Definition YlqJ:exp 64:=RField 0(Var Local(strlit "r")).
Definition YlqK:exp 64:=Op Add[YlqJ;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YlqL F x a yes no tail:
@reading F(Seq(If(Cmp Lower x(panLang.Load One a))yes no)tail)false a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp _ _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(panLang.Load One a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval]in V,Z;rewrite Z in V;destruct(eval s x)as[[[w]|fs|nm fs]|];discriminate.
Qed.
Lemma YlqM F:@reading F Ylq9 false YlqK.
Proof. unfold Ylq9,Ylq7;cbn[Yi body guestFn_decode_bytes_list loops List.nth snd app];apply YlqL. Qed.
Definition addr e:exp 64:=Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YlqN {F} (s t:state 64 F)e w:eval s(addr e)=Some(ValWord w)->eval t e=eval s e->evaluate(Ylq9,s)=(None,t)->eval t(addr e)=Some(ValWord(w+n2w 16)%w).
Proof.
intros A B E;unfold addr in*;cbn[eval extra.OPT_MMAP]in A|-*;rewrite B.
destruct(eval s e)as[[[p]|fs|nm fs]|]eqn:P;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhO(strlit "i")Ylq9 1 eq_refl s i I)as I'.
rewrite E in I';unfold Ya in I';rewrite I';injection A as<-.
change(Some(ValWord(p+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
Qed.
Import Qds.
Lemma YlqO {F}(s t:state 64 F)r:mapped s->evaluate(Ylq9,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylq4 t YlqK<Ylq4 s YlqK.
Proof.
intros M E Active;destruct(YlqM F s t r E Active)as(v&V).
destruct(Y7U _ _ s _(proj2 M)V)as(w&A&_&H).
refine(Ylq5 s t YlqK w 16 A _ H ltac:(lia)).
pose proof(YfT Ylq9 eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
refine(YlqN s t YlqJ w A _ E).
pose proof(Ybi(strlit "r")Ylq9 eq_refl s t None E I)as R.
unfold YlqJ;cbn[eval];rewrite R;reflexivity.
Qed.
End Qdrx.
Module Qdry.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv Qdrw Qdrx QbM QcB Qqd QMg.
Definition cap(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition table0:=Yaht.
Lemma sound0 F:@Ydt F(YaW table0).
Proof. exact Yahu. Qed.
Definition amount1:=Eval vm_compute in match normal_quote_using cap(YaW table0) (Yi guestFn_ssz_split_var_list)with Some n=>n|None=>0 end.
Print amount1.
Definition row1:=Eval vm_compute in match YdL(YaW table0)split_row with Some n=>n|None=>0 end.
Definition table1:=table0|+ (strlit "ssz_split_var_list",amount1).
Lemma sound1 F:@Ydt F(YaW table1).
Proof.
refine(Ymx _ _ _(Yi guestFn_ssz_split_var_list)_ _(sound0 F)_ _).
- vm_compute;reflexivity.
- refine(YBq cap _(sound0 F)_ _ _ _).
+unfold Yi;cbn[guestFn_ssz_split_var_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylq6 _ split_row _ row1 _(YlqE _ _ _ _(YlqG F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye8 _(sound0 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount2:=Eval vm_compute in match normal_quote_using cap(YaW table1) (Yi guestFn_decode_bytes_list)with Some n=>n|None=>0 end.
Print amount2.
Definition row2:=Eval vm_compute in match YdL(YaW table1)Ylq9 with Some n=>n|None=>0 end.
Definition table2:=table1|+ (strlit "decode_bytes_list",amount2).
Lemma sound2 F:@Ydt F(YaW table2).
Proof.
refine(Ymx _ _ _(Yi guestFn_decode_bytes_list)_ _(sound1 F)_ _).
- vm_compute;reflexivity.
- refine(YBq cap _(sound1 F)_ _ _ _).
+unfold Yi;cbn[guestFn_decode_bytes_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylq6 _ Ylq9 _ row2 _ YlqO s r t k M E Nt W).
refine(Ye8 _(sound1 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount3:=Eval vm_compute in match normal_quote_using cap(YaW table2) (Yi guestFn_ssz_check_offsets)with Some n=>n|None=>0 end.
Print amount3.
Definition row3:=Eval vm_compute in match YdL(YaW table2)Ylq8 with Some n=>n|None=>0 end.
Definition table3:=table2|+ (strlit "ssz_check_offsets",amount3).
Lemma sound3 F:@Ydt F(YaW table3).
Proof.
refine(Ymx _ _ _(Yi guestFn_ssz_check_offsets)_ _(sound2 F)_ _).
- vm_compute;reflexivity.
- refine(YBq cap _(sound2 F)_ _ _ _).
+unfold Yi;cbn[guestFn_ssz_check_offsets body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylq6 _ Ylq8 _ row3 _(YlqE _ _ _ _(YlqF F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye8 _(sound2 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount4:=Eval vm_compute in match normal_quote_using cap(YaW table3) (Yi guestFn_decode_payload)with Some n=>n|None=>0 end.
Print amount4.
Definition table4:=table3|+ (strlit "decode_payload",amount4).
Lemma sound4 F:@Ydt F(YaW table4).
Proof.
refine(Ymx _ _ _(Yi guestFn_decode_payload)_ _(sound3 F)_ _).
- vm_compute;reflexivity.
- refine(YBq cap _(sound3 F)_ _ _ _).
+unfold Yi;cbn[guestFn_decode_payload body loop_obligations];repeat split.
+vm_compute;reflexivity.
Qed.
Definition amount5:=Eval vm_compute in match normal_quote_using cap(YaW table4) (Yi guestFn_decode_requests)with Some n=>n|None=>0 end.
Print amount5.
Definition row5:=Eval vm_compute in match YdL(YaW table4)YlqA with Some n=>n|None=>0 end.
Definition table5:=table4|+ (strlit "decode_requests",amount5).
Lemma sound5 F:@Ydt F(YaW table5).
Proof.
refine(Ymx _ _ _(Yi guestFn_decode_requests)_ _(sound4 F)_ _).
- vm_compute;reflexivity.
- refine(YBq cap _(sound4 F)_ _ _ _).
+unfold Yi;cbn[guestFn_decode_requests body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylq6 _ YlqA _ row5 _(YlqE _ _ _ _(YlqH F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye8 _(sound4 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount6:=Eval vm_compute in match normal_quote_using cap(YaW table5) (Yi guestFn_decode_stateless_input)with Some n=>n|None=>0 end.
Print amount6.
Definition row6:=Eval vm_compute in match YdL(YaW table5)YlqB with Some n=>n|None=>0 end.
Definition table6:=table5|+ (strlit "decode_stateless_input",amount6).
Lemma sound6 F:@Ydt F(YaW table6).
Proof.
refine(Ymx _ _ _(Yi guestFn_decode_stateless_input)_ _(sound5 F)_ _).
- vm_compute;reflexivity.
- refine(YBq cap _(sound5 F)_ _ _ _).
+unfold Yi;cbn[guestFn_decode_stateless_input body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylq6 _ YlqB _ row6 _(YlqE _ _ _ _(YlqI F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye8 _(sound5 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
End Qdry.
Module Qdrz.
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
Import QaZ QU QT Qa01 QbM QeP Qsz QcT Qat QQ QN QcL.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qia Qa0i QoP QcB Ql2.
Import panProps.
Import Qa31 QaY Qaw Qay Qxs Qv8 Qa00.
Local Opaque evaluate Yh.
Import Qa1h Qa1 Qa0m Qa32 Qa33 Qoe QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl Qoe QKj QyA QL1 QoQ QeP QoP QfK.
Import Qa39 QJ Qtb QyN Qa3d Qek Qke QdPn Qdry QG QrO.
Definition decoder_call_price:=Eval vm_compute in match YdL(YaW table6)Yahv with Some k=>k|None=>0 end.
Example decoder_call_quote:YdL(YaW table6)Yahv=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YI Y8f+1823)+(YI Yaci+(Yab3+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->QcT.YbM s(Yi guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yi guestFn_decode_host_input)with(Seq Y8f Yaci).
apply YsL.
- apply YaXC;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
intros r t k;exact(Yaau(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YQ _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_&Sh&_).
unfold Yaci;apply YaKr with(post:=fun _=>True);[exact Mm| |].
+intros ps p ret ls D;rewrite input_blob_decl in D;injection D as<- <- <-;split;[|auto].
exact(Yab4(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+intros u ls Mu _ r t k;exact(Ye8 _(sound6 F)_ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
Definition caught_decode_price:=YI Ygs+(mapped_host_price+Yai5).
Lemma caught_decoder_work {F}:@YaiC F Ygs caught_decode_price.
Proof.
intros s M D;apply YaKj;[exact M| |exact Yai6].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yh(strlit "decode_host_input")=Some([], (Yi guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _<- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
Definition main_marks(p:prog 64):option N:=match p with|panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YaXI p else None|DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some Yai7 else None|_=>None end.
Definition main_clear_price:=YI Ya1l+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ya1m=
[(Ya1l,main_clear_price);(Ygs,caught_decode_price);(Ya1c,Yai7)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=if bool_decide(f=strlit "htr_new_payload_request")then Some hash else
if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaW YaiA f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ya1m.
Definition main_tail_fixed:=Eval vm_compute in caught_decode_price+1886.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+Yai7))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change Yai7 with 1317.
assert(E:main_tail_fixed=caught_decode_price+1886)by(vm_compute;reflexivity);rewrite E;lia.
Qed.
Local Opaque YaW YaiA main_marks caught_decode_price Yl1K mapped_host_price.
Theorem initial_main {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->Yb2 root start(Yi guestFn_htr_new_payload_request)hash ->Yb2 root start(Yi guestFn_verify_stateless_new_payload)verify ->Yb2 root start(Yi guestFn_main) (Yl1K+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ Yl1I _ _ _ _ checked_initial).
apply(Y31 main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yh(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yi guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yh(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yi guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Ye1;exact(YaiB _ _ _ _ _ D Q).
- apply YTQ;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Ye1;intros s r t k M;exact(YaXG s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yaj8 _ _ _ _ Reach)Shared)r t k).
+apply Ye1,Yai8.
- apply Yaiq.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl1N/\phase_ok Main(Yl1K+main_tail_fixed).
Proof.
split;[exact Yl1P|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(initial_main QG.entry_call(set_clock k s0)hash verify(Yalg guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
Print main_tail_fixed.
End Qdrz.
Module Qds0.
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
Import QaZ QU QT Qa01 QbM QeP Qsz QcT Qat QQ QN QcL.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qia Qa0i QoP QcB Ql2.
Import panProps.
Import Qa31 QaY Qaw Qay Qxs Qv8 Qa00.
Local Opaque evaluate Yh.
Import Qa1h Qa1 Qa0m Qa32 Qa33 Qoe QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl Qoe QKj QyA QL1 QoQ QeP QoP QfK.
Import Qa39 QJ Qtb QyN Qa3d Qek Qke QdPn Qdry QG QrO QdJB Qdrz Qaa.
Import ListNotations.
 
Definition YlqP:=[strlit "evm_init";strlit "fork_init"].
Definition YlqQ:=List.fold_left requote YlqP Yl1H.
Lemma YlqR {F}:@Ydt F(YaW YlqQ).
Proof.
intros f ps p ret price D Q s r t k M.
assert(Env:YiD p s(YaW Yl1H)).
{ intros g args body sh n L V. apply Ye1.
exact(Yl1I _ _ _ _ _ L V). }
exact(YkV6 p s YlqP Yl1H Env f ps p ret price D Q s r t k(reached_root _ _)M).
Qed.
Definition YlqS:=fine_prefix 14(YaW YlqQ) (Yi guestFn_main).
Definition short_price:N:=Eval vm_compute in match fst YlqS with Some v=>v|None=>0 end.
Print short_price.
Example short_checked:YlqS=(Some short_price,Ya1m).
Proof. vm_cast_no_check(eq_refl(Some short_price,Ya1m)). Qed.
Local Opaque YaW YaiA main_marks caught_decode_price short_price mapped_host_price.
Theorem YlqT {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->Yb2 root start(Yi guestFn_htr_new_payload_request)hash ->Yb2 root start(Yi guestFn_verify_stateless_new_payload)verify ->Yb2 root start(Yi guestFn_main) (short_price+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ YlqR _ _ _ _ short_checked).
apply(Y31 main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yh(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yi guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yh(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yi guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Ye1;exact(YaiB _ _ _ _ _ D Q).
- apply YTQ;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Ye1;intros s r t k M;exact(YaXG s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yaj8 _ _ _ _ Reach)Shared)r t k).
+apply Ye1,Yai8.
- apply Yaiq.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl1N/\phase_ok Main(short_price+main_tail_fixed).
Proof.
split;[exact Yl1P|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(YlqT QG.entry_call(set_clock k s0)hash verify(Yalg guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
End Qds0.
Module Qds1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfT Qa0X QaC Qa0 QbJ Qa18 Qa0n QaO Qa5 Qa1D.
 
Definition due {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 675 else
if mode=? 0 then if bool_decide(Ya t Ygn(n2w 2))then 1 else 221 else 221.
Lemma YlqU {F}(t:state 64 F):due 0 t<=221.
Proof. unfold due;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 675 else if mode=? 2 then 896 else 0.
Definition balance(bytes:N)fs mode:=167*bytes+299*chain_work fs+pending mode+221.
Lemma reserved_push p q floor fs f:floor<=q ->q+88<=p ->balance(q-floor) (f::fs)2+675<=balance(p-floor)fs 1.
Proof. unfold balance;cbn[chain_work];destruct f;cbn[Ya9w];change(pending 2)with 896;change(pending 1)with 675;lia. Qed.
Theorem reserved_iteration {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s Ygn(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YkK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaK t hp' fp sp' /\ Ybz hp' fp sp' /\ Ya t YbL root' /\
Ya t Ygn(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\
balance(w2n sp'-w2n fp)fs' mode+675<=balance(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhf _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHb _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbL root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaK z next fp sp ->Ybz next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var Ygn(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcQ s(set_var Ygn(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcI;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold balance;change(pending 1)with 675;change(pending 0)with 0;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAG entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaK u next fp q);unfold YaK;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcI;[discriminate|exact Top']|split;[apply YcI;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|apply reserved_push;assumption]]]]].
Qed.
End Qds1.
Module Qds2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J Qds1.
Definition YlqV {F} (s:state 64 F)rank:=
(rank=0/\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yw8 s hp fp sp root fs mode/\
rank=balance(w2n sp-w2n fp)fs mode.
Lemma YlqW {F} (s t:state 64 F)hp fp sp root rv slot fs:Yw8 s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YkK,s)=(None,t) ->exists rank,rank+due 0 t<=balance(w2n sp-w2n fp) (BranchFrame slot::fs)0/\ YlqV t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFv s t hp fp sp scratchEnd br root rv slot fs(w2n sp-w2n fp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHt s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(balance(w2n sp-w2n fp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold balance;cbn[chain_work Ya9w];change(pending 0)with 0.
- change(pending 2)with 896.
assert(Z:due 0 t=1)by(unfold due;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(YlqU t);lia. }
split;[exact(YQ _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHp in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma YlqX {F} (s t:state 64 F)hp fp sp root fs mode:Yw8 s hp fp sp root fs mode ->evaluate(snd YkK,s)=(None,t) ->exists rank,rank+due mode t<=balance(w2n sp-w2n fp)fs mode/\ YlqV t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHH s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)as(next&mode&_&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(balance(w2n sp-w2n fp) (f::fs)mode);split;[|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
{ unfold Yoj in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold balance;change(due 2 t)with 221;change(pending 2)with 896;try change(pending 1)with 675;try change(pending 0)with 0;lia. }
unfold Yw8;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA9 s Md Top)in Run.
destruct(YcY _ _ _ _ Run)as(w& [= <-] & ->).
exists 0;split;[unfold balance;match goal with|-context[due 0 ?u]=>pose proof(YlqU u)end;lia|left;split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(YlqW s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG3 s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHj s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(balance(w2n sp-w2n fp)fs 0);split;[unfold balance;cbn[chain_work Ya9w];pose proof(YlqU t);lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yw8;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(reserved_iteration s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
exists(balance(w2n sp'-w2n fp)fs' mode);split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yw8;repeat first[assumption|split].
Qed.
End Qds2.
Module Qds3.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaO QQ Qat QaE QcS Qw9 QbM QcB QcT.
Open Scope N_scope.
Local Opaque evaluate source_work.
 
Fixpoint changed_quote key env(p:prog 64):option N:=if framed key p then Some 0 else
match p with|Dec _ _ _ b=>option_map(N.add(YI p)) (changed_quote key env b)
|Seq a b=>if framed key a then
match YdL env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j)) |_,_=>None end
else YdL env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YI p+N.max i j) |_,_=>None end|_=>YdL env p
end.
Lemma YlqY {F} key env: @Ydt F env ->forall p n,changed_quote key env p=Some n ->forall(s t:state 64 F)k,mapped s ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key<>FLOOKUP(locals s)key ->source_work YI p s=Some k ->k<=n.
Proof.
intros Prices;fix IH 1;intros p n Q s t k M E D W.
replace(changed_quote key env p)with(if framed key p then Some 0 else match p with|Dec _ _ _ b=>option_map(N.add(YI p)) (changed_quote key env b)
|Seq a b=>if framed key a then match YdL env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j))|_,_=>None end else YdL env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YI p+N.max i j)|_,_=>None end|_=>YdL env p end)in Q by(destruct p;reflexivity).
destruct(framed key p)eqn:Fr.
{ exfalso;apply D;exact(Ybi key p Fr s t None E Logic.I). }
destruct p;try exact(Ye8 _ Prices _ _ Q s None t k M E ltac:(discriminate)W).
- destruct(changed_quote key env p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try discriminate E.
rewrite<-Ya7 in W.
match type of W with context[source_work _ _ ?u] =>destruct(YaL YI p u)as[j J];rewrite J in W;destruct(evaluate(p,u))as[r z]eqn:B;injection E as -> <-;assert(L:j<=a)by(refine(IH _ _ A u z j M B _ J);intro Same;apply D;eapply(Ya7R key m s z);[exact Same|];intros Diff;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)end.
injection W as<-;lia.
- destruct(framed key p1)eqn:Left;[|exact(Ye8 _ Prices _ _ Q s None t k M E ltac:(discriminate)W)].
destruct(YdL env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(evaluate(p1,s))as[[r|]u]eqn:L;[discriminate E|].
rewrite<-?Ya7 in W.
destruct(YaL YI p1 s)as[i I],(YaL YI p2 u)as[j J].
rewrite I,J in W;injection W as<-.
pose proof(Ye8 _ Prices _ _ A s None u i M L ltac:(discriminate)I).
rewrite<-(Ybi key p1 Left s u None L Logic.I)in D.
pose proof(IH _ _ B u t j(YQ _ _ _ _ L M)E D J).
change(1+(i+j)<=1+(a+b));lia.
- destruct(changed_quote key env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(eval s e)as[[[v]|xs|nm xs]|];try discriminate E.
destruct(negb _);rewrite<-Ya7 in W;match type of E with evaluate(?q,_)=_=>destruct(YaL YI q s)as[j J];rewrite J in W;first[pose proof(IH _ _ A s t j M E D J)|pose proof(IH _ _ B s t j M E D J)]end;injection W as<-;lia.
Qed.
End Qds3.
Module Qds4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB.
Import Qds3 QcS.
Definition other:=match snd YkK with If _ _ b=>b|_=>panLang.Skip end.
Definition get2:=match other with If _ a _=>a|_=>panLang.Skip end.
Definition get0:=match other with If _ _ a=>a|_=>panLang.Skip end.
Definition cheap:=changed_quote Ygn(fun _=>None)get0.
Lemma YlqZ:cheap=Some 88.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylqa {F} (s t:state 64 F)i a b j:Ya s Ygn(n2w 0) -> (n2w 0:word 64)<>n2w i ->evaluate(If(Cmp Equal(Var Local Ygn)(panLang.Const(n2w i)))a b,s)=(None,t) ->source_work YI(If(Cmp Equal(Var Local Ygn)(panLang.Const(n2w i)))a b)s=Some j ->exists k,evaluate(b,s)=(None,t) /\source_work YI b s=Some k/\j=4+k.
Proof.
intros M Diff E W.
assert(G:eval s(Cmp Equal(Var Local Ygn)(panLang.Const(n2w i)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(n2w 0=(n2w i:word 64)))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
rewrite(YnW _ _ _ _ G)in E.
destruct(YaL YI b s)as[k K].
exists k;split;[exact E|split;[exact K|]].
rewrite Ya7 in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite Ya7 in K;rewrite K in W;change(Some(4+k)=Some j)in W;congruence.
Qed.
Lemma Ylqb {F}(s t:state 64 F)j:Ya s Ygn(n2w 0) ->Ya t Ygn(n2w 2) ->mapped s ->evaluate(snd YkK,s)=(None,t) ->source_work YI(snd YkK)s=Some j ->j<=96.
Proof.
intros S T Map E W.
destruct(Ylqa s t 1 YaHc other j S ltac:(discriminate)E W)as[k[A[B ->]]].
destruct(Ylqa s t 2 get2 get0 k S ltac:(discriminate)A B)as[h[L[R ->]]].
assert(P:@Ydt F(fun _=>None))by(intros f ps p sh n Eq;intros;discriminate).
assert(D:FLOOKUP(locals t)Ygn<>FLOOKUP(locals s)Ygn)by(rewrite S,T;discriminate).
pose proof(YlqY Ygn _ P get0 88 YlqZ s t h Map L D R);lia.
Qed.
End Qds4.
Module Qds5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB QdRy Qda8 Qda9 QeO Qds1 Qds2 Qds4.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Yci F YI(snd YkK)price.
Hypothesis Max:price<=67400000000000.
Definition Ylqc:=100000000000.
Definition scan_cost_from_row n:=YI witness_scan+price+Ylqc*n.
Definition running(s:state 64 F)n:=exists d,YlqV s d/\ n=Ylqc*d.
Theorem ranked_scan_from_row(s:state 64 F)rank:YlqV s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YI witness_scan s=Some k ->k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W.
assert(I:running s(Ylqc*rank))by(exists rank;auto).
assert(L:k+owed 0 r t<=YI witness_scan+price+(Ylqc*rank)).
{ refine(Yl5S 0 _ _ running price _ _ _ s r t I E Nt _ W).
- intros;lia.
- intros z n v res u(d&Inv& ->)Guard NZ Clock Body Good j J.
destruct Inv as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
+change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
+pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
destruct res as[exit|].
*destruct exit;try(unfold owed;destruct(resumes _);lia);exfalso;exact(YaHv _ _ Body).
*destruct(YlqX(dec_clock z)u hp fp sp root frames mode Config Body)as(m&Lt&Next).
assert(Bill:j+YI witness_scan<=Ylqc*due mode u).
{ assert(S:YI witness_scan<=100)by(vm_compute;discriminate).
unfold due,Ylqc;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(YlKA(dec_clock z)u j _ Md D Map Body J).
destruct(mode=?0)eqn:Z;[|lia].
destruct(bool_decide(Ya u Ygn(n2w 2)))eqn:U;[|lia].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
pose proof(Ylqb(dec_clock z)u j Md U Map Body J);lia. }
exists(Ylqc*m);fold witness_scan.
assert(S:0<YI witness_scan)by(vm_compute;reflexivity).
split;[unfold Ylqc in*;lia|split;[exists m;auto|unfold Ylqc in*;lia]]. }
unfold scan_cost_from_row;lia.
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->after_declarations s(Yi guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YI witness_scan u=Some k ->k<=scan_cost_from_row(167*(scratchEnd-scratchStart)+896)).
Proof.
intros M P O;cbn[Yi guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:YlqV entry(balance(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yw8;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbL(n2w 0) /\ Ya entry Ygn(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:balance(w2n sp-w2n fp) []1<=167*(scratchEnd-scratchStart)+896).
{ unfold balance;change(pending 1)with 675;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End RowPrice.
End Qds5.
Module Qds6.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcB Qa5W Qa5Y QAb Qa3I Qa5Z Qa5X QbM Qa0Y QcT Qau QT QN QQ Qat QfN Qa1Y Qa0X QbR Qnn QJ QdIv.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qqd QdYP QdYS QdIs Qw9.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5W QcT QT Qau Qa0Y QQ QoP QaE QPk Qdmi Qds5 Qdmm.
Lemma Ylqd:decoder_row<=67400000000000.
Proof. vm_compute;discriminate. Qed.
Definition decoder_from_row price:=declaration_work(Yi guestFn__decode_witness_node_body)
(1+scan_cost_from_row price(167*(scratchEnd-scratchStart)+896)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp:
@Yci F YI(snd YkK)price ->price<=67400000000000 ->mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->QcT.YbM s(Yi guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid Max M P O;apply YWn.
eapply Ya9s;[|exact(ordered_scan_from_row price Paid Max s hp fp sp M P O)].
intros u bound r t k;exact(YaIW witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match YasX(YaW capped_prices) (YasT(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:YasX(YaW capped_prices) (YasT(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaW decoder_from_row YasT decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3J F(Yi guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yci F YI(snd YkK)decoder_row)by exact(Ye8 _(Qdmm.pair_env F)_ _ Qdmm.YkaL).
assert(Node:@Yaf0 F(strlit "_decode_witness_node") (YasT(decoder_from_row decoder_row))).
{ apply(YasW _(Yi guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasU F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row Ylqd)). }
exact(Yaf8 _ _ _(capped_prices_sound F) (YafG _ _ _(capped_prices_sound F)Node)Yaez _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yi guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->Yb2 root start(Yi guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End Qds6.
Module Qds7.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QdIv QAG QjZ QbM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QxQ Qds6.
Theorem decoder_capped:Yjx decoder_body capped_decoder_price.
Proof.
refine(YbT _ _ _ YcZ);intros input ctxt s0 k(_&_&_&_&_&_&_&_&_&W).
exact(reached_decoder _ _ W).
Qed.
Definition capped_state_init:N:=Eval vm_compute in match YkeS capped_decoder_price with Some k=>k|None=>0 end.
Print capped_state_init.
Example capped_init_checked:YkeS capped_decoder_price=Some capped_state_init.
Proof. vm_compute;reflexivity. Qed.
Theorem init_capped:phase_ok Init capped_state_init.
Proof. refine(YkSq _ _ _ _ _ decoder_capped);intros start D;exact(YkeT _ start _ _ capped_init_checked D). Qed.
End Qds7.
Module Qds8.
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
Import Qdpn QdrJ Qdqx QdrL.
Section Free.
Context {a:N} {F:Type}.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with|crepLang.Tick=>true|crepLang.Seq x y=>ticks_only x&&ticks_only y|_=>false end.
Definition rebate(p:crepLang.prog a):N:=if ticks_only p then 1 else 0.
Fixpoint free_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>YakP s v e(free_layer lower q)
|crepLang.Seq q r=>sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r)
|crepLang.If e q r=>YlnY s e q r(free_layer lower q s) (free_layer lower r s)
|crepLang.While e q=>loop_grade(free_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAM k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>free_layer(fun _ _=>0)
|Datatypes.S n=>free_layer(free_grade n)end.
Definition free_steps p(s:crepSem.state a F) :=free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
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
Import Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D Qa4E.
Local Open Scope fmap_scope.
Import Qdpn QdrJ QdrL.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import Qds8.
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint span(p:crepLang.prog a):N:=match p with|crepLang.Tick=>rate|crepLang.Seq x y=>span x+span y|_=>0 end.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Tick=>1+(post-rate)
|crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>if ticks_only q then seg r post-span q else seg q(seg r post)
|crepLang.If e q r=>comparison_cost e+N.max(seg q(post+1)) (seg r(post+1))
|crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>fee name-rate|Some(_,None)=>(1+fee name+(post-rate)-rate) |Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with|crepLang.Tick=>rate-post|crepLang.Seq x y=>if ticks_only x then span x-seg y post+surplus y post else surplus x(seg y post)
|crepLang.Dec _ _ x=>surplus x post|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r)
|crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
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
all:destruct k as[[rts[[tag h]|]]|];cbn[YAM due]in*.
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
Lemma Ylqe lower p(s:crepSem.state a F)st:ticks_only p=true ->crepSem.evaluate(p,s)=(None,st) ->free_layer lower p s=1/\ rate*(crepSem.clock s-crepSem.clock st)=span p.
Proof.
revert s st;induction p;intros s st T E;try discriminate T;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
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
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_layer lower p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all:cbn[surplus seg free_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold YakP. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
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
destruct(ticks_only p1)eqn:T;[destruct(Ylqe lower _ _ _ T A)as[One Paid]|].
all:cbn[due]in left;pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
all:assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok nt);replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- unfold YlnY. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T;rewrite E;
[specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];destruct outcome as[[| | | | | | ]|];cbn[due]in*;lia.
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
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YIj due]in*;try solve[injection E as<- <-;cbn[due];lia].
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
End Qds9.
Module QdsA.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=if bool_decide(f=strlit "bswap64")then 1%nat else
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
Definition reserve(f:funname) :nat:=if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else
if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "compute_jumpdests")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition cheap(q:prog 64):bool:=match q with|Seq(Assign _ x _)_=>bool_decide(x=strlit "again")
|Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q")
|Dec x _ _ _=>bool_decide(x=strlit "left")
|_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with|If _ p r=>short_go p||short_go r|Assign _ x _=>bool_decide(x=strlit "go")
|_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with|If e p r=>If e(delay p)(delay r)
|Assign _ _ _=>q|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t)
|_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with|Dec x _ _ _=>bool_decide(x=strlit "mid")
|Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) ||
(bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b))
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(sparse(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrL Qds8 Qds9 QdsA.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))QdsA.down.
Definition fee_step r(f:funname->N):=let m:=alist_to_fmap(List.map(fun p=>(fst p,invoice f r(fst p) (snd p)))prgs)in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0|Datatypes.S k=>fee_step r(fees r k)end.
Definition fee5:=fees 5 26.
Definition entry_ok(f:funname->N) (p:funname*crepLang.prog 64):=andb(N.leb(invoice f 5(fst p) (snd p)) (f(fst p))) (N.leb(cycles f 5(snd p))5).
Lemma checked_table:List.forallb(entry_ok fee5)prgs=true/\ fee5(strlit "main")<=5.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate5:table_rate fee5 5(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap QdsA.down)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP QdsA.down name)as[[args body]|]eqn:L; [|discriminate]. injection H as<- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
End QdsB.
Module QdsC.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition reserve(f:funname) :nat:=if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "run_frames")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"process_general_purpose_requests"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"validate_headers";"_decode_witness_node_body";"trie_walk";"sort_elems";"compute_jumpdests";"is_valid_versioned_hashes"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then(if calls_pair q then 1%nat else O)else n.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(mark n b)
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(prefix(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=mark(reserve(name f))(body f);fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End QdsC.
Module QdsD.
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
Definition entry_fee(n:funname):nat:=if bool_decide(n=strlit "sha256_block")then 25%nat else
if bool_decide(n=strlit "sha256_pair")then 43%nat else
if bool_decide(n=strlit "fq_mul")then 8%nat else O.
Fixpoint cticks(k:nat)(p:crepLang.prog a) :=match k with O=>p|Datatypes.S j=>crepLang.Seq crepLang.Tick(cticks j p)end.
Definition billed(m:fmap funname(list N*crepLang.prog a)):=FMAP_MAP2(fun '(name,(ns,p))=>(ns,cticks(entry_fee name)p))m.
Definition charge(s:crepSem.state a F):=crepSem.set_code(billed(crepSem.code s))s.
Definition code_rel ctxt m:=crep_to_loopProof.code_rel ctxt(billed m).
Definition rels(s:crepSem.state a F) (t:loopSem.state a F)ctxt l:=state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l:rels s t ctxt l ->crepSem.clock s=clock t.
Proof. intros(S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->FLOOKUP(billed m)f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval(charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p:crepLang.prog a) (s:crepSem.state a F)budget:=forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->exists ck u,ck<=budget/\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(nc_res res,u) /\
state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.
Definition atomic {a}(p:crepLang.prog a):Prop:=match p with|crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False|_=>True end.
Lemma atom_code {a F} p(s:crepSem.state a F)r u:atomic p ->crepSem.evaluate(p,s)=(r,u) ->crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn[atomic];intros A E;try contradiction;rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;rewrite ?eval_charge;try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;cbn[charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation(p:crepLang.prog a)b:crep_block_ticks p=Some b ->atomic p ->forall s:crepSem.state a F,simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct(Qa49.source_block_simulation p b P(charge s)r(charge u)t ctx l(atom_code _ _ _ _ A E)ok R)as(k&v&B&T&S&M&G&C&Post).
exists k,v;repeat(split;[assumption|]);destruct r as[[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval:forall(s:crepSem.state a F) (e:crepLang.exp a)v t ctxt tmp l p le ntmp nl,crepSem.eval s e=SOME v/\
state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\
code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t) /\
compile_exp ctxt tmp l e= (p, (le, (ntmp,nl))) /\
vmax ctxt<tmp ->exists ck st,evaluate(nested_seq p,set_clock(clock t+ck)t) = (NONE,st) /\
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
End QdsD.
Module QdsE.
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
Import QdsD.
Lemma expression_clock_witness {a F} ps price(s:crepSem.state a F)t ctxt l ck st:Yak9 ps=Some price ->rels s t ctxt l ->evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->crepSem.clock s=clock st ->ck=price.
Proof. exact(Qa47.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a:N} {F:Type}.
Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n:simulation_within c1 s m ->
(forall u,crepSem.evaluate(c1,s)=(None,u) ->simulation_within c2 u(n u)) ->simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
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
Theorem branch_simulation(s:crepSem.state a F)e c1 c2 m n:simulation_within c1 s m ->simulation_within c2 s n ->simulation_within(crepLang.If e c1 c2)s(branch_price s e m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold branch_price.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
set(c:=if negb(bool_decide(w=n2w 0))then c1 else c2)in H.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakE e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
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
exists(ck1+ (ck2+1)),
(dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1+1)t1))).
split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false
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
(forall w,crepSem.eval s e=Some w ->let u:=crepSem.set_locals(crepSem.locals s|+ (v,w))s in simulation_within prog u(b u)) ->simulation_within(crepLang.Dec v e prog)s(YakP s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold YakP.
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
{ eapply expression_clock_witness; [exact(YakE e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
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
assert(Hpost: (r0=NONE \/ (exists n,r0=SOME(crepSem.Break n)) \/
(exists n,r0=SOME(crepSem.Continue n))) ->locals_rel ctxt l(crepSem.res_var(crepSem.locals st0)
(v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' :locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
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
(forall w,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) ->
(crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=limit) ->
(forall w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s)+YIj r(budget st)<=limit/\
((r=None \/r=Some(crepSem.Continue 0)) ->simulation_within(crepLang.While e c)st(budget st))) ->simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price YaE7.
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
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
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
{ eapply expression_clock_witness; [exact(YakE e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne:r<>SOME crepSem.Error)by(intros ->;cbn in H;injection H as<- _;congruence).
assert(nw:w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(YaE7 _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')as(ck2&t2&B2&T&Q1&Q2&Q3&Q4&P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop:forall K,evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,set_clock(clock t+ (ck1+K))t) =match(let '(r,s0) :=cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),set_clock(clock st' +K)st'))in
match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end)with| (NONE,s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Continue 0),s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Break 0),s) =>cut_res l(NONE,s)
| (res,s) => (exit_loop res,s)end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite<- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt:forall r',q=SOME r' ->r' <>TimeOut ->forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2+j))st') =
(q,set_clock(clock t2+j)t2))by(intros r' ->Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | |k|k|vs|eid|f]|];subst q.
*congruence.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct k as[|k].
-- injection H as<- <-.
exists(ck1+ (ck2+1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YIj]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YIj]in cost;lia|]. split.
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
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakE e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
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
Hypothesis YaE7:forall s w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s) +YIj r(budget st) <=budget s.
End WhilePrice.
End QdsE.
Module QdsF.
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
Import Qa4E QdsD.
Section Calls.
Context {a:N} {F:Type}.
Definition priced_execution p(s:crepSem.state a F)budget:=forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->exists ck q u,ck<=budget/\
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
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:evaluate(compile ctx live p,set_clock n t)=(q,u) ->evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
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
(forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) ->call_entry s fname argexps p st ->crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->simulation_within(crepLang.Call caltyp fname argexps)s(comparisons argexps+ (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) +callee+YAM caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea;
[|injection H as<- _;congruence].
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
{ pose proof(Eargs 0)as E. assert(delta:YakK(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite<-(N.add_0_r(comparisons argexps));apply YakL; [apply YakJ;eapply YakD; [apply Forall_forall;intros;apply YakE|exact C]|apply YakN]. }
pose proof(YakG _ _ delta _ _ _ E).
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
assert(Hseq:forall extra rt1 rt2,evaluate(nested_seq(p++MAP2 Assign nargs les++ [Call rt1(SOME loc)nargs rt2]),set_clock(clock t+ (ck1+extra))t) =let '(r,s0) :=evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2+extra)st2)in
match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd:forall rts,ALL_DISTINCT rts=true ->ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt+1)) =true)by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s=? 0)eqn:Eck.
{  
injection H as<- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YAM];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YAM];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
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
assert(Hq:forall j,q<>NONE -> (forall n,q<>SOME(Break n)) ->
(forall n,q<>SOME(Continue n)) ->q<>SOME TimeOut ->evaluate(body,set_clock(clock st2 - 1+ (ck2+j)) (set_locals env st2)) =
(q,set_clock(clock t1+j)t1)).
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
-  
injection H as<- <-. exists(ck1+ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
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
-  
destruct caltyp as[[rts hdl]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs=? LENGTH rts)eqn:Elr;cbn[negb]in H;
[|injection H as<- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers;
[|injection H as<- _;congruence].
injection H as<- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)as(nl' &Enl&Lnl&Hdom&Hdist).
assert(Hrv:rt_vars(vars ctxt)rts(vmax ctxt+1) =nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X:=set_vars nl' (MAP wlab_wloc retvs)
(set_locals(inter(locals st2)l) (set_clock(clock t1+1)t1))).
assert(HX:domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in*. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1+ (ck2+1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
*cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2+1)_ env body _ _(Hgv' _) (Hfind _)ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true
by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false
by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
*split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite<- Elr. reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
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
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)as(ck3&q3&t3&B3&T3&W1&W2&W3&W4&Eq3&P3).
assert(Hev:forall E3,evaluate(Seq Tick cpe,set_var en(Word eid) (set_locals L2(set_clock(clock t1+ (1+ck3+E3))t1))) =evaluate(cpe,set_clock(clock th+ (ck3+E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with|- context[(?x=? 0)] =>replace(x=? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with|- evaluate(?p, ?x) =evaluate(?p, ?y) =>replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1+ (ck2+ (1+ck3+0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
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
exists(ck1+ (ck2+ (1+ck3+2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3:domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3+2)t3)with(set_clock(clock(set_clock(clock t3+1)t3) +1)
(set_clock(clock t3+1)t3))by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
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
exists(ck1+ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
-- cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var(vmax ctxt+1) (Word eid)
(set_locals(inter(locals st2)l) (set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
*cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
*split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
injection H as<- <-. exists(ck1+ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAM];lia|]. split.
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
Import QdsD QdsE QdsF.
Section ExecutionGrade.
Context {a:N} {F:Type}.
Definition grader:=crepLang.prog a ->crepSem.state a F ->N.
Definition call_parts(child:grader) (s:crepSem.state a F) (kind:option(list N*option(word a*crepLang.prog a)))name es:=match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with|Some args,Some(ns,p) =>if crepSem.clock s=? 0 then(0,0)else
let st:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s)in(child p st,match kind with|Some(_,Some(eid,h)) =>match crepSem.evaluate(p,st)with| (Some(crepSem.Exception ex),u) =>if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0|_=>0 end|_=>0 end)
|_,_=> (0,0)end.
Definition loop_grade(body more:crepSem.state a F ->N)e c(s:crepSem.state a F) :=match crepSem.eval s e with|Some(panSem.Word w) =>if negb(bool_decide(w=n2w 0))then
if crepSem.clock s=? 0 then 0 else
let st:=crepSem.dec_clock s in
let '(r,u):=crepSem.evaluate(c,st)in
comparison_cost e+body st+YIj r(more u)else comparison_cost e+2|_=>0 end.
Fixpoint grade_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>YakP s v e(grade_layer lower q)
|crepLang.Seq q r=>sequence_price q s(grade_layer lower q s) (grade_layer lower r)
|crepLang.If e q r=>branch_price s e(grade_layer lower q s) (grade_layer lower r s)
|crepLang.While e q=>loop_grade(grade_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAM k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>grade_layer(fun _ _=>0)
|Datatypes.S n=>grade_layer(execution_grade n)end.
Definition crep_steps p(s:crepSem.state a F) :=execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower:grader)s k name es:
(forall p st,crepSem.clock st<crepSem.clock s ->simulation_within p st(lower p st)) ->let '(bc,hc):=call_parts lower s k name es in
simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAM k hc).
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
(forall p st,crepSem.clock st<cap ->simulation_within p st(lower p st)) ->forall p s,crepSem.clock s<=cap ->simulation_within p s(grade_layer lower p s).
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
Import Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D Qa4E.
Local Open Scope fmap_scope.
Import QdsD QdsG.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Tick=>1+(post-rate)
|crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>seg q(seg r post)
|crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1|crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>(N.of_nat(entry_fee name)+fee name)-rate|Some(_,None)=>1+((N.of_nat(entry_fee name)+fee name)+(post-rate)-rate) |Some(_,Some(_,h))=>3+((N.of_nat(entry_fee name)+fee name)+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r)
|crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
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
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YAM due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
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
all:destruct k as[[rts[[tag h]|]]|];cbn[YAM due]in*.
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
- unfold YakP. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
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
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YIj due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QdsD QdsG QdsH QdsC.
Definition join(x y:crepLang.prog 64):=match x with crepLang.Tick=>y|_=>match y with crepLang.Tick=>x|_=>crepLang.Seq x y end end.
Fixpoint erase(p:crepLang.prog 64):crepLang.prog 64:=match p with|crepLang.Dec n e q=>crepLang.Dec n e(erase q)
|crepLang.Seq x y=>join(erase x) (erase y)
|crepLang.If e x y=>crepLang.If e(erase x) (erase y)
|crepLang.While e q=>crepLang.While e(erase q)
|crepLang.Call(Some(v,Some(k,q)))f es=>crepLang.Call(Some(v,Some(k,erase q)))f es|_=>p end.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrL Qds8 Qds9 QdsC QdsI Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Section Transport.
Context {F:Type}.
Definition stripped(s:crepSem.state 64 F)k:=set_clock k(set_code(FMAP_MAP2(fun '(_,(ns,p))=>(ns,erase p)) (code s))s).
Definition follows(g h:@grader 64 F)p(s:crepSem.state 64 F) :=forall r t k,crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->clock s<=k ->exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s k)=(r,stripped t l) /\
h(erase p) (stripped s k)<=g p s.
Lemma Ylqf(p:crepLang.prog 64):ticks_only p=true->erase p=crepLang.Tick.
Proof.
induction p;cbn[ticks_only];intro H;try discriminate;try reflexivity.
apply Bool.andb_true_iff in H as[L R]. cbn[erase];rewrite IHp1,IHp2 by assumption;reflexivity.
Qed.
Lemma Ylqg g h(s:crepSem.state 64 F)p q:follows(free_layer g) (grade_layer h)p s ->
(forall m,crepSem.evaluate(p,s)=(None,m)->follows(free_layer g) (grade_layer h)q m) ->follows(free_layer g) (grade_layer h) (crepLang.Seq p q)s.
Proof.
intros P Q r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run;rewrite crepSem.fcl_evaluate in Run.
cbn[erase grade_layer free_layer];unfold sequence_price.
destruct(crepSem.evaluate(p,s))as[a m]eqn:A.
destruct(P a m k A ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)Le)as(j&J&B&C).
unfold join;remember(erase p)as x in B,C|-*.
assert(No:x<>crepLang.Tick ->rebate p=0).
{ intro N;unfold rebate;destruct(ticks_only p)eqn:T;[exfalso;apply N;rewrite Heqx;now apply Ylqf|reflexivity]. }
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrJ QdrL Qds8 Qds9 QdsC QdsI Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdsJ Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ylqh(s:crepSem.state 64 F)k:eval(stripped s k)=eval s.
Proof. unfold stripped;rewrite crepProps.eval_set_clock,crepProps.eval_set_code;reflexivity. Qed.
Lemma Ylqi g h(s:crepSem.state 64 F)e p q:follows(free_layer g) (grade_layer h)p s ->follows(free_layer g) (grade_layer h)q s ->follows(free_layer g) (grade_layer h) (crepLang.If e p q)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold YlnY.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite Ylqh.
destruct(eval s e)as[[w]|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _).
- destruct(P r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
- destruct(Q r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
Qed.
Lemma Ylqj g h(s:crepSem.state 64 F)v e p:
(forall w,eval s e=Some w ->follows(free_layer g) (grade_layer h)p(set_locals(locals s|+ (v,w))s)) ->follows(free_layer g) (grade_layer h) (crepLang.Dec v e p)s.
Proof.
intros P r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold YakP.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite Ylqh.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrL Qds8 Qds9 QdsC QdsI Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdsJ Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import QdsK.
Section Transport.
Context {F:Type}.
Lemma Ylqk g h(s:crepSem.state 64 F)e p:follows(free_layer g) (grade_layer h)p(dec_clock s) ->
(forall m,clock m<clock s ->follows g h(crepLang.While e p)m) ->follows(free_layer g) (grade_layer h) (crepLang.While e p)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold loop_grade.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite ?crepSem.fcl_evaluate in Run|-*;rewrite Ylqh.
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
destruct a as[[ | | [|i] | [|i] | | | ]|];cbn[YIj]in*;try solve[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:destruct(Q m ltac:(lia)r t j Run Good Nt J)as(l&L&D&E);cbn[erase]in D,E;exists l;split;[exact L|split;[exact D|lia]].
Qed.
End Transport.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrL Qds8 Qds9 QdsC QdsI Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdsJ QdsK QdsL Qa4E Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ylql g h(s:crepSem.state 64 F)kind name es:
(forall p m,clock m<clock s ->follows g h p m) ->follows(free_layer g) (grade_layer h) (crepLang.Call kind name es)s.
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
destruct(IH p x ltac:(lia)a m(k-1)P ltac:(intros ->;injection Run as<- _;contradiction)ltac:(intros ->;injection Run as<- _;contradiction)ltac:(lia))as(j&J&B&C).
pose proof(crepSem.evaluate_clock _ _ _ _ P).
assert(L':FLOOKUP(code(stripped s k))name=Some(ns,erase p)).
{ unfold stripped;cbn[code set_clock set_code];rewrite FLOOKUP_FMAP_MAP2,L;reflexivity. }
destruct kind as[[rts[[tag q]|]]|];cbn[erase grade_layer free_layer]in*;unfold call_parts;rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body]in*;rewrite Ylqh,A;unfold lookup_code;rewrite L',V;cbn beta iota in*;try rewrite K.
all:change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));rewrite crepSem.fcl_evaluate;change(set_locals(FEMPTY|++ZIP(ns,args))(dec_clock(stripped s k)))with(stripped x(k-1));rewrite B.
all:destruct a as[[ | |n|n|vs|eid|f]|];cbn[YAM]in*;try solve[injection Run as<- _;contradiction].
all:try solve[repeat match type of Run with context[if ?b then _ else _]=>destruct b end;injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:change(locals(stripped s k))with(locals s).
all:try solve[destruct(negb(LENGTH vs=? LENGTH rts));[injection Run as<- _;contradiction|];destruct(OPT_MMAP(FLOOKUP(locals s))rts);[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]|injection Run as<- _;contradiction]].
destruct(bool_decide(eid=tag));[|injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
set(z:=set_locals(locals s)m)in*.
destruct(IH q z ltac:(change(clock z)with(clock m);lia)r t j Run Good Nt J)as(l&L0&D&E).
change(set_locals(locals s)(stripped m j))with(stripped z j).
exists l;split;[exact L0|split;[exact D|lia]].
Qed.
End Transport.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrL Qds8 Qds9 QdsC QdsI Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdsJ QdsK QdsL Qa4E Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ylqm g h(s:crepSem.state 64 F)p:atomic p ->follows(free_layer g) (grade_layer h)p s.
Proof.
destruct p;cbn[atomic];intros At r t k E Good Nt Le;try contradiction;cbn[erase grade_layer free_layer];rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;rewrite ?Ylqh;try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;cbn[stripped crepSem.set_clock crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- <-;exists k;split;[exact Le|split;[reflexivity|apply N.le_refl]]];try solve[injection E as<- _;contradiction].
injection E as<- <-. exists(k-1). split;[change(clock(dec_clock s))with(clock s-1);lia|].
match goal with H:(clock s=?0)=false|-_=>apply N.eqb_neq in H end.
rewrite(proj2(N.eqb_neq k 0)ltac:(lia));split;[reflexivity|apply N.le_refl].
Qed.
End Transport.
End QdsN.
Module QdsO.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrL Qds8 Qds9 QdsC QdsI Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdsJ QdsK QdsL Qa4E Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import QdsM QdsN.
Section Transport.
Context {F:Type}.
Lemma Ylqn g h cap:
(forall p(s:crepSem.state 64 F),clock s<cap ->follows g h p s) ->forall p(s:crepSem.state 64 F),clock s<=cap ->follows(free_layer g) (grade_layer h)p s.
Proof.
intros IH p;induction p using crepProps.cprog_nested_ind;intros s Le;try solve[apply Ylqm;exact Logic.I];try solve[apply Ylql;intros;apply IH;lia].
- apply Ylqj;intros;apply IHp;exact Le.
- apply Ylqg;[now apply IHp1|]. intros m E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply Ylqi;[apply IHp1|apply IHp2];assumption.
- apply Ylqk.
+apply IHp;change(clock(dec_clock s))with(clock s-1);lia.
+intros;apply IH;lia.
Qed.
Lemma Ylqo n p(s:crepSem.state 64 F):clock s<=N.of_nat n ->follows(free_grade n) (execution_grade n)p s.
Proof.
revert p s;induction n;intros p s L;cbn[execution_grade free_grade].
- apply(Ylqn _ _ 0);[intros;lia|exact L].
- apply(Ylqn _ _(N.of_nat(Datatypes.S n)));[intros;apply IHn;lia|exact L].
Qed.
Theorem Ylqp p(s:crepSem.state 64 F)r t:crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s(clock s))=(r,stripped t l) /\
crep_steps(erase p) (stripped s(clock s))<=free_steps p s.
Proof.
intros E Good Nt;exact(Ylqo(N.to_nat(clock s))p s ltac:(lia)r t(clock s)E Good Nt(N.le_refl _)).
Qed.
End Transport.
End QdsO.
Module QdsP.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdpn QdrL QdsA QdsB QdsJ QdrO QdsO Qds8 Qds9 QdsI.
Definition Ylqq input mem:=crepSem.set_code(alist_to_fmap QdsA.down)(YDX input mem).
Definition proc64:= (funname*(list N*crepLang.prog 64))%type.
Definition Ylqr(f:crepLang.prog 64->crepLang.prog 64) (l:list proc64):=List.map(fun '(name,(ns,p))=>(name,(ns,f p)))l.
Definition YrY(f:crepLang.prog 64->crepLang.prog 64) (m:fmap funname(list N*crepLang.prog 64)):=FMAP_MAP2(fun '(_,(ns,p))=>(ns,f p))m.
Lemma Ylqs f l:YrY f(alist_to_fmap l)=alist_to_fmap(Ylqr f l).
Proof.
apply fmap_ext;intro name;unfold YrY,Ylqr;rewrite FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map];destruct(decide(g=name));[reflexivity|exact IH].
Qed.
Lemma Ylqt:Ylqr erase(Ylqr crep_arith.simp_prog QdsA.down)=Ylqr crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl(Ylqr crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque QdsA.down FrontendCrep.crep YDX alist_to_fmap FMAP_MAP2.
Lemma Ylqu {F} (s:crepSem.state 64 F)k c:YrY erase(YrY crep_arith.simp_prog c)=YrY crep_arith.simp_prog(crepSem.code s) ->stripped(YIU(crepSem.set_clock k(crepSem.set_code c s)))k=YIU(crepSem.set_clock k s).
Proof.
intros C;exact(f_equal(fun d=>crepSem.set_code d(crepSem.set_clock k s))C).
Qed.
Lemma Ylqv input mem k:stripped(YIU(crepSem.set_clock k(Ylqq input mem)))k=YIU(crepSem.set_clock k(YDX input mem)).
Proof.
assert(C:YrY erase(YrY crep_arith.simp_prog(alist_to_fmap QdsA.down))=YrY crep_arith.simp_prog(crepSem.code(YDX input mem))).
{ rewrite Yakk,!Ylqs,Ylqt;reflexivity. }
unfold Ylqq. apply Ylqu. exact C.
Qed.
Theorem Ylqw input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(Ylqq input mem))=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->guest_entry_grade input mem k<=5*(k-crepSem.clock u).
Proof.
intros E ok Nt. set(s:=crepSem.set_clock k(Ylqq input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YIU s)=(r,YIU u))in run.
pose proof(free_steps_bound fee5 5 _ rate5(crepLang.Call None(strlit "main") []) (YIU s)r(YIU u))as B.
assert(C:crepSem.code(YIU s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap QdsA.down)).
{ reflexivity. }
specialize(B C(N.le_0_l _)run ok Nt).
assert(Z:seg fee5 5(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee5(strlit "main")-5)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 QdsB.checked_table). }
rewrite Z,N.add_0_l in B. destruct(Ylqp _ _ _ _ run ok Nt)as(l&_&_&Bound).
change(crepSem.clock(YIU s))with k in Bound;unfold s in Bound;rewrite Ylqv in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QcIe QcIf Qdq8 Qdq9 QdrI Qdpn QdrL QdrO QdrW QdsP.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import QmX Qa4o QdrH QdrV.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ylqq input Y3o))=(q,v) /\
q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4o QdrH QdrV.
Lemma charged_inputs cap:covered_clock cap ->local_runs cap ->YlnX(6*SUC cap).
Proof.
intros P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ylqw _ _ _ _ _ E O Nt)as grade.
destruct(loop_run_at_clock input Y3o target_mem out events cap base YalX T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import Q0B Qa1v.
Import GasLimit.
Import Submission.
Import QmX.
End QdsQ.
Module QdsR.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Import QPk.
Local Opaque evaluate.
Definition Ylqx(x:varname):exp 64:=Op asm.Add[Var Local x;panLang.Const(n2w 1)].
Definition is_inc(x:varname)(e:exp 64):bool:=match e with|Op asm.Add[Var Local y;panLang.Const k]=>bool_decide(x=y) &&bool_decide(k=n2w 1)
|_=>false end.
Lemma Ylqy x e:is_inc x e=true ->e=Ylqx x.
Proof.
unfold is_inc;destruct e;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite Bool.andb_true_iff;intros[A B];apply bool_decide_spec in A,B;unfold Ylqx;congruence.
Qed.
Fixpoint walk(x:varname)(p:prog 64)(i:bool):option bool:=match p with|Dec y _ _ q=>if bool_decide(x=y)then None else walk x q i|Assign Local y e=>if bool_decide(x=y)then
if i then None else if is_inc x e then Some true else None
else Some i|Seq l r=>match walk x l i with Some h=>walk x r h|None=>None end|_=>None end.
Section Offset.
Variable offset:N.
Hypothesis small:offset=0 \/offset=1 \/offset=2 \/offset=3 \/offset=4.
Definition at_bit {F} x i(st0:state 64 F):=FLOOKUP(locals st0)x=Some(Val(Word(n2w(if i:bool then offset+1 else offset)))).
Lemma advance {F} x p(st0 t:state 64 F)i j:walk x p i=Some j ->at_bit x i st0 ->evaluate(p,st0)=(None,t)->at_bit x j t.
Proof.
revert st0 t i j;induction p;intros st0 t i j W A E;cbn[walk]in W;try discriminate W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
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
destruct(is_inc x e)eqn:L;[apply Ylqy in L;subst e|discriminate W].
injection W as<-. unfold at_bit in A. cbn[Ylqx eval extra.OPT_MMAP]in E;rewrite A in E.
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
End QdsR.
Module QdsS.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import QdsA QcJD.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YI p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24)
|_,_=>false end.
Import QdsR.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in
match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r))
|If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r))
|Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z)
|While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b)
|Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in
match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h))
|Some(_,None)=>(g,d,10000)
|None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z)
|Tick=>(own-b,own-b,10000)
|panLang.Return _=>(own,10000,own)
|panLang.Raise _ _=>(own,10000,10000)
|_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QcJD.guest_allow f,QcJD.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 18.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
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
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End QdsS.
Module QdsT.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with|Seq x y=>front x+N.of_nat(settle x)+front y|If _ x y=>N.max(front x)(front y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with|Tick=>false|Seq x y|If _ x y=>plain x&&plain y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q|While _ q=>plain q&& (front q<=?128)
|_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:lookup_code orig_table name vs=Some(p,(ls,sh)) ->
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
Lemma stamp_decls ds(s t:state 64 F)c:evaluate_decls s ds=Some t ->evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as<-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in*;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c|+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End QdsT.
Module QdsU.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Import QdsT.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\
source_work bare(mark n p)(painted s k)=source_work YI p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YI p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:N.of_nat n<=k ->evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\
source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite Ya7;cbn[work_layer];rewrite T,<-Ya7,B.
change(Yji 0(YoM(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End QdsU.
Module QdsV.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Import QdsT QdsU.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\
source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !Ya7;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !Ya7;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!Ya7,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!Ya7,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\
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
rewrite !Ya7;cbn[work_layer].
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
Lemma many_run n p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\
source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\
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
End QdsV.
Module QdsW.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Import QdsV QdsT QdsU.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F):
(n<=5)%nat ->advances n p(dec_clock s) ->
(forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ya7;cbn[work_layer];unfold Yam;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!Ya7.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[Yk8];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End QdsW.
Module QdsX.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Import QdsT QdsU.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !Ya7;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End QdsX.
Module QdsY.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Import QdsT QdsU.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ya7;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!Ya7,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!Ya7,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ya7;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!Ya7,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!Ya7,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F):
(forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ya7;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!Ya7,W]].
Qed.
End Marked.
End QdsY.
Module QdsZ.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Import QdsT QdsU QdsW.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ya7;cbn[work_layer];unfold YhX;rewrite H,painted_eval.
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
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ya7;cbn[work_layer];unfold YhX;rewrite H,painted_eval.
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
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as<- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as<- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as<- _;contradiction].
all:destruct(andb _ _);[|injection E as<- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in*;destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End QdsZ.
Module Qdsa.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJD.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdsA QdsS QcS.
Local Open Scope fmap_scope.
Import QdsT QdsU QdsW QdsX QdsY QdsZ.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;try solve[apply simple_run;exact Logic.I].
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
End Qdsa.
Module Qdsb.
 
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
Import Qa4G Qa4H QG Qfi Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I QdsA.
Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:evaluate(entry_call,set_clock k s)=(r,t) ->YUr r out ->semantics s(strlit "main") <>Fail.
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
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact Yakd|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qdsb.
Module Qdsc.
 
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
Import Qa4G Qa4H QG Qfi Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I QdsA.
Import panProps.
Import Qdsb.
Theorem early_entry input s0 k r t:evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\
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
Definition shadow_run input out events cap:=exists s0 res t,evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\
evaluate(entry_call,set_clock cap s0)=(res,t) /\ YUr res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->YakU k(sourceInitialState input) (strlit "main")early=YakU(SUC k) (Yakb input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(Yaka k _ _ _ _(bytes_in_word*n2w globalsWords)%w(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists ctx s r t,decs_stcnames[]later=Some ctx/\
evaluate_decls(set_structs ctx(Yakb input mem ls))later=Some s/\
evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YUr r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:YakU cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold YakU;rewrite early_context,D. unfold YakT;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(Yakf _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End Qdsc.
Module Qdsd.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Import QdsR QdsS QPk.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIR _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 9 q else 0
else 0|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with|Seq x _=>bonus x st|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 9 q+second e q st else 0|_=>0 end|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->credit 9 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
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
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->evaluate(p,st)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as<- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as<- _;eapply IHp1|eapply IHp2];eassumption.
Qed.
Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->second e p st<=bonus(While e p)t.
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
End Qdsd.
Module Qdse.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Import QdsS QPk.
Local Opaque evaluate.
Import Qdsd.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st)-bonus p st)%Z in(fst(fst(flows 9 a5 p))<=balance)%Z/\
(fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\
(forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=repeat multimatch goal with H:paid ?p ?s _ _|- _=>match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end;
(split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YD9 q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer charge lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yam in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 9 p=0%Z \/ (r=None/\ (award 9 p<=snd(fst(flows 9 a5 p))-9)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)9);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Yk8]in W;try solve[injection W as<-;assert(award 9 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YhX in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;try solve[injection W as<-;cash].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YhX in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=env defs ->source_work charge p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbM charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qdse.
Module Qdsf.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QdsS QdsA.
Lemma allowance_ok:List.forallb(ok 9 a5)(functions shadow)=true/\ fst(a5(strlit "main"))= (-1)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb(ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdsf.
Module Qdsg.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qa3h Qpn QaE Qat QG Qaj QN Q0B Qa4u QmX.
Open Scope N_scope.
Import ZArith.
Import QcIe QhT Qke QcJC QcJD QcJE.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QcJF QdsA QdsT QdsU Qdsa Qdsc QdsS Qdse Qdsf.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-9)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+15)/9.
Lemma dominates p:bare p<=YI p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:YajG input out budget ->Yhv5 input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaL YI entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qdse.priced_work_clock _ unmarked_ok YI dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold Qdse.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qdsd.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
Theorem Ylqz input out events budget:sourceBehaviour input=Terminate out events ->YajG input out budget ->shadow_run input out events(budget_ticks budget).
Proof.
intros src bounded;destruct(Ya1n _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(YaL YI entry_call(panSem.set_clock k s))as[n W].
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
pose proof(Qdse.priced_work_clock _(proj1 allowance_ok)bare(fun _=>N.le_refl _)entry_call(panSem.set_clock(400*k)u)n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold Qdse.paid in Paid;specialize(Paid ok ltac:(cbn[fst];intros ->;exact O));destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:400*k<=b+l)by(cbn[Qdsd.bonus entry_call snd painted panSem.clock panSem.set_code panSem.set_clock]in P;unfold b,budget_ticks;lia).
set(used:=400*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock(400*k)u)-panSem.clock(painted t l))(panSem.set_clock(400*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _(b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t(b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(stamp_decls _ _ _ FEMPTY D).
Qed.
End Qdsg.
Module Qdsh.
 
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
Import Qa4G Qa4H QG Qfi Qaj.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qa4I Qa4J QcIe.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import QdsA Qdsb Qdsc QdsP.
Lemma Ylr0:QdsA.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl QdsA.down). Qed.
Lemma Ylr1:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque QdsA.down early.
Theorem Ylr2 input mem out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ylqq input mem))=(res,u) /\
Yakh res out/\ events=io_events(crepSem.ffi u).
Proof.
intros M price. destruct(local_globals_run input mem FEMPTY out events cap M price)as(ctx&st&r&final&C&D&E&O&obs).
destruct(Yakj(SUC cap) (Yakb input mem FEMPTY)
(Ylqq input mem)later(strlit "main")ctx st r final out)as(res&u&run&out_ok&clocks&fs).
- unfold state_rel;repeat split;reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,early_names.
- reflexivity.
- unfold Ylqq;cbn[code set_code];rewrite Ylr0;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact Ylr1.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite<-fs].
Qed.
End Qdsh.
Module Qdsi.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->blocks s<=31457280)->Yb2 root start Yiu b ->let g:=fst Yamo in let c:=YI(While g Yiu)in
Yb2 root start(While g Yiu) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yiu(fun st k=>mapped st/\ reached root start(While g Yiu)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yiu(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEu Yiu eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(Ylhx(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma Ylr3 {F}(s:state 64 F):Y8 s ->blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,Ysq;rewrite Ph;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n h)(w2n Yz))High).
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n Yz)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End Qdsi.
Module Qdsj.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QaJC QF1 QEj Qdsi Qdnl Qdnk.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*31457281).
Definition ridge_work(update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y0z update digest)(Yi guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yi;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yji YoM YzA option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;unfold ridge_work;lia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->blocks s<=31457280)->Yb2 root start Yiu b ->reached_loops root start(ridge_extra b)(Yi guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yi;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yiu Y0z ridge_extra Yamr guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->blocks s<=31457280)->Yb2 root start(Yi guestFn_mpt_set)update ->Yb2 root start(Yi guestFn_mpt_root)digest ->Yb2 root start(Yi guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9b _ _ _ _ U R)as Env.
apply(YVu root start(ridge_extra(340+update))(Y0z update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YN6 root start _ _ Env Yiu _(YTu _) (Yc9e update digest))|exact(ridge_reflects update digest)].
Qed.
End Qdsj.
Module Qdsk.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QLj QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Import Qav Qc8 Qch Qe4 Qdnk Qdsi Qdsj Qdnl.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yh(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ) (Yav _ _ sharp_set sharp_root))).
intros input ctxt s0 k((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(Un&P).
intros st At;exact(Ylr3 _(Ylht _ _ 0 M B Un P(N.le_0_l _)At)). Qed.
Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yi guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yh(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yi guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "compute_requests_hash",Qdrt.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match YmC(over header_layers)2(Yi guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:YmC(over header_layers)2(Yi guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yh(strlit "build_mpt_indexed")=Some(trie_params,(Yi guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(YkXt _ _ _ _ payload_checked).
refine(YNC _ _ _ _ _ _ _ QdJ2.requests_decl(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(Qdrt.requests_hash_work _). }
refine(YNC _ _ _ _ _ _ _ requests_known(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(YkXq _ _ _ _(YkXw _)requests_checked). }
refine(YNC _ _ _ _ _ _ _ Ykr8(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(Ykr7 _). }
exact(YNC _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End Qdsk.
Module Qdsl.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaRz QaS6 Qae Qad Qam QaC QaO Qds QaIm QaL Qa0.
Lemma Ylr4 {F}(s t:state 64 F)hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YccV,s)=(None,t) ->exists top,Yo t top/\ w2n hp+64<=w2n top/\ w2n top<=w2n Yz.
Proof.
intros M H Cap E.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yi guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycch en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ya3 _ _ _ _ Body)as(x&A&Rest).
destruct(Ya3 _ _ _ _ Rest)as(y&B' &Adv).
destruct(Ybl _ _ _ _ A)as(_&Gx).
destruct(Ybl _ _ _ _ B')as(_&Gy).
exists(Yab hp(n2w 64));split;[|auto].
assert(Gu:globals u=globals y).
{ rewrite evaluate_eqn in Adv;cbn[evaluate_body]in Adv.
repeat lazymatch type of Adv with context[match ?e with _=>_ end]=>destruct e eqn:?;try discriminate Adv end;injection Adv as<-;reflexivity. }
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64)))).
rewrite Gu,Gy,Gx;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64)))).
rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdsl.
Module Qdsm.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaRz QaS6 Qae Qad Qam QaC QaO Qds QaIm QaL Qa0 Qdsl QaRx QbR QaE Qat QbM QdLb.
Definition wd_env f:=if bool_decide(f=strlit "encode_withdrawal_rlp")then Some QdLb.withdrawal_cost else None.
Definition row_fee:=Eval vm_compute in match YdL wd_env YccV with Some n=>n|None=>0 end.
Lemma Ylr5 F:@Yci F YI YccV row_fee.
Proof.
refine(Ye8 wd_env _ _ _ _).
- intros f args p sh n D;unfold wd_env;destruct(bool_decide _)eqn:B;[|intros Bad;discriminate Bad].
apply bool_decide_spec in B;subst f;intros[= <-];rewrite Ykr8 in D;injection D as _<- _;exact(Ykr7 F).
- vm_compute;reflexivity.
Qed.
Definition wd_extra:=(YI YccR+row_fee)*(1+251658240/64).
Theorem wd_loop_price {F}(s t:state 64 F)hp r k:mapped s ->Yo s hp ->2701131776<=w2n hp ->w2n hp<=2952790016 ->evaluate(YccR,s)=(r,t) ->r<>Some TimeOut ->source_work YI YccR s=Some k ->k<=YI YccR+wd_extra.
Proof.
intros M H Low Cap E Nt W.
set(rank:=fun w:word 64=>1+(2952790016-w2n w)/64).
set(inv:=fun(p:state 64 F)n=>mapped p/\ exists h,Yo p h/\ w2n h<=2952790016/\ n=rank h).
eapply N.le_trans.
- refine(Ynt YI(Yc7m "nwd")YccV inv row_fee _(rank hp)s r t(conj M(ex_intro _ hp(conj H(conj Cap eq_refl))))E Nt k W).
intros p n v out mid(Map&h&Ph&Lim& ->)Guard Nz Cl Body GoodBody;split.
+exact(fun j=>Ylr5 F(dec_clock p)out mid j Map Body GoodBody).
+pose proof(YfT YccV eq_refl _ _ _ Body)as Exit.
destruct out as[o|];[destruct o;try contradiction;unfold rank;lia|].
destruct(Ylr4(dec_clock p)mid h Map Ph Lim Body)as(top&Pt&More&Cap').
exists(rank top);split.
*change(w2n top<=2952790016)in Cap';unfold rank;lia.
*exact(conj(YQ _ _ _ _ Body Map) (ex_intro _ top(conj Pt(conj Cap' eq_refl)))).
- unfold wd_extra;apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Print row_fee.
End Qdsm.
Module Qdsn.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QaRx Qg3.
Definition Ylr6(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "encode_withdrawal_rlp")|_=>false end.
Theorem Ylr7 {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YccR u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkO Ylr6 start u YccR lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdsn.
Module Qdso.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QLj QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Import Qav Qc8 Qch Qe4 Qdnk Qdsi Qdsj Qdnl Qdsk Qdsm Qdsn QaRx.
Definition Ylr8(_:exp 64) (_:prog 64):=Some wd_extra.
Definition payload_price:=Eval vm_compute in match normal_quote_using Ylr8(over header_layers) (Yi guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using Ylr8(over header_layers) (Yi guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_env:Y2Z header_layers.
Proof.
refine(YNC _ _ _ _ _ _ _ QdJ2.requests_decl(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(Qdrt.requests_hash_work _). }
refine(YNC _ _ _ _ _ _ _ requests_known(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(YkXq _ _ _ _(YkXw _)requests_checked). }
refine(YNC _ _ _ _ _ _ _ Ykr8(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(Ykr7 _). }
exact(YNC _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)payload_env)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(Un&P).
refine(YVu _ _ _ _ Env _ _ _ payload_checked).
unfold Yi;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as<-.
intros st r t j At Map E Nt W.
destruct(Ylr7 _ st 0 M B Un P(N.le_0_l _)At)as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.
Print payload_price.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QnX QdJl Qa6h Qa6q QdWW QdTM.
 
Import QdWX QdWo Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z QDi Qdrt QGI QjJ Qlq QdX3.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition five:renv:=[(strlit "n",(0,5))].
Definition req_body:=Yi guestFn_compute_requests_hash.
Definition req_cost:=QdX3.all_price trial_text(request_map,[])100 req_body five.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydt F(YaW request_map).
Proof.
apply YIV;[exact(YkVG F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdrt.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem Ylr9 {F}(s:state 64 F):mapped s ->knows s five ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YI req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _))
(QdX3.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
End Qdsp.
Module Qdsq.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg Qg0 QaSe Qdsp QaSd.
Definition hash_entry(p:prog 64):=match p with|DecCall _ _ f _(DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(k=strlit "cat")
|_=>false end.
Definition outside_hash f:=YccL f&&negb(bool_decide(f=strlit "compute_requests_hash" \/f=strlit "execute_block")).
Definition YlrA(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")
|_=>false end.
Example hash_marked:hash_entry req_body=true.
Proof. reflexivity. Qed.
Lemma no_hash:forallb(YaG hash_entry outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlrB:prog 64:=Eval vm_compute in
match enclosing_on_spine YlrA hash_entry outside_hash(Yi guestFn_payload_header)with|Some q=>q|None=>Skip end.
Lemma YlrC:enclosing_on_spine YlrA hash_entry outside_hash(Yi guestFn_payload_header)=Some YlrB.
Proof. vm_compute;reflexivity. Qed.
Definition req_args:list(exp 64):=match YlrB with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YlrD:YlrB=DecCall(strlit "reqs")(Comb[One;One])(strlit "encode_execution_requests")req_args after_request_encoding.
Proof. reflexivity. Qed.
End Qdsq.
Module Qdsr.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg Qg0 QaSe Qdsp QaSd Qdsq QjJ QaYr.
Definition YlrE:=match req_body with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YlrF {F}(s en:state 64 F):code s=Yh ->reached req_body s req_body en ->s=en.
Proof.
intros C At;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(Yfi _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site hash_entry outside_hash q=true).
{ change(child_run(DecCall(strlit "mark")One(strlit "heap_mark")[]YlrE)s q u)in Edge.
inversion Edge;subst.
- eapply(Yer _ _ no_hash);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaU _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
Definition after_hash:=match after_request_encoding with Seq _ q=>q|_=>Skip end.
Lemma hash_seq:after_request_encoding=Seq(Call(Some(None,None))(strlit "compute_requests_hash")header_request_args)after_hash.
Proof. reflexivity. Qed.
Lemma YlrG {F}(s en:state 64 F):code s=Yh ->reached after_request_encoding s req_body en ->exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt/\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite hash_seq in At.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(Yfi _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Eq&_)|(p&v&Step&Tail)];[discriminate Eq|].
pose proof(Yfi _ _ _ _ Cu Step)as Cv.
inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yh(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YlrF;assumption].
- pose proof(YaU _ _ no_hash after_hash _ _ _ Cu ltac:(vm_compute;reflexivity)Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
End Qdsr.
Module Qdss.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg Qg0 QaSe Qdsp QaSd Qdsq QjJ QaYr.
Lemma YlrH {F}(s:state 64 F)hp n ls rt:code s=Yh ->n<=5 ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord hp;ValWord(n2w n)]) ->QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt ->knows(set_locals ls(dec_clock s))five.
Proof.
intros C Bound Req(vs&Args&Look&_).
change(OPT_MMAP(eval s)[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Req in Args.
destruct(FLOOKUP(locals s)(strlit "rh"))eqn:Rh;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
intros x a u;cbn[five rassoc];destruct(Qgt.Yey x(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord(n2w n):panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n(n2w n:word 64) /\ w2n(n2w n:word 64)<=5);rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
End Qdss.
Module Qdst.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QaRx Qg3 Qdsq.
Theorem YlrI {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YlrB u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkO YlrA start u YlrB lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdst.
Module Qdsu.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg Qg0 QaSe Qdsp QaSd Qdsq QjJ QaYr Qdsr Qdss Qdst Qab.
Lemma YlrJ {F}(s en:state 64 F)hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->reached YlrB s req_body en ->knows en five.
Proof.
intros M H Cap At;pose proof(proj1 M)as C;rewrite YlrD in At.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(Yfi _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- assert(Ex:excludes_site hash_entry outside_hash q=true).
{ eapply(Yer _ _ no_hash);[exact C|eassumption|reflexivity]. }
pose proof(YaU _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yh(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yi guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
match goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?t) |- _=>destruct(YceJ st t hp v M H Cap E)as(n&top&Bound& -> &_)end.
destruct(YlrG _ _ Cu Rest)as(ls' &rt' &Call& ->).
eapply YlrH;[exact Cu|exact Bound| |exact Call].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdsu.
Module Qdsv.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad Qek Qel QHj Qh4 QAF QOf Qagy QafJ QahR QahT.
Theorem live_inputs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall s,reached QG.entry_call start ridge s->YdZv start s).
Proof.
refine(YbT _ _ _(Yav _ _ YgS YkOE)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.
assert(Roots:Yda1 start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0p input ctxt s0 k D Roots Next)as Records.
destruct(Yhtd input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSZ start).
{ apply(YdY9 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
exact(YdZw input ctxt s0 k D(YdZz input ctxt s0 k D Sites Entries)).
Qed.
End Qdsv.
Module Qdsw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaG4 Qa7w Qa7x QG QbR QaQr QaK7 QaK5 QaFr QaK3 QaFt QdJC QdJD QdJE.
Import SourceSemantics.
Import QbJ Qh0 Qg5 QaFq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QdJF.
 
Definition YlrK:N:=31457280.
Definition YlrL(w:word 64):=w2n w<2952790016.
Lemma YlrM(w:word 64)i:w=(n2w 2701131776+n2w i*n2w 8)%w ->i<3888119741 ->YlrL w ->i<YlrK.
Proof.
intros E B. unfold YlrL,YlrK.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change((2701131776+i*8)mod 18446744073709551616<2952790016 ->i<31457280).
rewrite N.mod_small by lia;lia.
Qed.
Global Opaque YlrK.
Definition triple_limit:= (YlrK+6)/3+1.
Definition cells_plus:=List.map YkVT(List.seq 0(N.to_nat(YlrK+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.
Lemma node_triple_listed w:ordinaryDomain w ->YlrL w ->List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlrM w i E B Low)as Hb;clear B Low.
assert(In:forall j,j<YlrK+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold YkVT;rewrite N2Nat.id;reflexivity.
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
Proof. intros H E;destruct(YCp w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (YlrK+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->YlrL w ->forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlrM w i E B Low)as Hb;clear B Low.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold YkVT;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->Ybu4 w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End Qdsw.
Module Qdsx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaG4 Qa7w Qa7x QG QbR QaQr QaK7 QaK5 QaFr QaK3 QaFt QdJC QdJD QdJE.
Import SourceSemantics.
Import QbJ Qh0 Qg5 QaFq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QdJF Qdnb Qdsw Qdnd.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdJF.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlrL(YcCH u "node").
Theorem triple_rounds f m r t:rounds Ye3 Yec walking f m r t ->r<>Some TimeOut ->Yqu(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y4f entry(f i) /\evaluate(Yec,dec_clock(f i))=(None,f(S i)) /\Y4f entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkVc _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yqu(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yqu(f(S i))"level"<Yqu(f i)"level" \/
(Yqu(f(S i))"level"=Yqu(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\
exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybi(strlit "klen")Yec eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(YkVM level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yqu(f(Datatypes.S(b+i)))"level"=Yqu(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCH(f i)"node");set(sl:=fun i=>YcCH(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YJu _ _ _ N);exact D. }
assert(SmallNode:forall i,(i<cells+extra_cells+3)%nat ->YlrL(x(b+i)%nat)).
{ intros i Hi;apply CursorLow;exact(proj1(proj1 Rounds(b+i)%nat ltac:(lia))). }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YJu _ _ _ N),(YJu _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(YbuA(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YJu _ _ _ N),(YJu _ _ _ S);exact(Data c). }
destruct(Ylhg(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybu4 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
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
destruct(Ylhi(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yqu(f(Datatypes.S(b+i)))"level"<Yqu(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YJu _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkVX _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkVX _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkVX _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YJu _ _ _ N')in*;rewrite(YJu _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkVX _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;[apply Dom|apply SmallNode];lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\
Ybuh(f(b+(i+q))%nat)=Ybuh(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YJu _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkVX _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(YkVS Ye3 Yec walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCS entry _ _ R1 R2).
*apply YkVb;intros k K;cbn[YcCQ List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YJu _ _ _ U),(YJu _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YJu _ _ _ U),(YJu _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold YbvC;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End Qdsx.
Module Qdsy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaG4 Qa7w Qa7x QG QbR QaQr QaK7 QaK5 QaFr QaK3 QaFt QdJC QdJD QdJE.
Import SourceSemantics.
Import QbJ Qh0 Qg5 QaFq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Import QdJF QdnS QdnV QdnW Qdsw Qdsx.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Ye3 Yec.
Local Abbreviation walking:=(QdJF.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlrL(YcCH u "node").
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Yec,dec_clock s)=(None,u) ->Y4f entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Yec,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YI Yec(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Yec,dec_clock s)=(None,u) ->walking u ->source_work YI Yec(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yqu s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YlhZ Ye3 Yec walking last 268(fun z=>Yqu z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkVc _ _ _ Run Rep);subst res.
destruct(YkVd entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkVc _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(YlhY(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yqu u "level"<Yqu a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yqu u "level"=Yqu a "level").
{ apply remaining_frame;[exact(Ybi(strlit "klen")Yec eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top CursorLow f m r t Rounds NT Top)as M.
change(YI(While Ye3 Yec))with 4 in Cost;nia.
Qed.
End Count.
End Qdsy.
Module Qdsz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK5 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaK3 QaK7 QaG4 Qa7w Qa7x QG QbR QdJF QdJ9 QdJA QdJ8 QaQs QaK8 Qv8 QDv QhI QbM QbJ QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yec.
 
Import Qdsy Qdsw.
Definition capped_loop:=4+(4+YkUo)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y4f s u ->exists w,eval u Ye3=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Ye3 Yyf eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition YlrN(s:state 64 F) :=exists I:state 64 F ->Prop,I s/\ (forall u,I u ->YlrL(YcCH u "node")) /\
forall u v,I u ->reached root start(While Ye3 Yec)u ->Ya u(strlit "go") (n2w 1) ->0<clock u ->evaluate(Yec,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))
(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:YlrN s ->reached root start(While Ye3 Yec)s ->mapped s ->Y4f s s ->QcT.YbM s(While Ye3 Yec)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While Ye3 Yec)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Yec(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Ye3 Yec u w G Nz ltac:(lia))). }
refine(Qdsy.priced_descent s extra 64 YkUo next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Ye3 Yec a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YQ _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(YkUu start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(YcZp start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkUD start s(proj1 M0)At)as(len&L&Small).
unfold YML at 1 in Rest;unfold YuD in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s ->
(forall v,eval s e=Some v ->reached root start q(set_var key v s) ->QcT.YbM(set_var key v s)q n) ->QcT.YbM s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPc;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Ye3 Yec)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QcT.YbM s(While Ye3 Yec) (8+YkUo).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YI(While Ye3 Yec)+(YI(While Ye3 Yec)+YkUo)*1).
{ eapply(Ynt YI Ye3 Yec(fun st j=>st=s/\j=1)YkUo);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(YkUu start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Ye3 Yec s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvG _ _ Rn)|exact(Bad(YcC6(dec_clock s)u Rn))]. }
change(YI(While Ye3 Yec))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yi guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0))
(Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Ye3 Yec) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:YlrN(init s) ->reached root start(Yi guestFn__mpt_insert_node)s ->mapped s ->QcT.YbM s(Yi guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbGV start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Ye3 Yec)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIW(While Ye3 Yec) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:YbuV YbuU entry).
{ intros key In;cbn[YbuU List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybu9 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End Qdsz.
Module Qdt0.
Import QaO9 QaTh Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLS.
Import QaLY QaQk QaQl QaMP QPG QcE QaQt QaQu Qw0 Q6q Qzl QaQx QaQy QaRn QaUO QaUM QaUN QeV QaTm QaSk QfD QaR9.
Import QaUY Qdsw Qdsz QaK6.
Theorem YlrO(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(Ychi track)start h hdr arr count ->forall s hp live kinds root slot node key len level ptr size,Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->Yd3 s h hp live kinds ->(Ym3 track)s hdr ->Yci0 s live kinds root slot node ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->YmJ s h live kinds ->YtX h ptr size ->Ym1 s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->YlrN start s.
Proof.
intros M B Low Ext initial hp live kinds root0 slot0 node0 key0 len0 level0 ptr0 size0
R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0 Room Hi.
set(Inv:=fun s:state 64 F=>exists root slot node key len level ptr size,Ya s(strlit "result")root/\Ya s(strlit "slot")slot/\Ya s(strlit "node")node/\
Yd3 s h hp live kinds/\Ym3 track s hdr/\
Yci0 s live kinds root slot node/\Ye2 s h hp live kinds key len/\
Ynx s key len level ptr size/\w2n level<=w2n len/\YmJ s h live kinds/\
YtX h ptr size/\Ym1 s arr h count).
exists Inv;split.
{ exists root0,slot0,node0,key0,len0,level0,ptr0,size0.
exact(conj R0(conj S0(conj N0(conj P0(conj T0(conj C0(conj K0(conj A0(conj F0(conj D0(conj V0 Desc0))))))))))). }
clear initial root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0.
split.
{ intros s(root&slot&node&key&len&level&ptr&size&_&_&N&Pool&_&Cursor&_).
rewrite(YJu _ _ _ N). unfold YlrL.
assert(L:node=n2w 0 \/live node)by(destruct Cursor as[(_&L&_)|(_&_&_&Ch)];[right;exact L|exact Ch]).
destruct L as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold Ydr in Size;destruct(kinds node);lia. }
intros s u(root&slot&node&key&len&level&ptr&size&Res&Sl&N&Pool&Table&Cursor&Buf&Keys&Bound&Data&Range&Desc)At Go Pos Row Active.
assert(C:clock s<>0)by lia.
assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Yec(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((Yci1 track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+unfold Ya in Active;rewrite Off in Active;injection Active as Bad;vm_compute in Bad;discriminate.
+assert(Next:reached QG.entry_call start(While Ye3 Yec)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZt start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Yec=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybi name Yec Fr _ _ _ Row I);exact H).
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
End Qdt0.
Module Qdt1.
Import Qab QaO9 QaTh Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLS.
Import QaLY QaQk QaQl QaMP QPG QcE QaQt QaQu Qw0 Q6q Qzl QaQx QaQy QaRn QaUO QaUM QaUN QeV QaTm QaSk QfD QaR9.
Import QaUY Qdsw Qdsz Qdt0 QaK6 QdJF QaUE QaUW.
Theorem YlrP `{pair_check:DescriptorPairCheck} {F}
(start s:state 64 F)h hp live kinds node key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->Ya s(strlit "node")node ->Yd3 s h hp live kinds ->YgI live node ->Ye2 s h hp live kinds key len ->Ynx s key len(n2w 0)ptr size ->YmJ s h live kinds ->YtX h ptr size ->Ym1 s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->YlrN start(Qdsz.init s).
Proof.
intros M B Nd Pool Live Buf Keys Data Range Desc Room Hi.
set(entry:=Qdsz.init s).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Qdsz.init,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Ynx entry key len(n2w 0)ptr size)by(unfold entry,Qdsz.init,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
assert(Small:YlrL node).
{ destruct Live as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold Ydr in Size;unfold YlrL;destruct(kinds node);lia. }
destruct(classical_dec(node=n2w 0 \/kinds node=leaf_block))as[Stop|Continue].
- exists(fun u=>u=entry);split;[reflexivity|split].
+intros u ->;rewrite(YJu _ _ _ N);exact Small.
+intros u v ->At Go Pos Row On.
assert(G:eval entry Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Yec(dec_clock entry))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|lia]]).
assert(Active:~inactive(strlit "go")v).
{ intro Off;unfold inactive,Ya in*;rewrite On in Off;injection Off as Bad;vm_compute in Bad;discriminate. }
assert(Nz:node<>n2w 0)by exact(proj1(YkVX _(YkVa _ _ _(path_mapped _ _ _ _ M Site)N Row Active))).
destruct Stop as[Z|Leaf];[contradiction|]. destruct Live as[Z|In];[contradiction|].
assert(Buf0:Ye2 entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(YchS start(dec_clock entry)v h hp live kinds node key len(n2w 0)ptr size arr count M B Site N eq_refl Pool In Leaf Nz Buf0 Args Data Range Desc Room Row)as(r&_&_&Off).
contradiction.
- destruct Live as[Z|In];[exfalso;apply Continue;left;exact Z|].
assert(Nz:node<>n2w 0)by tauto.
assert(Kind:kinds node=extension_block \/kinds node=branch_block).
{ destruct Data as(_&_&Edges);specialize(Edges node In);destruct(kinds node);tauto. }
exact(YlrO false start h(n2w 0)arr count M B(N.le_0_l _)
(Ychx false start h(n2w 0)arr count M B)entry hp live kinds(n2w 0) (n2w 0)node key len(n2w 0)ptr size
eq_refl eq_refl N Pool I(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Hi).
Qed.
End Qdt1.
Module Qdt2.
Import QaO9 QaTh Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QRR Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QPV Qfv QNp Qqo QaM6 QaMP QaLz QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLS QaMQ QcE Qai QaUX QaUY QaUO QaTm QeV QaSk QfD QaUF QaTV QcS QaKy QaMS QaLv QaLq.
Local Opaque guestAst Yh evaluate.
Import Qab Qdt1 Qdsz Qau QaE Qat.
Theorem YlrQ `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yx4 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXL s h ->memory s h=Word node ->Y8 s ->YFn s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YtX h vp vl ->Ym1 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yx4,s)=(None,t) ->source_work YI Yx4 s=Some k ->k<=YI Yx4+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in Yx4 in change(source_work YI p s=Some k)in W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YET _ _ _ _ _ E)),Run in W.
destruct(YaL YI pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
assert(D:FLOOKUP Yh(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YchV s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ynx entry key len(n2w 0)vp vl)by(unfold entry,Ynx,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(YlrP start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YI Yx4+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YI Yx4+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdt2.
Module Qdt3.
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
Import QN QaB QU QqT QaTh Qan QaKy QaLq Q0C QfD QaTW Qbw QaN QQ QaUb QafL QaTm Qaf QrF QJ QaY QafM Qzl QaTo QaTp QFB QCh QG QaU1 QaTV QaUX QfT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qdt2 Qdsz Qau QcS QaE Qat.
Definition YlrR:=YI YHP+(YI Yx4+capped_insertion).
Theorem YlrS `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YHP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YXL s h ->YFn s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YtX h ptr len ->len<>n2w 0 ->Ym1 s arr h n ->w2n arr+16*n<=w2n h ->Y8 s ->evaluate(YHP,s)=(None,t) ->source_work YI YHP s=Some k ->k<=YlrR.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBy Yx4,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(YnW _ _ _ _ G)in Run.
rewrite Ya7 in W.
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(work_layer YI(source_work YI) (If guard YBy Yx4)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?Ya7 in W.
destruct(YaL YI Yx4 s)as[j J].
pose proof(YlrQ start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(Yji(YI YHP) (source_work YI Yx4 s)=Some k)in W;rewrite J in W;change(Some(YI YHP+j)=Some k)in W.
assert(Eq:YI YHP+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdt3.
Module Qdt4.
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
Import QN QaB QU QqT QaTh Qan QaKy QaLq Q0C QfD QaTW Qbw QaN QQ QaUb QafL QaTm Qaf QrF QJ QaY QafM Qzl QaTo QaTp QFB QCh QG QaU1 QaTV QaUX QfT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qdt2 Qdsz Qau QcS QaE Qat Qdt3.
Definition YlrT `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YFn s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YtX h ptr len/\len<>n2w 0) ->Ym1 s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists en old before,child_run setter_body s Y2n en/\
eval en YcFQ=Some(ValWord old) /\
let row:=set_var(strlit "root")(ValWord old)en in
evaluate(YHP,row)=(None,before) /\
forall j,source_work YI YHP row=Some j ->j<=YlrR.
Theorem YlrU `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YHP st ->Y8 st) ->YlrT start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcHw _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJq start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgR start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Ygy out<=w2n arr)by(unfold Ygy;apply N.max_lub;lia).
destruct(YcgP start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDD _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFR en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaD p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YXL(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(YlrS start row before h arr n old ptr len j M B Site HH RR Cell Data' (Ycfk row h(YcJp row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End Qdt4.
Module Qdt5.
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
Import QN QaB QU QqT QaTh Qan QaKy QaLq Q0C QfD QaTW Qbw QaN QQ QaUb QafL QaTm Qaf QrF QJ QaY QafM Qzl QaTo QaTp QFB QCh QG QaU1 QaTV QaUX QfT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qdt2 Qdsz Qau QcS QaE Qat Qdt3 Qam QcL QT Qdt4 QU1 Qab.
Definition YlrV:=Yi guestFn_mpt_nibble_key.
Definition YlrW(a:N):=YI setter_body+(a+(YI Y2n+(1+(YlrR+32)))).
Lemma YlrX {F}(en before:state 64 F)old k:eval en YcFQ=Some(ValWord old) ->let row:=set_var(strlit "root")(ValWord old)en in
evaluate(YHP,row)=(None,before) ->
(forall j,source_work YI YHP row=Some j ->j<=YlrR) ->source_work YI Y2n en=Some k ->k<=YI Y2n+(1+(YlrR+32)).
Proof.
intros Read row Step Price W.
change(source_work YI(Dec(strlit "root")One YcFQ(Seq YHP YcHs))en=Some k)in W.
rewrite Ya7 in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(Yji(YI Y2n)(work_layer YI(source_work YI)(Seq YHP YcHs)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?Ya7 in W.
destruct(YaL YI YHP row)as[j J].
destruct(YaL YI YcHs before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcHs in change(source_work YI p before=Some b)in B.
rewrite Ya7 in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;cbn[work_layer Yji YoM YzA option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YI Y2n+(1+(j+b)))=Some k)in W.
assert(Eq:YI Y2n+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition YlrY `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YFn s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YtX h ptr len/\len<>n2w 0) ->Ym1 s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->source_work YI setter_body s=Some k ->k<=YlrW a.
Lemma YlrZ `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:mapped start ->YlrT start ->Yb2 QG.entry_call start YlrV a ->YlrY start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YI p s=Some k)in W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(YlrV,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(YaL YI YlrV y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(YaL YI Y2n mid)as[b B].
pose proof(YlrX mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(Yji(YI setter_body)(YoM(Some j)(source_work YI Y2n mid))=Some k)in W.
rewrite B in W;change(Some(YI setter_body+(j+b))=Some k)in W.
assert(Eq:YI setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold YlrW;lia.
- change(Some(YI setter_body+(j+0))=Some k)in W.
assert(Eq:YI setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold YlrW;lia.
Qed.
End Qdt5.
Module Qdt6.
Import QaTh Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaOY Qgs QaOX QcE Qab Qaj QG QaS Qav QGO QaKk.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaOf Qda Qay Qa6R Qam QaOk QaOi QaOW QRR Q6q QaKv Qa0 QbJ.
Local Opaque guestAst Yh evaluate.
Import QaPC QaPB Qai QaOl.
Import QaTg QaTi QaTk QaTW QfD QaTV QeV QaOh QaKp QaTX QaOX Qaf2 QaUb.
Local Opaque guestAst.
Import Qdt5 QcS QaE.
Definition row_tail:=match Yiu with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,reached QG.entry_call start Yiu row ->Ya row(strlit "m")h ->YFn row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoF row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yiu,row)=(None,t) ->exists st done_,child_run Yiu row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\
forall j,source_work YI indexed_set_call st=Some j ->j<=YI indexed_set_call+YlrW a.
Theorem Ylra input ctxt s0 k a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@YlrY YcgC _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHl _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya3 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yiu row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHJ _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVs start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbE _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkH;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgH row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst&Vst&Gl).
destruct(YcW9 start row Yiu M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgF st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVu st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YI p st=Some j)in W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YkH _ _ _ _ Step)),Call in W.
destruct(YaL YI setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(Ycfk st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(Yji(YI indexed_set_call)(YoM(source_work YI setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YI indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YI indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdt6.
Module Qdt7.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad Qg5 QdP Qdf QahR QPG QaTV Qau.
Definition left {F}(s:state 64 F):=Ya0G s(strlit "n")-Ya0G s(strlit "i").
Definition balance {F}(s:state 64 F):=N.min 10485760(N.min(blocks s) (left s)).
Lemma Ylrb {F} (start s u:state 64 F)v:mapped s ->Y8 s ->YdZv start s ->eval s(fst Yamo)=Some(ValWord v)->v<>n2w 0 ->evaluate(Yiu,dec_clock s)=(None,u)->balance u<balance s.
Proof.
intros M A(h&arr&n&H&Tree&Arr&Nn&Small&Space&_)G Nz B.
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yamq(dec_clock s)u M B)as(w&Ad&Inside).
unfold Yamp in Ad;rewrite(YuA(dec_clock s)_ _ _ _ 16 Arr I)in Ad;injection Ad as<-.
destruct A as(hp&fp&sp& (Ph&_) &_&High&_).
destruct Tree as(p&root&live&kinds& (out&dst&sec&Hp&_&_&Room&_) &_).
rewrite Ph in Hp;injection Hp as<-.
change(w2n hp<=2952790016)in High.
assert(Addr:2701131776<=w2n arr+w2n i*16).
{ destruct Inside as(L&_);change(2701131776<=w2n(Ygr arr i 16))in L.
unfold Ygr in L;rewrite<-(n2w_w2n arr),<-(n2w_w2n i),word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia);exact L. }
assert(Width:blocks s=(2952790016-w2n hp+7)/8).
{ unfold blocks,lift,Ysq;rewrite Ph;cbn[ValWord];change(w2n Yz)with 2952790016.
rewrite(proj2(N.leb_le _ _)High);destruct(N.ltb_spec 2952790016(2952790016-w2n hp));[lia|rewrite N.add_0_r;reflexivity]. }
pose proof(YhO(strlit "n")Yiu 0 eq_refl(dec_clock s)_ Nn)as Fixed.
pose proof(YhO(strlit "i")Yiu 1 eq_refl(dec_clock s)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
assert(L:left s=n-w2n i/\ left u=n-(w2n i+1)).
{ unfold left;rewrite(Ya0I _ _ _ Nn),(Ya0I _ _ _ I),(Ya0I _ _ _ Fixed),(Ya0I _ _ _ Step).
replace(i+n2w 1)%w with(n2w(w2n i+1):word 64)by(rewrite<-word_add_n2w,n2w_w2n;reflexivity);repeat rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);split;reflexivity. }
pose proof(Ylhx(dec_clock s)u M B)as Drop;change(blocks u<blocks s)in Drop.
unfold balance;lia.
Qed.
End Qdt7.
Module Qdt8.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE QcS Qa1 Qat.
Open Scope N_scope.
 
Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price last(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
(forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>last end) /\
match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m|_=>0<n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=last+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaL charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);destruct(YaL charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdt8.
Module Qdt9.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad Qdt7 QahR Qau Qdt8.
Definition Ylrc {F} root(start:state 64 F)b:=forall s u v j,reached root start ridge s ->mapped s ->Y8 s ->YdZv start s ->eval s(fst Yamo)=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(Yiu,dec_clock s)=(None,u) ->source_work YI Yiu(dec_clock s)=Some j ->j<=b.
Theorem ridge_return_budget {F} root(start:state 64 F)b last:Ylrc root start b ->(forall s,reached root start ridge s->Y8 s/\YdZv start s)->Yb2 root start Yiu last ->let g:=fst Yamo in let c:=YI(While g Yiu)in
Yb2 root start(While g Yiu) (last+c+(c+b)*(1+10485760)).
Proof.
intros Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YI g Yiu(fun st k=>mapped st/\ reached root start(While g Yiu)st/\ k=rank st)b last);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yiu(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YEu Yiu eq_refl _ _ B).
- destruct(Limit st At)as[Arena Live];split;[intros j;exact(Cheap st u v j At Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(Ylrb start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End Qdt9.
Module QdtA.
Import QaTh Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaOY Qgs QaOX QcE Qab Qaj QG QaS Qav QGO QaKk.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaOf Qda Qay Qa6R Qam QaOk QaOi QaOW QRR Q6q QaKv Qa0 QbJ.
Local Opaque guestAst Yh evaluate.
Import QaPC QaPB Qai QaOl.
Import QaTg QaTi QaTk QaTW QfD QaTV QeV QaOh QaKp QaTX QaOX Qaf2 QaUb.
Local Opaque guestAst.
Import Qdt5 QcS QaE Qdt6 Qdt9 QaJC QF1 Qdnl QahR Qdt7 Qab Qdf.
Definition row_fee a:=YI Yiu+(Yc9Z+(1+((YI indexed_set_call+YlrW a)+10))).
Lemma Ylrd {F} (start:state 64 F)a:mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->Ylrc QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start Yiu(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcHX start(dec_clock s)Yiu M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in Yiu in change(source_work YI p(dec_clock s)=Some j)in W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(YaL YI Y2C y)as[x X];pose proof(Yc9a y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(YaL YI indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(Yji(YI Yiu)(YoM(Some x)(source_work YI row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(Yji(YI Yiu)(YoM(Some x)(source_work YI p mid))=Some j)in W.
rewrite Ya7 in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YI p mid=Some b)in P.
rewrite Step in W;rewrite Ya7 in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YI Yiu+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YI Yiu+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YI Yiu+(x+0))=Some j)in W.
assert(Eq:YI Yiu+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End QdtA.
Module QdtB.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad Qdt7 QahR Qau.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->Y8 s/\YdZv start s)->Yb2 root start Yiu b ->let g:=fst Yamo in let c:=YI(While g Yiu)in
Yb2 root start(While g Yiu) (c+(c+b)*(1+10485760)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yiu(fun st k=>mapped st/\ reached root start(While g Yiu)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yiu(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEu Yiu eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;destruct(Limit st At)as[Arena Live];exact(Ylrb start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End QdtB.
Module QdtC.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QaJC QF1 QEj QdtB QahR Qau Qdnl Qdnk Qdt9.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y0z update digest)(Yi guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yi;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yji YoM YzA option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:Ylrc root start b ->
(forall s,reached root start ridge s->Y8 s/\YdZv start s)->Yb2 root start Yiu last ->reached_loops root start(ridge_extra b last)(Yi guestFn_build_mpt_indexed).
Proof.
intros Cheap Lim Row;unfold Yi;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last Cheap Lim Row).
Qed.
Local Opaque Yiu Y0z ridge_extra Yamr guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:Ylrc root start cheap ->
(forall s,reached root start ridge s->Y8 s/\YdZv start s)->Yb2 root start(Yi guestFn_mpt_set)update ->Yb2 root start(Yi guestFn_mpt_root)digest ->Yb2 root start(Yi guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros Cheap Lim U R;pose proof(Yc9b _ _ _ _ U R)as Env.
apply(YVu root start(ridge_extra cheap(340+update))(Y0z update digest)Env);
[apply ridge_loop;[exact Cheap|exact Lim|];exact(YN6 root start _ _ Env Yiu _(YTu _) (Yc9e update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End QdtC.
Module QdtD.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QaJC QF1 QEj QdtB QahR Qau Qdnl Qdnk.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y0z update digest)(Yi guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yi;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yji YoM YzA option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->Y8 s/\YdZv start s)->Yb2 root start Yiu b ->reached_loops root start(ridge_extra b)(Yi guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yi;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yiu Y0z ridge_extra Yamr guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->Y8 s/\YdZv start s)->Yb2 root start(Yi guestFn_mpt_set)update ->Yb2 root start(Yi guestFn_mpt_root)digest ->Yb2 root start(Yi guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9b _ _ _ _ U R)as Env.
apply(YVu root start(ridge_extra(340+update))(Y0z update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YN6 root start _ _ Env Yiu _(YTu _) (Yc9e update digest))|exact(ridge_reflects update digest)].
Qed.
End VariableRoom.
End QdtD.
Module QdtE.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab QaK2 QaK8 Qek Qel Qni Qke QdJI QdJG QdJK QDi QdJP QdJQ Qmx Qaea QCt QjJ Qqd Qav Qaj Qe4.
Open Scope N_scope.
Import QEl QdRN.
Definition nibble_price:N:=Eval vm_compute in match YmC(over[])2(Yi guestFn_mpt_nibble_key)with Some k=>k|None=>0 end.
Print nibble_price.
Theorem nibble_budget:Yjx(Yi guestFn_mpt_nibble_key)nibble_price.
Proof. refine(YkXt _ _ _ YkXs _);vm_compute;reflexivity. Qed.
End QdtE.
Module QdtF.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Q0C.
Definition insert_mark(p:prog 64):=match p with If _ _(panLang.Call _ f _)=>bool_decide(f=strlit "_mpt_insert_node")|_=>false end.
Theorem Ylre {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YHP u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkO insert_mark start u YHP lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdtF.
Module QdtG.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import QdYN QzD Qdo3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Section KeyPrice.
Context(F:Type).
Definition short_hash:N:=Eval vm_compute in sharp_steps 32.
Definition Ylrf:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32/\(forall k,k<=short_hash ->kx k) /\forall v w' k,k<=short_hash ->kr v w' k|_=>False end.
Lemma Ylrg:@spec_ok F(strlit "keccak256")Ylrf.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try contradiction;destruct H as(Le&Hx&Hr).
assert(B:sharp_price[a;panSem.Val(Word n);c]<=short_hash).
{ change short_hash with(sharp_steps 32);unfold sharp_price,sharp_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.Div0.div_le_mono,Le. }
refine(keccak_spec F ps body sh D s w _ kx kr M W L Sh(conj _ _)).
- intros k K;apply Hx;exact(N.le_trans _ _ _ K B).
- intros v w' k K _;apply Hr;exact(N.le_trans _ _ _ K B).
Qed.
Definition Ylrh:specs:=[(strlit "keccak256",Ylrf);(strlit "key_to_nibbles",YlG3);(strlit "alloc",Ygf 100)].
Definition key_fee:N:=Eval vm_compute in short_hash+YlG2+300.
Definition Ylri:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>w2n n<=32/\(forall k,k<=key_fee ->kx k) /\forall v w' k,k<=key_fee ->kr v w' k|_=>False end.
Lemma Ylrj:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma key_ok:@spec_ok F(strlit "mpt_nibble_key")Ylri.
Proof.
refine(body_ok F Ylrh 40 _ _ _ _ _ _ Ylrj eq_refl _).
{ apply specs_cons;[exact Ylrg|apply specs_cons;[exact(nib_ok F)|apply specs_cons;[exact(QwV.YY3 F)|apply specs_nil]]]. }
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_mpt_nibble_key,Ylrh,Ylrf,YlG3,Ygf;open_step;walk.
all:unfold after in*;try(split;[first[exact Le|vm_compute;discriminate]|]).
all:try solve[first[apply Hx|apply Hr];unfold key_fee,short_hash,YlG2 in*;lia].
all:first[exact Le|vm_compute;discriminate].
Qed.
Theorem Ylrk(s t:state 64 F)r k a b n:mapped s ->locals s=FEMPTY|++list.ZIP(List.map fst[(strlit "m",One);(strlit "key",One);(strlit "klen",One)],[ValWord a;ValWord b;ValWord n]) ->w2n n<=32 ->evaluate(Yi guestFn_mpt_nibble_key,s)=(r,t) ->r<>Some TimeOut ->source_work YI(Yi guestFn_mpt_nibble_key)s=Some k ->k<=key_fee.
Proof.
intros M L Le E Nt W.
pose proof(key_ok _ _ _ Ylrj s _[ValWord a;ValWord b;ValWord n](fun k=>k<=key_fee)(fun _ _ k=>k<=key_fee)M(YJf _ s)L eq_refl(conj Le(conj(fun k K=>K)(fun _ _ k K=>K)))r t k E Nt W)as R.
destruct r as[[]|];try exact R;destruct R as(? &_&R);exact R.
Qed.
End KeyPrice.
End QdtG.
Module QdtH.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Import Qa0a QwB QaWI QbIg Qau QcFF QcFH Qat QaE QcS QcT Qgu Qa1 QbR Qgt QlK QdYP QdYS QdYU Qdph Qdpi Qdo3.
Import FrameIterationWork(YSx).
Import MappedSelectedCopy(normal_bind_grades).
Import Qa7e Qhi Qad QbH QeM QdPz Qdmh Qdpj QcFG Qa7j QqL QcFK Qb3D QfW QaFJ Q26 Qhv QdLI QdQ0 Qfg QeO QdYN Qb1T Q7Z QHP Qao QJ Qke Qel Qe4.
Import QdRf Qc8 Qav Qel Qch Qai Qfg QeO QBz QaKt QaX Qa6R Qzi Qgt QlK Qdo3 QaT Qcl QcP Qdt5 QdtG QF8 Qbw QqT Qax QHP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Local Abbreviation root:=QG.entry_call.
Definition callers(marker:prog 64 ->bool)f sites:=YzL marker YlH(fun n=>bool_decide(n=f)) /\
excludes_site(YhY marker YlH)(fun _=>true)root=true/\
marker root=false/\YeY(invokes_name f)root=sites.
Lemma guest_callers {F} marker f sites body(start en:state 64 F):callers marker f sites ->marker body=true ->code start=Yh ->reached root start body en ->exists site caller args ls rt,List.In site sites/\reached root start site caller/\YN site f args/\QJ.entry_call caller f args body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros((D&Parents) &Allowed&Off&Sites)Mark C At.
destruct(Yf2 _ _ _ D Parents root start en body C Allowed Off At Mark)as(p&s&Seen&_& [Bad|(n&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc4 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;eauto 12.
Qed.
Definition Ylrl(p:prog 64):=match p with Seq(If _(Seq(panLang.Call _ f _)_)_)(DecCall k _ g _ _)=>bool_decide(f=strlit "keccak256")&&bool_decide(k=strlit "nb2")&&bool_decide(g=strlit "alloc")|_=>false end.
Definition get_mark(p:prog 64):=match p with DecCall k _ f _(DecCall m _ g _ _)=>bool_decide(k=strlit "mark")&&bool_decide(f=strlit "heap_mark")&&bool_decide(m=strlit "nk")&&bool_decide(g=strlit "mpt_nibble_key")|_=>false end.
Definition set_mark(p:prog 64):=match p with DecCall k _ f _(Dec r _ _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(r=strlit "root")|_=>false end.
Definition Yqr:=Yi guestFn_mpt_get.
Definition Ylrm(p:prog 64):=match p with DecCall k _ f _(DecCall _ _ g _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(g=strlit "trie_walk")|_=>false end.
Definition get_site:=match Yqr with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition set_sites:=Eval vm_compute in YeY(invokes_name(strlit "mpt_set"))root.
Definition Ylrn(p:prog 64):Prop:=match p with panLang.Call _ _(_::_::Const c::_)=>w2n c<=32|_=>p=indexed_set_call end.
Example nibble_callers:callers Ylrl(strlit "mpt_nibble_key")[get_site;setter_body] /\Ylrl YlrV=true.
Proof. Local Transparent Yh guestAst. vm_compute;repeat split;reflexivity. Qed.
Example get_callers:callers get_mark(strlit "mpt_get")[] /\get_mark Yqr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example set_callers:callers set_mark(strlit "mpt_set")set_sites/\set_mark setter_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sites_short:List.Forall Ylrn set_sites.
Proof. unfold set_sites;repeat constructor;try(vm_compute;discriminate);vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Example get_route:unique_route[binding_tail]Ylrm Yqr get_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylro {F}(start s:state 64 F):code start=Yh ->~reached root start get_site s.
Proof.
intros C At;destruct(YeG _ _ _ _ _ _ get_route C At)as(en&R&_).
destruct(guest_callers _ _ _ _ _ _(proj1 get_callers)(proj2 get_callers)C R)as(? & ? & ? & ? & ? & [] &_).
Qed.
Lemma entry_facts f ps body sh vs b ls rt:FLOOKUP Yh f=Some(ps,(body,sh)) ->lookup_code Yh f vs=Some(b,(ls,rt)) ->b=body/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\List.map snd ps=List.map(shape_of(a:=64))vs.
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B;split;[reflexivity|split;[reflexivity|]].
clear -B;induction B as[|x y l m H _ IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]].
Qed.
Lemma Ylrp:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yi guestFn_rlp_encode_word,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylrq:exists ps rt,FLOOKUP Yh(strlit "mpt_set")=Some(ps,(setter_body,rt)) /\List.map fst ps=List.map strlit["m";"key";"klen";"vptr";"vlen"].
Proof. do 2 eexists;split;vm_compute;reflexivity. Qed.
Lemma Ylrr {F}(start s:state 64 F):mapped start ->reached root start indexed_set_call s ->exists n,Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(YeG _ _ _ _ _ _ index_encoder_path(proj1 M)At)as(row&Seen&Path).
destruct Path as(b&en& [= <-] &Bind&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
pose proof(path_mapped _ _ _ _ M Seen)as Mr.
destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path(proj1 Mr)Bind)as(body&ls&rt&val&z& (vs&Args&Look&Tick) &Run& ->).
rewrite(proj1 Mr)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ Ylrp Look)as(-> &Els&Sh).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YaL YI(Yi guestFn_rlp_encode_word)en)as[k W]end.
assert(Ret:YF0 1 9 val).
{ refine(run_paid F _ _ _ _ _ _ z vs val k(fun v _=>YF0 1 9 v)(YkRu F)Ylrp _ _ _ _ Run W);[exact Mr|exact Els|exact Sh|].
intros w;split;[intros;exact Logic.I|intros v w' j _ P;exact(proj2 P)]. }
destruct val as[[c]|?|? ?];try contradiction;exists c;split;[|destruct Ret;lia].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ylrs {F}(start s:state 64 F):mapped start ->reached root start setter_body s ->exists a b n,Ya s(strlit "m")a/\Ya s(strlit "key")b/\Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(guest_callers _ _ _ _ _ _(proj1 set_callers)(proj2 set_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
pose proof(path_mapped _ _ _ _ M Rc)as Mc;pose proof(proj1(List.Forall_forall _ _)sites_short _ In)as Short.
assert(Val:exists n,List.nth_error vs 2=Some(ValWord n) /\w2n n<=32).
{ unfold Ylrn in Short.
assert(Fix:(exists x y e l,args=x::y::Const e::l/\w2n e<=32) \/(site=indexed_set_call/\args=YcHf)).
{ clear Short;unfold set_sites in In;cbn[List.In]in In.
repeat match type of In with _ \/_=>destruct In as[In|In]end;try contradiction;subst site;cbn[YN]in Call;destruct Call as[_<-];first[left;do 4 eexists;split;[reflexivity|vm_compute;discriminate]|right;split;vm_compute;reflexivity]. }
destruct Fix as[(x&y&e&l& -> &Le)|(-> & ->)].
- cbn[extra.OPT_MMAP]in Args;destruct(eval c x);[|discriminate Args];destruct(eval c y);[|discriminate Args];cbn[eval]in Args;destruct(extra.OPT_MMAP(eval c)l);[|discriminate Args].
injection Args as<-;exists e;split;[reflexivity|exact Le].
- destruct(Ylrr start c M Rc)as(n&Kn&Le);exists n;split;[|exact Le].
let a:=eval hnf in YcHf in change(extra.OPT_MMAP(eval c)a=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;repeat(match type of Args with context[eval c ?e]=>lazymatch e with Var Local _=>idtac|Var Global _=>idtac|_=>idtac end;destruct(eval c e)eqn:?;[|discriminate Args]end).
injection Args as<-;cbn[List.nth_error];match goal with H:eval c(Var Local(strlit "klen"))=_|-_=>cbn[eval]in H;unfold Ya in Kn;rewrite Kn in H;symmetry;exact H end. }
destruct Ylrq as(ps&r0&D&Names).
rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ D Look)as(_&Els&Sh).
rewrite Names in Els;destruct Val as(n&Vn&Le).
assert(Ps:List.map snd ps=[One;One;One;One;One]).
{ clear -D;assert(E:FLOOKUP Yh(strlit "mpt_set")=Some(List.map(fun k=>(strlit k,One))["m";"key";"klen";"vptr";"vlen"],(setter_body,One)))by(vm_compute;reflexivity).
rewrite E in D;injection D as<- _;reflexivity. }
rewrite Ps in Sh;destruct vs as[|v1[|v2[|v3[|v4[|v5[|? ?]]]]]];try discriminate Sh.
cbn[List.nth_error]in Vn;injection Vn as ->;cbn[List.map]in Sh;injection Sh as S1 S2 _ _.
destruct v1 as[[a]|?|? ?];try discriminate S1;destruct v2 as[[b]|?|? ?];try discriminate S2.
exists a,b,n;unfold Ya;cbn[set_locals locals];rewrite Els;split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Le]]].
Qed.
Theorem Ylrt {F}(start:state 64 F):mapped start ->Yb2 root start YlrV key_fee.
Proof.
intros M en r t k At Me E Nt W.
destruct(guest_callers _ _ _ _ _ _(proj1 nibble_callers)(proj2 nibble_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
destruct In as[<-|[<-|[]]];[exfalso;exact(Ylro start c(proj1 M)Rc)|].
destruct(Ylrs start c M Rc)as(a&b&n&A1&A2&A3&Le).
let p:=eval hnf in setter_body in change(YN p(strlit "mpt_nibble_key")args)in Call.
destruct Call as[_<-];unfold Ya in*;cbn[extra.OPT_MMAP eval]in Args;rewrite A1,A2,A3 in Args;injection Args as<-.
pose proof(path_mapped _ _ _ _ M Rc)as Mc;rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _(Ylrj)Look)as(_&Els&_).
exact(Ylrk F _ t r k a b n Me Els Le E Nt W).
Qed.
End QdtH.
Module QdtI.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl Qdnh QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Import Qav Qc8 Qch Qe4 Qdnk Qdsi Qdsj Qdnl Qdsk Qdsm Qdsn QaRx Qdso Qdsp Qdsq Qdsu Qdst Qab QWk Qkg Qaa Qdsv QdtD QdtE Qdt4 QdtF Qdt5 QaTh.
 
Definition nibble_price:N:=Eval vm_compute in QdtG.key_fee.
Theorem nibble_budget:Yjx(Yi guestFn_mpt_nibble_key)nibble_price.
Proof.
refine(YbT _ _ _ YcZ).
intros input ctxt s0 k Facts;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_&_).
exact(QdtH.Ylrt _ M).
Qed.
Definition indexed_fee:=Eval vm_compute in YlrW nibble_price.
Print indexed_fee.
Theorem Ylru:covered_starts(fun _ _ s0 k=>
@YlrY YcgC _(set_clock k s0)nibble_price).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)nibble_budget)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(Un&P).
refine(YlrZ _ _ M(YlrU _ M B _)Nib).
intros st At;exact(Ylre _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End QdtI.
Module QdtJ.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ.
Definition row_loop:=While(fst YGb)(snd YGb).
Definition counted_database_work n:=YI row_loop+(YI row_loop+QdrZ.row_price)*N.min n(Yjt 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->source_work YI row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-YuD w2n st(strlit "i")).
assert(P:k<=YI row_loop+(YI row_loop+QdrZ.row_price)*rank s).
{ refine(Ynt YI _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)QdrZ.row_price
_ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(QdrZ.row_work F(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(YhO(strlit "n")(snd YGb)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhO(strlit "i")(snd YGb)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(Ywj _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yq by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YQ _ _ _ _ Run Map)|];split;[exact Same|rewrite(Ywj _ _ _ _ Step);reflexivity]. }
pose proof(QdrZ.rows_work F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yjt 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QdtJ.
Module QdtK.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QdtJ QaHX QaHY QoP QJl QcT QDv.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Yc2a+(YI Ya6B+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->YbM s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(Yq4(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(Yzq row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yat;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@Ye8 F Yc2d Yc2g db_result 2 eq_refl u o t0 h(YQ _ en _ _ Pass M)).
Qed.
Definition returning_price:=Eval vm_compute in db_count_price 1048575.
Print returning_price.
End QdtK.
Module QdtL.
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
Import Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QPJ QdIq Qa1W QdJ2 Qa1R QdJ3 QdIv QcB QjZ Qa4y QqL QFh QaHY Qa0B QLx QxI QJ QlY QdJ4 QzD Qv8 QaHT QaHS QbJ Qbc QaHP QaO Qbe QaHV QaHU QaHW QaHQ QDv QoP QaHI QaHH Qaw QeY QcT QaEi QaEj QaHX QbM Qqd QdIr QdJ5 QdJ1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdKI QhT Qek Qel Qke Qoa Qni QdMt QdMu.
Import QdtK.
Definition Ylrv:=QDi.sharp_table|+ (strlit "rlp_put_u256",QdJ0.YkSY)
|+ (strlit "calculate_blob_gas_price",QdMu.blob_price).
Definition recalc:=List.map strlit["encode_header";"header_hash";"calculate_excess_blob_gas";"validate_header"].
Definition enc_table:=List.fold_left YkRc recalc Ylrv.
Eval vm_compute in List.map(YaW enc_table)recalc.
Lemma Ylrw F:@Ydt F(YaW enc_table).
Proof.
unfold enc_table;apply YkRg;unfold Ylrv.
eapply Ymx;[|exact QdMu.YkvY|exact(QdMt.sharp_blob_price F)].
refine(Ymx _ _ _ _ _ _(QDi.YkVG F)_(QdJ0.YkSe F)).
unfold YlN;vm_compute;reflexivity.
Qed.
End QdtL.
Module QdtM.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv.
Definition Ylrx:exp 64:=Op Add[Var Local(strlit "txs");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma Ylry {F}(s t:state 64 F)r:mapped s->evaluate(tx_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylq4 t Ylrx<Ylq4 s Ylrx.
Proof.
intros M E Active.
destruct(Ya9f tx_row Ylrx false s t r eq_refl E Active)as(v&V).
destruct(Y7U _ _ s _(proj2 M)V)as(w&A&_&H).
refine(Ylq5 s t Ylrx w 16 A _ H ltac:(lia)).
unfold Ylrx in*;cbn[eval extra.OPT_MMAP]in A|-*.
destruct(FLOOKUP(locals s)(strlit "txs"))as[[[p]|fs|nm fs]|]eqn:P;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhO(strlit "txs")tx_row 0 eq_refl s p P)as P'.
pose proof(YhO(strlit "i")tx_row 1 eq_refl s i I)as I'.
rewrite E in P',I';destruct Active as[->| ->];[|contradiction].
unfold Ya in P',I';rewrite P',I'.
injection A as<-.
change(Some(ValWord((p+n2w 0)+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
all:try discriminate A. Show. Qed.
End QdtM.
Module QdtN.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv.
Lemma YkbG {F} name sh f op es tail(s t:state 64 F)ret w:memaddrs s=ordinaryDomain->Ya s(strlit "wd")w->evaluate(DecCall name sh f[Op op(LoadByte(Var Local(strlit "wd"))::es)]tail,s)=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros M H;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(eval s(Op _ _))as[v|]eqn:V;[|discriminate].
intro E;cbn[eval extra.OPT_MMAP]in V.
destruct(eval s(LoadByte(Var Local(strlit "wd"))))as[x|]eqn:X.
- destruct(Y7U true(Var Local(strlit "wd"))s x M X)as(y&A&_&Y).
change(FLOOKUP(locals s)(strlit "wd")=Some(ValWord y))in A;unfold Ya in H;rewrite H in A;injection A as ->;exact Y.
- cbn[eval]in X;rewrite X in V;discriminate.
Qed.
Lemma Ylrz:FLOOKUP Yh(strlit "withdrawal_rlp_len")=Some([(strlit "wd",One)],(Yi guestFn_withdrawal_rlp_len,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkwM {F}(s t:state 64 F)pc ls rt w ret:mapped s->lookup_code(code s)(strlit "withdrawal_rlp_len")[ValWord w]=Some(pc,(ls,rt))->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros(C&M)L E;unfold lookup_code in L;rewrite C,Ylrz in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
unfold Yi in E;cbn[guestFn_withdrawal_rlp_len body]in E.
eapply YkbG;[ | |exact E].
- exact M.
-
reflexivity.
Qed.
End QdtN.
Module QdtO.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv.
Import QdtN QaC Qbe QfI Qah.
Definition fld:=panLang.Load One(Op Add[Var Local(strlit "pl");Const(n2w 48)]) :exp 64.
Definition Yls0:=Op Add[fld;Panop Mul[Var Local(strlit "i");Const(n2w 44)]].
Lemma Yls1 {F}(s t:state 64 F)r p:Ya s(strlit "pl")p->mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->eval t fld=eval s fld.
Proof.
intros P M E Active.
pose proof(Ydq _(YbV 8)wd_row ltac:(vm_compute;reflexivity)s t _(proj1 M)E)as Data.
pose proof(f_equal fst Data)as Mem;change(memory t=memory s)in Mem.
pose proof(YQ _ _ _ _ E M)as Mt.
unfold fld;cbn[eval extra.OPT_MMAP];unfold mem_load;cbn[mem_load_f];rewrite Mem,(proj2 Mt),(proj2 M).
unfold Ya in P;rewrite P.
pose proof(YhO(strlit "pl")wd_row 0 eq_refl s p P)as P'.
rewrite E in P';destruct Active as[->| ->];[|contradiction].
unfold Ya in P';rewrite P',(proj1 WORD_ADD_0);reflexivity.
Qed.
End QdtO.
Module QdtP.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv.
Import QdtN QdtO QaC Qds.
Lemma Yls2 {F}(s:state 64 F)e v:eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some v ->exists p i,eval s e=Some(ValWord p) /\ Ya s(strlit "i")i/\ v=ValWord(Ygr p i 44).
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e)as[[[p]|fs|nm fs]|];destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some v)in H;injection H as<-.
exists p,i;split;[reflexivity|split;[exact I|unfold Ygr;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma Yls3 {F}(s:state 64 F)e p i:eval s e=Some(ValWord p)->Ya s(strlit "i")i->eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some(ValWord(Ygr p i 44)).
Proof.
intros P I;unfold Ya in I;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some(ValWord(Ygr p i 44))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yls4 {F}(s t:state 64 F)r:mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylq4 t Yls0<Ylq4 s Yls0.
Proof.
intros M E Active;pose proof(YfT wd_row eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
destruct(Yhf _ _ _ _ _ s t E)as(vs&b&ls&rt&val&z&u&Args&L&Run&_).
change(extra.OPT_MMAP(eval s)[Yls0]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yls0)as[v|]eqn:A;[injection Args as<-|discriminate].
destruct(Yls2 s fld v A)as(p&i&P&I&->).
pose proof(YkwM s z _ _ _ _ _ M L Run)as H.
refine(Ylq5 s t _ _ 44 A _ H ltac:(lia)).
pose proof(YhO(strlit "i")wd_row 1 eq_refl s i I)as I';rewrite E in I'.
assert(Pt:eval t fld=Some(ValWord p)).
{ assert(Pl:exists a,Ya s(strlit "pl")a).
{ unfold fld in P;cbn[eval extra.OPT_MMAP]in P;destruct(FLOOKUP(locals s)(strlit "pl"))as[[[a]|fs|nm fs]|]eqn:X;try discriminate;exists a;exact X. }
destruct Pl as(a&Pa);rewrite(Yls1 s t _ a Pa M E(or_introl eq_refl));exact P. }
pose proof(Yls3 t fld _ _ Pt I')as X;rewrite Ya9g in X;exact X.
Qed.
End QdtP.
Module QdtQ.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR.
Import Parameters.
Import Qg5 QRN QdP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import ListNotations.
Import Qdrv.
Import QdtM QdtP QcB QbM.
Definition prices:=YaW QdtL.enc_table.
Definition Yls5(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition length_price:=Eval vm_compute in match normal_quote_using Yls5 prices(Yi guestFn_block_rlp_length)with Some k=>k|None=>0 end.
Print length_price.
Definition Yls6:=Eval vm_compute in match YdL prices tx_row with Some k=>k|None=>0 end.
Definition Yls7:=Eval vm_compute in match YdL prices wd_row with Some k=>k|None=>0 end.
Print Yls6. Print Yls7.
Lemma Yls8 F:@Yci F YI(Yi guestFn_block_rlp_length)length_price.
Proof.
refine(YBq Yls5 prices(QdtL.Ylrw F)_ _ _ _).
- unfold Yi;cbn[guestFn_block_rlp_length body loop_obligations].
repeat split;intros extra Q;injection Q as<-;intros s r t k M E Nt W.
+eapply N.le_trans.
*refine(Ylq6 _ tx_row _ Yls6 _ Ylry s r t k M E Nt W).
refine(Ye8 prices(QdtL.Ylrw F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+eapply N.le_trans.
*refine(Ylq6 _ wd_row _ Yls7 _ Yls4 s r t k M E Nt W).
refine(Ye8 prices(QdtL.Ylrw F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
- vm_compute;reflexivity.
Qed.
End QdtQ.
Module QdtR.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl Qdnh QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Import Qav Qc8 Qch Qe4 Qdnk Qdsi Qdsj Qdnl Qdsk Qdsm Qdsn QaRx Qdso Qdsp Qdsq Qdsu Qdst Qab QWk Qkg Qaa Qdsv Qdt6 QdtA QdtC QdtI.
 
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price(row_fee nibble_price).
Lemma trie_price_checked:ridge_work set_price root_price(row_fee nibble_price)=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yh(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(YbT _ _ _(Yav _ _(Yav _ _ YgS(Yav _ _ YcZ live_inputs)) (Yav _ _ Ylru(Yav _ _ sharp_set sharp_root)))).
intros input ctxt s0 k((D&Facts&Live)&Setter&U&R).
refine(ridge_trie_budget _ _ _ _ _ _ _ U R). all:unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
all:pose proof(Yae _ _ _ D)as B.
- exact(Ylrd _ _ M B(Ylra _ _ _ _ _ D Setter)).
-
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(Un&P).
intros st At;split;[exact(Ylht _ _ 0 M B Un P(N.le_0_l _)At)|exact(Live st At)]. Qed.
Definition header_layers:=(strlit "compute_requests_hash",Qdrt.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Lemma payload_env:Y2Z header_layers.
Proof.
refine(YNC _ _ _ _ _ _ _ QdJ2.requests_decl(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(Qdrt.requests_hash_work _). }
refine(YNC _ _ _ _ _ _ _ requests_known(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(YkXq _ _ _ _(YkXw _)requests_checked). }
refine(YNC _ _ _ _ _ _ _ Ykr8(YbT _ _ _ YgS)).
2:{ intros input ctxt s0 k _;apply Ye1;exact(Ykr7 _). }
exact(YNC _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
Definition Yls9:=QdtL.enc_table|+ (strlit "block_rlp_length",QdtQ.length_price).
Lemma YlsA F:@Ydt F(YaW Yls9).
Proof.
refine(Ymx _ _ _ _ _ _(QdtL.Ylrw F)_(QdtQ.Yls8 F)).
vm_compute;reflexivity.
Qed.
Definition YlsB f:=if bool_decide(f=strlit "block_rlp_length")then YaW Yls9 f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over header_layers f.
Definition payload_price:=Eval vm_compute in match normal_quote_using Ylr8 YlsB(Yi guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using Ylr8 YlsB(Yi guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)payload_env)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(Un&P).
set(body0:=Yi guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:YiD body0 start YlsB).
{ intros f ps p sh n Decl;unfold YlsB;destruct(bool_decide(f=strlit "block_rlp_length"))eqn:Len.
{ intros Fee;apply Ye1;exact(YlsA _ _ _ _ _ _ Decl Fee). }
destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Test.
- apply bool_decide_spec in Test;rewrite Test in Decl;intros[= <-].
rewrite QdJ2.requests_decl in Decl;injection Decl as _<- _.
intros en r t j Path Me.
destruct(Y3a _ _ _ no_hash _ _ YlrC start en _(proj1 Mh)Path hash_marked)as(v&V&Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(Yn _ _ _ _ _ _ AtH Rv)as Full.
destruct(YlrI _ v 0 M B Un P(N.le_0_l _)Full)as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(Ylr9 en Me(YlrJ v en hp(path_mapped _ _ _ _ M Full)H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j(Yn _ _ _ _ _ _ AtH At)). }
refine(YVu _ _ _ _ Prices _ _ _ payload_checked start out fin cost(reached_root _ _)Mh).
unfold Yi;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as<-.
intros st r t j At Map E Nt W.
destruct(Ylr7 _ st 0 M B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ AtH At))as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.
Print payload_price.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QaB.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkG "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiU=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiU.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb2 QG.entry_call start YaV n ->region_quote(from_beacon n)silent block_known YiU=Some k ->Yb2 QG.entry_call start YiU k.
Proof.
intros R Q;refine(Y31(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiU k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ye1 QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YTQ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Theorem YlsC(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->Yb2 root start Yy4 bloom_call_price ->YanS root start cost ->forall p n,region_quote bloom_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros root M Bloom Calls p0 n0 Quote.
refine(Y31 bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ye1 root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YDP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yc4 YDP _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeY YDP QG.entry_call))in In;rewrite Yl01 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdtS.
Module QdtT.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QdtS QdLE.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yi guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else ordinary c p|_=>ordinary c p end.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>ordinary c p|Datatypes.S j,Seq(While _ _)q=>Yji 1(YoM(Some b)(pool c a b d j q))
|Datatypes.S j,Seq l q=>Yji 1(YoM(item c a d l)(pool c a b d j q))
|Datatypes.S j,Dec _ _ _ q=>Yji(YI p)(pool c a b d j q)
|_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 QG.entry_call start Yy4 bloom_call_price.
Hypothesis Calls:YanS QG.entry_call start c.
Hypothesis Sys:Yb3 C QG.entry_call start YsO a.
Hypothesis Req:Yb3 C QG.entry_call start request_program d.
Hypothesis Tx:Yb3 C QG.entry_call start Yek b.
Definition enough p v:=forall n,v=Some n ->Yb3 C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply Yyu;[exact Fl|exact(YlsC start c M Bloom Calls p n Q)].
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
assert(E:FLOOKUP Yh request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yh system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YsO,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Lemma seq_ok l q x y:enough l x ->enough q y ->enough(Seq l q)(Yji 1(YoM x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->enough q(pool c a b d j q)->enough(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:enough q(pool c a b d j q)->enough(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma YlsD p:floor_ok p=true ->enough p(pool c a b d O p).
Proof. intro F;destruct p;exact(ordinary_ok _ F). Qed.
Lemma pool_loop q j:enough q(pool c a b d j q) ->enough(Seq Yek q)(pool c a b d(Datatypes.S j) (Seq Yek q)).
Proof. intro Q;refine(seq_ok Yek q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Local Opaque pool enough.
Theorem pool_ok:enough YaV(pool c a b d 15%nat YaV).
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
apply YlsD;vm_compute;reflexivity.
Qed.
End Block.
End QdtT.
Module QdtU.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 Qa3f QyN QfK Qa4v QrO QxI QFh QbW QvD QwD QhT Qek Qel.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import Qke.
Definition combined(p:prices)block:=p Attempt+p Init+p Header+block.
Definition YlsE(p:prices)n:=covered_starts(fun _ _ s0 k=>YanS QG.entry_call(set_clock k s0)(Y0Z p) ->Yb2 QG.entry_call(set_clock k s0)YiU n).
End QdtU.
Module QdtV.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec QdKW QbR Qjn QaO QdP Qds Qat QaE.
Local Abbreviation row:=QagB.bloom_log_row.
Local Abbreviation rows:=QagB.bloom_rows.
Import QdKX QDv QcT QlK Qw9 QI6 QdIr QdJ6 Qgt.
Definition clear_bloom:=YFt(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yi guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Yci F YI clear_bloom 1000000.
Proof.
refine(YsU F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YFt,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YWH;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Yci F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(YsU F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qcpy.
Lemma count_by_budget {F}(s:state 64 F)logs:64*Ynl s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YOR.
generalize(YoI s logs)as d;intro d.
generalize(Ynl s logs)as n;intro n.
rewrite<-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold Yj9n;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:YRT s hp out st pad front ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front out) ->receipt_budget s logs<=w2n Yz ->QcT.YbM s(Yi guestFn_logs_bloom)56000000000000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=56000000000000000000-2000000).
assert(Q:QcT.YbM s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzq;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPC s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,Ysl front out a ->memory u a=memory s a).
{ intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(Y1L s u _ _ Data Preserve)as(Layout&Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yz)with 2952790016 in Budget.
apply YWn;intros n Nv p Pv i[= <-].
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe u _ _(n2w 8)Lu)(Qby.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe d _ _(n2w 0)Ld)(Qby.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoI u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoI u logs))d)).
assert(Init:row_inv head hp out st pad front logs(Ynl u logs)(Ynl u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynl;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzq rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdtV.
Module QdtW.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import SiteTracker QJ Qaw Qagc Qagd.
Import QdKU QdtV QdKV QcT.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->QcT.YbM(set_locals ls(dec_clock en))p 56000000000000000000.
Import Qcpy.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->receipt_budget s logs<=w2n Yz ->lreach(YdWh g yes no)s YdWg en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(YkiA s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YkiB _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb5 en st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- QcT.YbM ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all:destruct(Y1L s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &Same).
2:rewrite Same;exact Budget.
assert(Shift:forall a,Ysl front buf a ->Ysl front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y3z in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QdtW.
Module QdtX.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb.
Import Qcq8 Qage Qcq4 Qcpy Qcq1.
Import Qcq9 QdKU QdtW SiteTracker.
Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->lreach(receipt_fields guard g yes no)s YdWg t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qeq.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qeq.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjAM s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUP "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qeq.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qeq.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(YZk(loc "cumulative_gas"),v)=(None,y))by(exact(YdWm _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEK v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybi(strlit "start")(YZk(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb5 y st pad front)by(unfold Yb5;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybi(strlit "logs")(YZk(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,Ysl front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y3z in Free;rewrite Area by lia;apply W;lia. }
destruct(Y1L s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QdtX.
Module QdtY.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb Qage Qbe Qtl.
Import QUI Qcq9 Qcq4 Qcpy Qcq8 Qcq1.
Import QdKU QdtW QdtX SiteTracker QJ.
Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front hp) ->lreach(Yi guestFn_encode_receipt)s YdWg t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yi guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1L s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(Yj9z entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdWo=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdWo;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(YkiA b t(strlit "buf")YdWo _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybe _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybe _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdWp "succeeded")(YdWp "tx_type")YdWq YdWr)head YdWg t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Ysl front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y1L s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QdtY.
Module QdtZ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QcqG QdKT QdtY QdtW.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:mapped s ->YjJ(Yky(w2n out+96))s ->YdWB s out ->reached Yb4 s(Yi guestFn_encode_receipt)en ->YjAq en ->forall t,reached(Yi guestFn_encode_receipt)en(Yi guestFn_logs_bloom)t ->QcT.YbM t(Yi guestFn_logs_bloom)56000000000000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdXD s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdXC s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yki9 en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdtZ.
Module Qdta.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import Qzi Qyn.
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+YiL(w2n(p-(d+n2w 9))%w)|_=>800 end.
Definition YlsF(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=match vs,v with|[panSem.Val(Word d);panSem.Val(Word p)],panSem.Val(Word x)=>exists h:word 64,1<=w2n h/\w2n h<=9/\ x=(h+(p-(d+n2w 9)))%w|_,_=>False end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps YlsF).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(YkRp F)|exact(YkRy F)|exact(YkRv F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=YiL ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|cbn[YlsF];eexists;split;[|split;[|reflexivity]];unfold YF0 in*;lia]].
Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsN(w2n n)|_=>0 end)YPe);(strlit "rlp_finish_list",priced finish_steps YlsF)].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(YkS0 F)|exact(finish_list_spec F)]. Qed.
Lemma pushed_end(d p h:word 64):
((d+(h+(p-(d+n2w 9))))+n2w 9)%w=(p+h)%w.
Proof.
rewrite(WORD_ADD_COMM d), <-!WORD_ADD_ASSOC,WORD_SUB_ADD,WORD_ADD_COMM. reflexivity.
Qed.
Lemma YlsG(d p h:word 64):9<=w2n(d+n2w 9)%w/\ w2n(d+n2w 9)%w<=w2n p ->w2n p<=YcR+100 ->1<=w2n h ->w2n h<=9 ->w2n(d+(h+(p-(d+n2w 9))))%w+9=w2n p+w2n h.
Proof.
intros A B C D.
destruct(YkPL(d+(h+(p-(d+n2w 9))))%w(n2w 9))as[E|E];rewrite pushed_end,sum_value, (Y3x 9)in E by(unfold wrap,YcR in*;lia).
- lia.
- destruct(YkPL d(n2w 9))as[L|L];rewrite(Y3x 9)in L by(unfold wrap;lia).
+unfold YcR,wrap in*;pose proof(Ymh(d+(h+(p-(d+n2w 9))))%w);unfold wrap in*;lia.
+unfold YcR,wrap in*;pose proof(Ymh(d+(h+(p-(d+n2w 9))))%w);unfold wrap in*;lia.
Qed.
End Qdta.
Module Qdtb.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import Qzi Qyn Qdta.
Definition enc_price:N:=60000000000000.
Definition enc_state p n logs dst(a0:N) (l:env) (_:world)a:=exists i q,inside p(8*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000*i+200*N.min(w2n(q+n2w 9)%w) (YcR+200).
Definition topics_state p n lg d i q log r nt a(l:env) (_:world)b:=exists j t w,l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t);
(strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r);
(strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);
(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\
w2n t<=YcR+100/\w2n r+9<=w2n t/\b+100*w2n r<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn[vc turn panSem.ValWord ev evs word_of words_of op_word fresh YgP str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yi panLang.body
ZIP map List.map fst snd List.app rev List.rev YkP4 YdzM priced returns Ygf pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy[pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with|- _/\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:YiL n<=1000000000000.
Proof. unfold YiL,Yje;lia. Qed.
Lemma short_string n:YsN n<=1000000000000.
Proof. unfold YsN,Yje;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with|- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with|- 800+YiL ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=unfold after,enc_price,YcR in*;repeat match goal with|H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_finish vs))as B;clear H|H:?c<=YsN ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_string n))as B;clear H
end;repeat match goal with|H:?c<=1100000000000|- _=>revert H|H:?c<=1000000000000|- _=>revert H
end;clear - Cost Small Rest Pay;intros;lia.
Theorem enc_work F:@Yci F YI(Yi guestFn_encode_logs)enc_price.
Proof.
refine(YsU F enc_table 6 _[strlit "dst";strlit "logs"]_(enc_table_ok F)_).
intros vs w L;destruct vs as[|d[|lg[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=enc_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?];destruct d as[[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize(YgZ w(lg+n2w 0)%w) (YgZ w(lg+n2w 8)%w);intros p n.
apply(Yfm(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a(i&q&In& -> &Pay);reduce;pose proof(Y7G _ _ In)as Top;unfold Yje in Top.
assert(Rest:a<=46000000000000)by(unfold YcR in*;lia).
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in*;try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H(short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsN,Yje in*;lia].
values.
match goal with|- goes ?T(Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(YkPP T m p l w a kx kb kn kr eq_refl _)end.
match goal with|- context[Seq(While _ _) ?q] =>set(tail:=q)end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsN,Yje in*;lia].
change(w2n(n2w 20:word 64))with 20 in*.
cbn[YPe]in H3.
destruct H3 as(L&_&_&Hi&Fit).
apply(Yfm(topics_state p n lg d i q(YgZ u(p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w(YgZ w' (YgZ u(p+n2w i*n2w 8)%w+n2w 16)%w)a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,YcR in*;lia.
- pose proof(Y3x 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap,YcR in*;lia))as Early.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap,YcR in*;lia))as Later.
unfold after,YsN in*;lia. }
intros l v b(j&t&old& -> &Small&Grow&Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,YcR in*;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,YcR,YsN,Yje in*;lia].
destruct v0 as[[x]|?|? ?];cbn[YPe]in H6;try solve[tauto].
destruct H6 as(_&_&Lo&_&Safe).
change(w2n(n2w 32:word 64))with 32 in*.
enc_reduce;split;[apply Hx;unfold after,YcR,enc_price,YsN in*;lia|].
exists(j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,YcR in*;lia).
split;unfold after,YsN in*;lia.
- unfold tail;enc_reduce.
repeat first[progress values|unknown|match goal with|- _/\ _=>split| |- forall _,_=>intro end];try exact I;try solve[apply Hx;tail_pay Cost Small Rest Pay].
exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]].
cbn[YlsF]in H5,H11;destruct H5 as(h&A&B&Eq);destruct H11 as(g&C&Dg&Eg).
cbn[YPe]in H9;destruct H9 as(_&_&Data&_&Room).
clear - Pay Fit Cost Grow Small H3 H8 H10 A B Eq C Dg Eg Data Room.
unfold YcR in*.
pose proof(Y3x 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap;lia))as E0.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap;lia))as E1.
assert(E2:w2n(q+n2w 9+w0+w1)%w+9=w2n t+w2n h).
{ rewrite Eq;apply YlsG;unfold YcR;lia. }
pose proof(sum_value(q+n2w 9+w0+w1)%w w2 ltac:(unfold wrap;lia))as E3.
rewrite Eg,pushed_end,(sum_value _ g)by(unfold wrap;lia).
cbn[finish_steps panSem.ValWord]in H3,H10.
unfold YiL in H3,H10.
rewrite sub_value in H3,H10 by lia.
unfold after,YsN in*;lia.
Qed.
End Qdtb.
Module Qdtc.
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
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ QdtZ Qdtb QdKm QdKN QkE QpX QDi QbM QjZ QCt Qam Qcl Qax Qbi QaT Qao Qaa Qkj Qa4 QAm Qbp QdFq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yi guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match YmC(Yjh receipt_table)2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:YmC(Yjh receipt_table)2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yi guestFn_logs_bloom)t ->QcT.YbM t(Yi guestFn_logs_bloom)56000000000000000000) ->Yb2 enc en enc receipt_price.
Proof.
intro Bloom;refine(YW4 enc en _ 2(YIb enc en receipt_table _)enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yi guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yi guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ye1,enc_work.
Qed.
 
Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=YxP f&&negb(enc_name f).
Lemma encoder_checks:
(forallb(YqQ enc_header enc_name)(functions guestAst)=true/\forallb(YaG(YhY enc_header(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY enc_header(fun _=>false))(fun _=>true)QG.entry_call=true/\enc_header enc=true/\enc_header QG.entry_call=false) /\
(forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true/\Yfc out_mark enc_call calls_no_enc QG.entry_call=true) /\
YeY out_mark QG.entry_call=[Yeu] /\
(forallb(YaG enc_call later_calls)(functions guestAst)=true/\
forallb(fun p=>excludes_site enc_call later_calls p)(YeY YJd QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller(start en:state 64 HostMemory.HostMemory):panSem.code start=Yh ->reached QG.entry_call start enc en ->exists caller,reached QG.entry_call start Yeu caller/\reached Yb4 caller enc en.
Proof.
intros C At;destruct encoder_checks as((D&P&Top&Hit&Off) & (Closed&Init) &Only&Ex&Tail).
destruct(Yf2 enc_header(fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)as(site&v&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> &_);exact N).
assert(Bad:Yfc out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> &_).
- destruct kind as[[dst[[tag[key h]]|]]|];reflexivity.
- reflexivity. }
destruct(Yfo _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q&u&Cut&Ru&Way).
pose proof(Yc4 _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(YP _ _ C _ _ Ru)as Cu.
destruct(YkCy YJd _ _ _ _ Way)as[(site1&R1&K1)|(m&t&Mm&R1&R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(QiF.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(Yn _ _ _ _ _ _ Ru R1)as Rm.
pose proof(Yc4 _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(YaU enc_call later_calls Ex _ _ _ _(YP _ _ C _ _ Rm)Tail R2);congruence.
Qed.
Theorem covered_receipt:Yjx enc receipt_price.
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(YkiW YcZ Yfy)));intros input ctxt s0 k(Facts&Callers).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
refine(receipt_work en _ en r t j(reached_root _ _)Me E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End Qdtc.
Module Qdtd.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QEU QaE Qat Qah Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h Qcf Qao Qbj QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qax Qmw QGR QTk QGG QP8 Qb1 Qar Qez Qbm Qaw QZA Qc5 QHT Qdg QbE Qmn Qkr QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qgg Qc6 Qdn Qjm QZ QWd Qda QiT QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qn7 QT QU Qca Qan QuR Qmr Qq2 Qai Qc2 QvP QeT QdQ QjR Qae Qay QtJ QNy Qlo QaH Qa3 Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls merge_program YkmO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdUo QdUn QdU5 QdU6 QdL7 Qfg QdUl QY QlZ QgV.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yai sys YbJ z/\
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\
Yj z tx 32=panSem.Word tab/\Yj s tx 32=panSem.Word tab/\
Yj s tab 24=Yj z tab 24.
Import QdUp QdUq Q3l QX6 Qab.
Import words.
Import QdW5 QdW1 QdW6.
 
Definition merge_base:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)0.
Definition merge_byte:N:=Eval vm_compute in(merge_step+union_allowance inner_limit)/120+1.
Lemma merge_affine m d:120*m<=d ->priced_merge(union_allowance inner_limit)m<=merge_base+merge_byte*d.
Proof.
intros D.
assert(Unit:merge_step+union_allowance inner_limit<=merge_byte*120)by(vm_compute;discriminate).
change merge_base with(priced_merge(union_allowance inner_limit)0);unfold priced_merge.
rewrite N.mul_0_r,N.add_0_r;apply N.add_le_mono_l.
eapply N.le_trans;[exact(N.mul_le_mono_r _ _ m Unit)|].
rewrite<-N.mul_assoc;apply N.mul_le_mono_l;exact D.
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem transaction_merge_delta:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yai sys ->reached Yai sys merge_program s ->forall d,(forall z,reached Yai(Yf0 1 sys)YbJ z ->room sys<=room z+d) ->QcT.YbM s merge_program(merge_base+merge_byte*d)).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(YlB1 YcZ Yfy)
(Yov 1 _(transaction_delta YcZ Yfy))))).
intros input ctxt s0 k(Facts&Link&Delta)sys s Root At d Bound.
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Link sys s Root At)as(bs&tx&arr&extra&H&Old& (hp&old&others&Src&bw&ow&T&Seed&_) &z&tab&Rz&Tz&Oz&Os&Same).
destruct(Delta(Yf0 1 sys)z(YlO 1 _ _ _ _ Root)Rz)as(tx0&tab0&m&G& (_&O) & (_&Count) &Budget).
rewrite Tz in G;injection G as<-;rewrite Oz in O;injection O as<-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as<-.
change(room z+160+120*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof((merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(YlAz _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s(union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site)U Outer r t j E Good W)_).
apply merge_affine;lia.
Qed.
End Facts.
End Qdtd.
Module Qdte.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QN QT QcL QG Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S QCt QjZ QbM Qat QQ QJ QeO QkE.
Import QdKN QdKo QpJ QpX QDi QVp QWR QdKr Qek Qke Qni QbH QJ QGI QcB QrK.
Import QdK1 QdKH QxQ Qe4 Qel FrameIterationWork Qxh QwZ QAN QBC QX6 Q3l.
Open Scope N_scope.
Import QTz QJN QpX QdUY Q1D QdUZ QBj QpJ QVp Q3v QdV3.
Local Opaque evaluate Yh guestAst evaluate_decls low_rate.
 
Import Q13 QWm QrK QjJ Qwp.
Definition YlsH:N:=12084783354616.
Lemma YlsI:Ykdo(YaW YlAE) "recover_authority" YlsH=true.
Proof. vm_compute;reflexivity. Qed.
Theorem grant_work F:@Yci F YI(Yi guestFn_recover_authority)YlsH.
Proof.
refine(Ykdp YlAE "recover_authority" _ _ _ ltac:(vm_compute;reflexivity)YlsI).
unfold YlAE;apply sink_sound;[exact(YkeL F)|].
apply List.Forall_app;exact(conj(YlAD F)(YVO F)).
Qed.
Definition YlsJ:=(YkeN Ypw) |+ (strlit "recover_authority",YlsH).
Definition YlsK:N:=3132472433735148822218.
Print YlsK.
Lemma marked_checked:YfY(low_rate YlBK YlsJ)YlsK=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_at_rate C n:YfY(low_rate C YlsJ)n=true ->Ykkp ->covered_starts(fun _ _ s0 k=>Yb3 C QG.entry_call(set_clock k s0) (Yi guestFn_set_delegation)n).
Proof.
intros Q O;refine(YbT _ _ _(Yav _ _ O YlAl));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(YbU(Yi guestFn_set_delegation)s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(Yi guestFn_set_delegation)s C YlsJ _ n(Ygv _ _ Q)s(reached_root _ _)).
refine(QpX.put_given _ _ _(strlit "recover_authority",YlsH) (YkeQ _ _ _(YOl(Yi guestFn_set_delegation)s Ypw Gm))_).
refine(YgH _ _ "recover_authority" _ _ _(Ye1 _ _ _ _(grant_work _)));vm_compute;reflexivity.
Qed.
End Qdte.
Module Qdtf.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac Qek Qel Qe4 QCf Qam Qaf QU0 QdM4 QdM5 QdM6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QdM7 QdU6 QdUg QdUf QGg Qfg.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YNx scan_base.
Lemma builder_add d:YNx(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YNx scan_base);unfold YNx.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->forall d,(forall z,reached Yai sys YbJ z ->room sys<=room z+d) ->Yb3 tx_rate Yai sys(Yi guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(Yksq YcZ Yfy)
(Yav _ _(Ykso YcZ Yfy)(Yav _ _(transaction_delta YcZ Yfy)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yai sys YnQ s)in At;change(Yff tx_rate s YnQ(fixed_builder+scan_byte*d)).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Yksm sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YKr witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(Ylh _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qdtf.
Module Qdtg.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac Qek Qel Qe4 QCf Qam Qaf QU0 QdM4 QdM5 QdM6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QdM7 QdU6 QdUA QdU9 QGg Qfg.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YNx scan_base.
Lemma builder_add d:YNx(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YNx scan_base);unfold YNx.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->forall d,(forall z,reached Yai sys YbJ z ->room sys<=room z+d) ->Yb3 tx_rate Yai sys(Yi guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(Yksq YcZ Yfy)
(Yav _ _(Ykso YcZ Yfy)(Yav _ _(transaction_delta YcZ Yfy)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yai sys YnQ s)in At;change(Yff tx_rate s YnQ(fixed_builder+scan_byte*d)).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Yksm sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YKr witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(Ylh _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qdtg.
Module Qdth.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qli QdOF QdOD QdOE Q8E Qcpm Qa4 Qb8 Qkj.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdOG QdND QdOC QdOB QdNp QcpZ.
Local Abbreviation credit:=(Yi guestFn_create_ether).
Local Abbreviation erase:=(Yi guestFn_clear_account_preserving_balance).
Import Qcps QcpY QdOH QdOJ QdOM QdOL Q3R Q3J SiteTracker QcqU Qcpq Qcpk QdOY QdOI Q82.
Import lemmas.
Import Qao Qcpo Qcd Qan QQP Qah Qav.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y4o bs tx msg fence first low outer src).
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
Hypothesis U:YD QG.entry_call start 0.
Hypothesis P:YC QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yeu caller.
Hypothesis Work:Yba start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:Yj95 O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb4 caller q x ->lreach Yeu caller q x ->CreditInv x ->YN q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in
b=credit/\Yzx start caller credit en/\mapped en/\amount_shaped en/\
exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(Qcps.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(YbN _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Lex))Here En)as At.
pose proof(YP _ _(proj1 mapped0)_ _(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Lex)))as C.
destruct(Ykxx input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKP O item bs arr tx msg(Yy3 bo rcs j).
Hypothesis Scratch:Yb5 caller Yc9 Yc8 YG.
Lemma credit_first(x y:S):reached Yb4 caller sender_credit x ->lreach Yeu caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QQP.sender_operand;YilA "gra"]).
destruct(Yj8F(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YN sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(Yj9C O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yae _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>Yj6w O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yky2 create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yky0 input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yeu caller q x ->YN q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YXv ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(Yj98 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YP _ _(proj1 mapped0)_ _ Rc)
(conj(Yj9E O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb QdKB QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Import words.
Import Qgw QdNP QdNQ QdNR QdNS QdOA QdNs Qb4.
Import finite_map.
Import Q82 QaR QdKQ QdKe Qa4 QU QdON Qd74 Qd1h QuM QY Qac.
Import words.
Import QdOZ QTz QdOX Qa6 QdOh QdOb.
Import QdUM QdlF QdOI QdOW QdOY QdOP QSo IRBackCapBuilderShift.
Import QdlG QbEA Q3s Qci.
Definition erase_mark(p:prog 64):=Ypk p(Yi guestFn_clear_account_preserving_balance).
Definition YlsL(f:mlstring):=negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"])f).
Definition YlsM(f:mlstring):=negb(bool_decide(f=YSZ true)).
Example via_tx:forallb(Yws[strlit "process_transaction"]erase_mark YlsM)(functions guestAst)=true/\
excludes_site erase_mark YlsM QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(YaG erase_mark YlsL)(functions guestAst)=true/\
forallb(fun q=>negb(erase_mark q))(Qci.subs Yai)=true/\
forallb(fun f=>YlsL f||bool_decide(f=YSZ true))(Qci.callees Yai)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlsN:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0) (Yi guestFn_clear_account_preserving_balance)e ->cheap_destroys(Yi guestFn_clear_account_preserving_balance)e).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ YleY)).
intros input ctxt s0 k(Facts&Work)e Path.
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
assert(Mark:erase_mark(Yi guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(YsZ[strlit "process_transaction"]erase_mark YlsM(proj1 via_tx)_ _ _ _(proj1 M) (proj2 via_tx)Path Mark)as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcR.YbN _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdFD.Y1P x _ args b ls rt Yai Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed&No&Calls).
destruct(YfX5 _ _ _ _ Inside)as[L|(a&z&g&xs&p&ys&sh&L&H&Ent&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(Qci.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YKc _ _ _ _(Qci.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+pose proof(Yc2 _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)as C.
pose proof(Yer _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(YaU _ _ Closed p(set_locals ys(dec_clock z))_ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u(Yn _ _ _ _ _ _ Rest R)).
Qed.
End Qdth.
Module Qdti.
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
Import Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QEQ QpX Q3l QjK QJ QQ QN QT Qaa QcT.
Open Scope N_scope.
Import QdoH.
Import QcB.
Definition wd_clear:=(strlit "destroy_storage",QSj.YmW)::(strlit "decode_account_from_leaf",QdYW.leaf_cost)::(strlit "htab_set",QdVx.YlCk)::Qdgs.decoder_rows.
Definition names_wd:=List.map strlit["jset";"set_account";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(Ykdz P)names_wd(YOJ P).
Lemma wd_env_ok {F} root(start:state 64 F)P:List.Forall(YbU root start)P ->YiD root start(YaW(wd_map P)).
Proof.
intro G;unfold wd_map;apply(Ykbj(Ykdz P) (fun w=>YiD root start(YaW w)) (fun w f=>Yke5 root start P w f)).
exact(Y1u root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map QjJ.rc(Qlq.cost(QjJ.known(wd_map P)sharp_rows)YgN 40 p[]).
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(YbU root start)P ->wd_cost P p=Some n ->Yb2 root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qlq.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qlq.Yajh root start YsM YgN YMM Yke4 sharp_rows _ 40 _ o(YVO F) (wd_env_ok _ _ _ G)C).
Qed.
Import QdPu Q3u.
Import Qdth QSj QdUM QpX QjZ QCt.
Import ListNotations.
Local Abbreviation Erase:=(Yi guestFn_clear_account_preserving_balance).
Definition ep:=Eval vm_compute in match wd_cost wd_clear Erase with Some x=>x|None=>0 end.
Print ep.
Print QdVx.YlCk.
Lemma YlsO:wd_cost wd_clear Erase=Some ep.
Proof. vm_compute;reflexivity. Qed.
Import QTz QpJ Qva QdKN QdKo QdJU.
Definition es:=((strlit "clear_account_preserving_balance",ep)::Yq7).
Definition live_row:N:=Eval vm_compute in match YMN[] (Yjh es)deletion_row with Some n=>n|None=>0 end.
Print live_row.
Lemma YlsP {F} root(start:state 64 F):List.Forall(YbU root start)Yq7 ->
(forall e,reached root start Erase e ->cheap_destroys Erase e) ->Yb2 root start deletion_row live_row.
Proof.
intros L A.
assert(E:Yb2 root start Erase ep).
{ intros s r t k At M Ev Nt W.
assert(G:List.Forall(YbU Erase s)wd_clear).
{ constructor;[|constructor;[|constructor;[|apply Qdgs.decoder_given]]].
intros ps p sh Lookup.
assert(Decl:FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yi guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite Decl in Lookup;injection Lookup as<- <- <-.
intros u r0 t0 k0 At0 _;exact(A s At u At0 r0 t0 k0).
refine(QpJ.YgH Erase s "decode_account_from_leaf" _ _ _(Ye1 _ _ _ _(@QdYW.account_price F))).
vm_compute;reflexivity.
refine(QpJ.YgH Erase s "htab_set" _ _ _(Ye1 _ _ _ _(QdVx.YlCl F))).
vm_compute;reflexivity. }
exact(wd_cost_sound Erase s wd_clear Erase ep G YlsO s r t k(reached_root _ _)M Ev Nt W). }
assert(G:List.Forall(YbU root start)es).
{ constructor;[|exact L]. refine(YgH _ _ "clear_account_preserving_balance" Erase ep _ E);vm_compute;reflexivity. }
refine(YWN root start[]_(YIb _ _ _ G) (List.Forall_nil _)_ _ _);vm_compute;reflexivity.
Qed.
End Qdti.
