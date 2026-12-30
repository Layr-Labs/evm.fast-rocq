From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0171.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.
Module HeapPath.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
 
Import Qh4.


Import QzL Qoy Qb6 Qaxk Qb0 Qb2 QmQ Qgl Qxn Qau QcB QdC QhM.
Import Qh4 QiJ.
Import ListNotations.
Open Scope hol_string_scope.
Local Opaque source_work.
Section Path.
Context {F:Type}.
Variable C:N.
Variable start:state 64 F.
Let root:=QG.entry_call.

(* A declaration returning normally transfers the remaining room to its continuation.
   The first declaration may establish its own heap invariant at body entry. *)
Lemma bind_end (gate:state 64 F->Prop)(budget:state 64 F->N) key sh f args q a b:
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ych C root start body a) ->
(forall s u body,gate s -> globals u=globals s ->reached root start body u ->
 (exists ps rt,FLOOKUP Yi f=Some(ps,(body,rt))) ->
 has_heap u /\ C*room u<=budget s) ->
Qco6.finish_paid C root start q b ->
forall s,reached root start (DecCall key sh f args q) s ->mapped s ->gate s ->
forall r t k,evaluate(DecCall key sh f args q,s)=(r,t) -> r<>Some TimeOut ->
source_work YI (DecCall key sh f args q) s=Some k ->
k<=YI(DecCall key sh f args q)+(a+b)+budget s.
Proof.
intros P Supply Q s Re M H r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;lia].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Look:exists ps rt,FLOOKUP Yi f=Some(ps,(body,rt))).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];do 2 eexists;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Site.
destruct(Supply s (set_locals ls(dec_clock s)) body H eq_refl Site Look)as[Heap Cap].
destruct Look as(ps & ret & D).
pose proof(P _ _ _ D _ Site M Heap)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y).
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;
try solve[injection W as <-;injection E as <- <-;lia].
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
pose proof(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe ltac:(injection E as <- _;exact good) Hw)as X2;
change(room entry)with(room z)in X2 end.
injection W as <-;lia.
Qed.

Lemma end_call f args a:
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Qco6.finish_paid C root start body a) ->
Qco6.finish_paid C root start (panLang.Call (Some(None,None)) f args)
 (YI(panLang.Call (Some(None,None)) f args)+a).
Proof.
intros P s Re M H r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;lia].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Qco6.finish_paid C root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(called_run (Some(None,None)) f args s body ls rt En))M H)as Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.

pose proof(Bd _ _ _ B Good J)as X;change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct o as[[]|];injection W as <-;lia.
Qed.

Lemma end_seq p q a b:Qco6.finish_paid C root start p a ->Ycj root start q b ->
Qco6.finish_paid C root start(Seq p q)(1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(Ps _ _ _ L Nt J);injection W as <-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J).
pose proof(Q u _ _ h(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L))(YP _ _ _ _ L M) E Nt Hw).
injection W as <-;change(1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.

Variable env:mlstring->option N.
Definition bound_call f:=if bool_decide(f=strlit "alloc")then Some 84 else
match FLOOKUP Yi f with Some(_,(body,_))=>if floor_ok body then env f else None|None=>None end.
Fixpoint tail_at(n:nat)(p:prog 64):prog 64:=match n,p with
| Datatypes.S m,Seq _ q|Datatypes.S m,Dec _ _ _ q|Datatypes.S m,DecCall _ _ _ _ q=>tail_at m q
| _,_=>p end.
Definition step_price(p:prog 64):option N:=
if floor_ok p then YdL env p else
match p with
| panLang.Call(Some(_,None)) f _=>if YhO p then Qh4.plus(Some(YI p))(Qh4.plus(bound_call f)(Some 0))else None
| _=>None end.
Fixpoint spine(n:nat)(p:prog 64)(last:N):option N:=match n,p with
| O,_=>Some last
| Datatypes.S m,Seq l q=>Qh4.plus(Some 1)(Qh4.plus(step_price l)(spine m q last))
| Datatypes.S m,Dec _ _ _ q=>Qh4.plus(Some(YI p))(spine m q last)
| Datatypes.S m,DecCall _ _ f _ q=>Qh4.plus(Some(YI p))(Qh4.plus(bound_call f)(spine m q last))
| _,_=>None end.
Hypothesis Sound:Ykr root start env.
Lemma bind_price f n:bound_call f=Some n ->forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ych C root start body n.
Proof.
unfold bound_call;destruct(bool_decide(f=strlit "alloc"))eqn:A.
- apply bool_decide_spec in A;subst f;intros[= <-] ps body rt D.
rewrite QNp.alloc_decl in D;injection D as _ <- _;apply Qa4S.alloc_paid.
- destruct(FLOOKUP Yi f)as[[ps0[b0 r0]]|]eqn:E0;[|discriminate].
intros Price ps body rt D;injection D as <- <- <-;destruct(floor_ok b0)eqn:Fl;[|discriminate].
exact(YFS C _ _ _ _ Fl(Sound _ _ _ _ _ E0 Price)).
Qed.
Lemma step_price_ok l a:step_price l=Some a ->Ych C root start l a.
Proof.
unfold step_price;destruct(floor_ok l)eqn:Fl.
- intro Pa;exact(YFS C _ _ _ _ Fl(YSo _ _ _ _ Sound _ _ (YVN _) Pa)).
- destruct l;try discriminate;destruct o as[[dst[h|]]|];try discriminate.
destruct(YhO _)eqn:Pure;[|discriminate].
intro H;apply Qh4.Ykq in H as(x & y & [= <-] & Py & ->);apply Qh4.Ykq in Py as(a0 & b0 & Pa & [= <-] & ->).
refine(paid_call C root start _ _ _ a0 0 (bind_price _ _ Pa) Pure _);intros ? ? ? ? D;discriminate D.
Qed.
Lemma spine_ok n:forall p last total,
spine n p last=Some total ->Qco6.finish_paid C root start (tail_at n p) last ->
Qco6.finish_paid C root start p total.
Proof.
induction n as[|m IH];intros p last total Price Tail.
- change(Some last=Some total)in Price;injection Price as <-;exact Tail.
- destruct p;cbn[spine]in Price;try discriminate Price.
+ apply Qh4.Ykq in Price as(x & y & [= <-] & Py & ->).
eapply Qco6.paid_dec;exact(IH _ _ _ Py Tail).
+ apply Qh4.Ykq in Price as(x & y & [= <-] & Py & ->).
apply Qh4.Ykq in Py as(a & b & Pa & Pb & ->).
eapply Qco6.paid_seq;[exact(step_price_ok _ _ Pa)|exact(IH _ _ _ Pb Tail)].
+ apply Qh4.Ykq in Price as(x & y & [= <-] & Py & ->).
apply Qh4.Ykq in Py as(a & b & Pa & Pb & ->).
intros s0 Re M H r t k E good W.
refine(bind_end has_heap (fun s=>C*room s) _ _ _ _ _ _ _ (bind_price _ _ Pa) _ (IH _ _ _ Pb Tail) s0 Re M H r t k E good W).
intros s1 u body [low Heap] Eq _ _;split;[exists low;rewrite Eq;exact Heap|unfold QiJ.room;rewrite Eq;apply N.le_refl].
Qed.
End Path.
End HeapPath.

Module CountedTrie.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QHX Qa0K QbvA QbFf QcoY QeS Qb3 Qaa QJ Qae.
Import QdW9 Qb8Z Qaw.
Theorem count_budget {F} (base:state 64 F) limit root(start:state 64 F)b:(forall s,reached root start ridge s->Y7 s /\Ybt6 base s /\ QdW9.left s<=limit)->Ycj root start YkH b ->
let g:=fst YbaD in let c:=YI(While g YkH)in
Ycj root start(While g YkH) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnI YI g YkH(fun st k=>mapped st /\ reached root start(While g YkH)st /\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YkH(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YFQ YkH eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;destruct(Limit st At)as(Arena & Live & _);exact(YkVV base st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
destruct(Limit s Reached)as(_ & _ & Size);unfold rank,balance;lia.
Qed.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qb8e QCs.

Import QLa Qb8Z Qaw QbFf QbvA QdW9.
Section Count.
Variable limit:N.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Yaep update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
exact(QcA0.ridge_reflects limit update digest).
Qed.

Lemma ridge_loop {F} (base:state 64 F) root(start:state 64 F)b:
(forall s,reached root start ridge s->Y7 s /\Ybt6 base s /\ QdW9.left s<=limit)->Ycj root start YkH b ->
reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as <-;exact(count_budget base limit root start b Lim Row).
Qed.
Local Opaque YkH Yaep ridge_extra YbRV guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} (base:state 64 F) root(start:state 64 F)update digest:
(forall s,reached root start ridge s->Y7 s /\Ybt6 base s /\ QdW9.left s<=limit)->
Ycj root start(Yh guestFn_mpt_set)update ->
Ycj root start(Yh guestFn_mpt_root)digest ->
Ycj root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YdXK _ _ _ _ U R)as Env.
apply(Y6m root start(ridge_extra(340+update))(Yaep update digest)Env);
[apply (ridge_loop base);[exact Lim|];exact(YSo root start _ _ Env YkH _(YVN _) (YdXL update digest))|exact(ridge_reflects update digest)].
Qed.
End Count.
End CountedTrie.

Module HeapBloom.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qbal Qex.
Import QbVc Qb3 Qiu QaP Qd3 Qdf Qay QaH.



Import QcdX QM9 Qdx QoY Qyy QNp QaBN Qbvd Qi2.
Import QbEQ QdX6 Qcy9.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
YP7 s hp out st pad front ->Ya s(strlit "logs")logs ->YaFJ s logs(YrF front out) ->
YmO s logs<=8388608 ->
Qdx.YbV s(Yh guestFn_logs_bloom)416074956800036000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=416074956800036000000-2000000).
assert(Q:Qdx.YbV s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yze;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(apply N.ltb_lt;vm_cast_no_check(eq_refl true)).
destruct(YNX s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(apply N.ltb_lt;vm_cast_no_check(eq_refl true))ltac:(lia)Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(YP _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:YaFJ u logs(YrF front out)).
{ refine(YcI5 s u _ _ Data _);intros a(_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:YmO u logs<=8388608).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_ & (_ & [Lo|Lo]) & _);apply Keep;[left;exact Lo|right;lia]. }
unfold YmO,QbA.Y8 in Count|-*;rewrite Q;exact Count. }
apply YVM;intros n Nv p Pv i[= <-].
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc u _ _(n2w 8)Lu)(QbA.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc d _ _(n2w 0)Ld)(QbA.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yn6 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yn6 u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(YmO u logs)(YmO u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:YbY u st pad front)by(unfold YbY;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold YmO;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yze Qavt.bloom_rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI Qavt.bloom_rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.

(* charged is cumulative bytes of backing arrays since creation. *)
Inductive backing:N->N->Prop:=
| initial_array:backing 16 128
| doubled_array:forall cap charged,backing cap charged ->
  backing (2*cap)(charged+16*cap).
Lemma growth cap charged:backing cap charged ->
 charged+128=16*cap /\ (cap<=8388608 \/ 16777216<=cap).
Proof.
intro G;split.
- induction G;lia.
- assert(P:forall a b,backing a b ->forall k:N,16*2^k<a ->32*2^k<=a).
  { intros a b T;induction T as[|a b T IH].
    - intros k L;pose proof(N.pow_nonzero 2 k ltac:(discriminate));lia.
    - intros k L;destruct(N.eq_dec k 0)as[->|Z].
      + assert(H:16<=a)by(clear -T;induction T;lia).
        change(32*1<=2*a);lia.
      + replace k with (N.succ (k-1))in L|-* by lia.
        rewrite N.pow_succ_r' in L|-*.
        specialize(IH (k-1) ltac:(lia));lia. }
  specialize(P _ _ G 19);change(8388608<cap ->16777216<=cap)in P;lia.
Qed.
Lemma vector_limit n cap charged:backing cap charged ->charged<=251658240 ->n<=cap ->n<=8388608.
Proof. intros G B L;destruct(growth _ _ G)as[A D];lia. Qed.
End HeapBloom.

Module HeapWS.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Import QQI QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QnC.
Import Qco2 QcRZ.

 
Definition ws_prices:=paid_table(over QQJ.YdDV)funded_prices QQJ.Yd6v.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_cast_no_check(eq_refl(Some ws_layers)). Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>
Yfq witness_rate QG.entry_call(set_clock k s0) (Ydb ws_layers)).
Proof.
refine(Yb9 _ _ _(YaI _ _ QQJ.YeFs funded_environment)).
intros input ctxt s0 k(E & R).
exact(Ycu9 witness_rate _ _ _ QQJ.Yd6v E _ _ R ws_checked).
Qed.
End HeapWS.

Module HeapRead.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.

Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import HeapWS Qco2 Qws Q5l QuR.

 
Import QcSs HeapWS Qco2.
Definition rest_quote:=QnC.paid_quote(YaZ Yb2t)HeapWS.ws_layers Y1R.
Definition read_flat:=(YNm Yb2t(Yh guestFn_ws_storage_root_of),YaZ YwN(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YI Y1R+(n+100))(m-56*C)in Some(YI YaxI+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(full_rate C)no_mark 60 Yi1.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN Yb2t.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Hypothesis Dec:Ycg root start Y25.
Lemma entry_env:Ykr root start(YaZ YwN).
Proof. exact(YfaV root start[Y25](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ych C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ych C root start YaxI n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl & Q3);apply pair_equal_spec in Fl as(Q1 & Q2).
refine(Qdd2.read_paid root start C a m r _(YaJn root start Yb2t(Ygho root start)_ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with |-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ Qyy.YaCr Q2).
intros s R M H;refine(YPG witness_rate C s Y1R r Rc _ M H _);[vm_cast_no_check(eq_refl true)|].
exact(QnC.paid_quote_ok _ _ _ _ _ _ _(Ygho root start)Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:Y2V f p ->Ych C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ych C root start body n.
Proof. intros D P ps body rt L;unfold Y2V in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ych C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(YNm YwN)(YaZ YwN)rate no_mark 60 p=Some n ->Ych C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(YNm YwN)(YaZ YwN)rate no_mark root start(YaJn root start YwN entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->Ych C root start Yi1 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
End HeapRead.

Module HeapRows.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Import Qws.
Import HeapRead HeapWS Qco2.
Import Q8C QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Local Opaque evaluate Yi guestAst source_work.

 
Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(Yah5 trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(YNm YwN)(YaZ YwN)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaZ YwN f end.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed Yi1.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:Ycg root start Y25.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->Ych witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(Yah5 _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(YFS _ _ _ _ _ Fl),Yfu;intros s r t k M E Nt W;destruct(Yeg4 F)as(Nm & All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(YbQ7 F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->Ych witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->Ych witness_rate root start p m)
by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ych witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as <-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(YFS _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
End Row.
End HeapRows.

Module HeapPairing.
Import Qab.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G Qbd1 QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import QdTJ QczN Qam6 QdG QaH.

Import QaZs QaT9 Qdeq.
Definition fee_rate:N:=10000000000000.
Definition value(o:option N):=match o with Some n=>n|None=>0 end.
Definition tail_cost:=Eval vm_compute in value(tier fee_rate tail_table no_loops 100 at_k charge_tail).
Definition debit_cost:=Eval vm_compute in value(tier fee_rate tail_table no_loops 100 [] pair_debit).
Lemma tail_ok:tier fee_rate tail_table no_loops 100 at_k charge_tail=Some tail_cost.
Proof. vm_cast_no_check(eq_refl(Some tail_cost)). Qed.
Lemma debit_ok:tier fee_rate tail_table no_loops 100 [] pair_debit=Some debit_cost.
Proof. vm_cast_no_check(eq_refl(Some debit_cost)). Qed.
Definition total:=1+(debit_cost+tail_cost).
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yga fee_rate s charge_tail total.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption || first[exact Y7l|exact Y95]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u & U)|No].
- specialize(K u U);pose proof(YaLx fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k tail_cost s tail_ok(reached_root _ _)M H K)as Pay.
  intros r t j E Nt W;destruct(Pay r t j E Nt W)as[B G];split;[unfold total;lia|exact G].
- change(Yga fee_rate s(Seq pair_debit pair_after) (1+(debit_cost+tail_cost))).
refine(Qts.at_seq _ _ _ _ _ _ _ _).
+ exact(YaLx fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]debit_cost s debit_ok
(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+ intros u U;exfalso;apply No;eauto.
Qed.

Definition pair_flat:=2330+total.
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yga fee_rate s blue_pair pair_flat.
Proof.
intros M H V r t k E Nt W.
destruct(YbFe _ _ _ _ cut_ok s)as[[BE BW]|(u & Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_cast_no_check(eq_refl true)).
refine(YMS fee_rate s _ pair_flat Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);unfold pair_flat;lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last & Run & Gl).
destruct(YaQ YI charge_tail u)as(j & J).
destruct(Ybwd _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YZY _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,QiJ.room in *;rewrite Gl,Same in Paid;unfold pair_flat;lia|].
unfold has_heap in *;rewrite <-Gl;exact G.
Qed.
End HeapPairing.

Module HeapPrecompile.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF QaYj Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qdeq Qa0G QczN Qbye.


Import QNZ.
Definition lean_rate:N:=HeapPairing.fee_rate.
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100%nat[]p).
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YaLx lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n) ->Yfc lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yfc lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:=Eval vm_compute in HeapPairing.value(grown digits(Yh guestFn_pre_modexp)).
Definition price_ecrecover:=Eval vm_compute in HeapPairing.value(grown base_rows(Yh guestFn_pre_ecrecover)).
Definition price_sha256:=Eval vm_compute in HeapPairing.value(grown base_rows(Yh guestFn_pre_sha256)).
Definition price_ripemd160:=Eval vm_compute in HeapPairing.value(grown base_rows(Yh guestFn_pre_ripemd160)).
Definition price_p256verify:=Eval vm_compute in HeapPairing.value(grown point_rows(Yh guestFn_pre_p256verify)).
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",price_ecrecover);(strlit "pre_sha256",price_sha256);(strlit "pre_ripemd160",price_ripemd160);(strlit "pre_p256verify",price_p256verify);
(strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",HeapPairing.pair_flat);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YeT:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YeT:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yg1(grown base_rows(Yh guestFn_pre_ecrecover))price_ecrecover=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_sha:Yg1(grown base_rows(Yh guestFn_pre_sha256))price_sha256=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_ripemd:Yg1(grown base_rows(Yh guestFn_pre_ripemd160))price_ripemd160=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Definition point_rows:=least base_rows(known(fst Ybv3)(snd Ybv3)).
Lemma check_p256:Yg1(grown point_rows(Yh guestFn_pre_p256verify))price_p256verify=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_modexp:Yg1(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_cast_no_check(eq_refl true). Qed.
 
Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.


Lemma new_computed:Yg1(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Lemma base_hold:holds root start base_rows.
Proof. exact(YmZ root start Yi8 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YOR YRJ Y7l Y95)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Yavz).
{ exact(YcmP F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=QczS.YgqF root start /\ forall s,reached root start blue_pair s->mapped s->Qam6.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Yfc lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YhP _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YhP _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YhP _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(YhP _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YcvO F))(proj2(YcvO F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(Q5l.YPG QcQz.fee_rate lean_rate s(Qcob.msm true)4775 ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))ltac:(vm_cast_no_check(eq_refl true))M H(Qdex.YgqG true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(Q5l.YPG QcQz.fee_rate lean_rate s(Qcob.msm false)4775 ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))ltac:(vm_cast_no_check(eq_refl true))M H(Qdex.YgqG false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(HeapPairing.blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YhP _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yfc lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ych lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded /\ forall s,reached root start Yqe s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ych lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (YhP _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YMS lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End HeapPrecompile.

