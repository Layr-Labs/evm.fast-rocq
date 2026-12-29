From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0002 ProofBatch0001 ProofBatch0006 ProofBatch0159 ProofBatch0155 ProofBatch0154 ProofBatch0045 ProofBatch0007 ProofBatch0041 ProofBatch0043 ProofBatch0015 ProofBatch0014 ProofBatch0017 ProofBatch0034 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0013 ProofBatch0020 ProofBatch0011 ProofBatch0044 ProofBatch0021 ProofBatch0120 ProofBatch0119 ProofBatch0156 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0150 ProofBatch0157 ProofBatch0158 ProofBatch0010 ProofBatch0029 ProofBatch0012 ProofBatch0009 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0092 ProofBatch0036 ProofBatch0066 ProofBatch0067 ProofBatch0026 ProofBatch0058 ProofBatch0054 ProofBatch0023 ProofBatch0057 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0068 ProofBatch0151 ProofBatch0083 ProofBatch0106 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0028 ProofBatch0077 ProofBatch0024 ProofBatch0127 ProofBatch0147 ProofBatch0148 ProofBatch0080 ProofBatch0142 ProofBatch0122 ProofBatch0082 ProofBatch0053 ProofBatch0139 ProofBatch0039 ProofBatch0089 ProofBatch0129 ProofBatch0121 ProofBatch0116 ProofBatch0144 ProofBatch0047 ProofBatch0087 ProofBatch0086 ProofBatch0135 ProofBatch0061 ProofBatch0025 ProofBatch0101 ProofBatch0078 ProofBatch0055 ProofBatch0076 ProofBatch0040 ProofBatch0073 ProofBatch0032 ProofBatch0124 ProofBatch0118 ProofBatch0069 ProofBatch0074 ProofBatch0085 ProofBatch0107 ProofBatch0096 ProofBatch0062 ProofBatch0056 ProofBatch0072 ProofBatch0071 ProofBatch0049 ProofBatch0038 ProofBatch0046 ProofBatch0037 ProofBatch0050 ProofBatch0052 ProofBatch0051 ProofBatch0098 ProofBatch0130 ProofBatch0102 ProofBatch0064 ProofBatch0060 ProofBatch0008 ProofBatch0070 ProofBatch0128 ProofBatch0075 ProofBatch0112 ProofBatch0125 ProofBatch0145 ProofBatch0131 ProofBatch0108 ProofBatch0114 ProofBatch0111 ProofBatch0117 ProofBatch0136 ProofBatch0149 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0109 ProofBatch0103 ProofBatch0094 ProofBatch0104 ProofBatch0134.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia List ZArith Relations.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.

Module QdUO.
Import Base Classical.
Import words alignment.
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
Import Parameters SourceSemantics.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7.
Import extra.
Import QaD QcH Qit QdY Q2U.
Import ast.
Import asm.
Import panLang.
Import lemmas.
Definition nonce_step:prog 64:= (Seq(Assign Local(strlit "nonce") (Op Or[(panLang.Shift Lsl(Var Local(strlit "nonce")) (panLang.Const(n2w 8))); (LoadByte(Op Add[(RField 1(Var Local(strlit "f0"))); (Var Local(strlit "i"))]))])) (Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))).
Definition Yl6N:prog 64:= (Dec(strlit "pos")One(Op Sub[(Op Sub[(RField 2(Var Local(strlit "f1"))); (panLang.Const(n2w 1))]); (Var Local(strlit "i"))]) (Dec(strlit "lp")One(Op Add[(Var Local(strlit "acct_out")); (panLang.Const(n2w 8)); (Panop Mul[(panLang.Shift Lsr(Var Local(strlit "pos")) (panLang.Const(n2w 3))); (panLang.Const(n2w 8))])]) (Seq(Store(Var Local(strlit "lp")) (Op Or[(panLang.Load One(Var Local(strlit "lp"))); (panLang.Shift Lsl(LoadByte(Op Add[(RField 1(Var Local(strlit "f1"))); (Var Local(strlit "i"))])) (Panop Mul[(Op And[(Var Local(strlit "pos")); (panLang.Const(n2w 7))]); (panLang.Const(n2w 8))]))])) (Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition Yl6O f:exp 64:=RField 1(Var Local(strlit f)).
Definition Yl6P f:exp 64:=Op Add[Yl6O f;Var Local(strlit "i")].
Definition Yl6Q {F} f(s:state 64 F):=match eval s(Yl6P f)with Some(Val(Word w))=>Ywk w 1|_=>0 end.
Lemma Yl6R {F} f(s:state 64 F):Yl6Q f s<=heapEnd-sourceBase.
Proof. unfold Yl6Q;destruct(eval s _)as[[[w]| |]|];try lia;unfold Ywk;lia. Qed.
Lemma Yl6S {F} f(s:state 64 F)v:mapped s ->eval s(LoadByte(Yl6P f))=Some v ->
exists w,eval s(Yl6P f)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros(_&M);cbn[eval];destruct(eval s(Yl6P f))as[[[w]| |]|];try discriminate.
unfold mem_load_byte;destruct(memory s(byte_align w));destruct(classical_dec _)as[D|];try discriminate.
intros _;exists w;split;[reflexivity|apply Ya23;now rewrite<-M].
Qed.
Lemma Yl6T {F} f p(s t:state 64 F)v:keeps_local(strlit f)p=true ->
nested_stride(strlit "i")p=Some 1 ->mapped s ->evaluate(p,s)=(None,t) ->
eval s(LoadByte(Yl6P f))=Some v ->Yl6Q f t<Yl6Q f s.
Proof.
intros K S M Run Hit;destruct(Yl6S f s v M Hit)as(w&A&B).
pose proof(YeG(strlit f)(p,s)K None t Run(or_introl eq_refl))as L;cbn[snd]in L.
assert(E:eval t(Yl6O f)=eval s(Yl6O f))by(cbn[Yl6O eval];rewrite L;reflexivity).
unfold Yl6Q;rewrite A;cbn[Yl6P eval extra.OPT_MMAP]in A|-*;rewrite E.
destruct(eval s(Yl6O f))as[[[b]| |]|],(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:J;try discriminate A.
pose proof(YhS _ _ _ S s i J)as Inc;rewrite Run in Inc;change(Ya t(strlit "i")(i+n2w 1)%w)in Inc;rewrite Inc.
change(Some(ValWord(b+(i+n2w 0))%w)=Some(ValWord w))in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
change(Ywk(b+(i+n2w 1+n2w 0))%w 1<Ywk(b+i)%w 1).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;apply Ya24;[lia|exact B].
Qed.
Lemma hit_or {F}(s:state 64 F)e addr v:eval s(Op Or[e;addr])=Some v ->
exists w,eval s addr=Some w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e),(eval s addr);try discriminate;eauto.
Qed.
Lemma Yl6U {F}(s:state 64 F)e addr amount v:eval s(Op Or[e;panLang.Shift Lsl addr amount])=Some v ->
exists w,eval s addr=Some w.
Proof.
intro A;destruct(hit_or _ _ _ _ A)as(u&U).
cbn[eval]in U;destruct(eval s addr)as[[[a]| |]|];try discriminate;eauto.
Qed.
Lemma Yl6V {F}(s t:state 64 F)p q:evaluate(Seq p q,s)=(None,t) ->exists u,evaluate(p,s)=(None,u).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u];[discriminate|eauto]. Qed.
Lemma Yl6W {F}(s t:state 64 F):mapped s ->evaluate(nonce_step,s)=(None,t) ->
Yl6Q "f0" t<Yl6Q "f0" s.
Proof.
intros M Run;destruct(Yl6V _ _ _ _ Run)as(u&U).
destruct(YcX _ _ _ _ U)as(v&A&_).
destruct(hit_or _ _ _ _ A)as(w&Hit).
exact(Yl6T "f0" nonce_step s t w eq_refl eq_refl M Run Hit).
Qed.
Lemma Yl6X {F}(s t:state 64 F):mapped s ->evaluate(Yl6N,s)=(None,t) ->
Yl6Q "f1" t<Yl6Q "f1" s.
Proof.
intros M Run;destruct(YdU _ _ _ _ _ _ Run)as(x&u&_&U&_).
destruct(YdU _ _ _ _ _ _ U)as(y&z&_&Z&_).
destruct(Yl6V _ _ _ _ Z)as(w&W).
destruct(YtD _ _ _ _ W)as(v&A).
destruct(Yl6U _ _ _ _ _ A)as(a&Hit).
refine(Yl6T "f1" Yl6N s t a eq_refl eq_refl M Run _).
change(eval(set_var(strlit "lp")y(set_var(strlit "pos")x s))(LoadByte(Yl6P "f1"))=Some a)in Hit.
cbn[Yl6P Yl6O set_var set_locals eval extra.OPT_MMAP locals]in Hit|-*;rewrite !FLOOKUP_UPDATE in Hit;exact Hit.
Qed.
Definition Yl6Y:N:=(heapEnd-sourceBase+1)*200.
Lemma Yl6Z {F} f g p:
(forall s t:state 64 F,mapped s ->evaluate(p,s)=(None,t) ->Yl6Q f t<Yl6Q f s) ->
body_without_continue p=true ->@Ycm F YI p 150 ->YI(While g p)<=50 ->
@Ycm F YI(While g p) (YI(While g p)+Yl6Y).
Proof.
intros D No Cost G s r t k M Run Nt Work.
eapply N.le_trans with(m:=YI(While g p)+(YI(While g p)+150)*(Yl6Q f s+1)).
2:{ unfold Yl6Y;pose proof(Yl6R f s);nia. }
refine(Ynt YI g p(fun u n=>mapped u/\ n=Yl6Q f u+1)150 _ _ _ _ _(conj M eq_refl)Run Nt _ Work).
intros z n v res u(Map& ->)_ _ _ B Good;split.
- intros j J;exact(Cost(dec_clock z)res u j Map B Good J).
- destruct res as[x|];[destruct x;try lia;exfalso;exact(YaHv _ No _ _ B)|].
exists(Yl6Q f u+1);split;[apply N.add_lt_mono_r;exact(D(dec_clock z)u Map B)|split;[exact(YQ _ _ _ _ B Map)|reflexivity]].
Qed.
End QdUO.

Module QNj.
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
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7 Qld QdLE QJ0 QdUO.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some Yl6Y.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaX capped_prices)leaf_body.
Definition leaf_cost:N:=1019722584046842.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=Yl6N) ->@Ycm F YI p 150.
Proof.
intros D.
assert(Q:exists n,YdJ(YaX capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(Ye6 _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Ycm F YI leaf_body leaf_cost.
Proof.
refine(YBe _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply Yl6Z with(p:=nonce_step);[exact Yl6W|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply Yl6Z with(p:=Yl6N);[exact Yl6X|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QNj.

Module QMZ.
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
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB.
Definition account_args:=match FLOOKUP Yi(strlit "decode_account_from_leaf")with Some(ps,_)=>ps|None=>[]end.
Lemma account_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some(account_args,(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition account_seed:=(strlit "decode_account_from_leaf",leaf_cost)::root_layers.
Definition price_of m p:=match Ymv(over m)2(Yh p)with Some k=>k|None=>0 end.
Definition optional_cost:=Eval vm_compute in price_of account_seed guestFn_ws_get_account_optional.
Definition root_cost:=Eval vm_compute in price_of((strlit "ws_get_account_optional",optional_cost)::account_seed)guestFn_ws_storage_root_of.
Definition account_layers:=[(strlit "ws_storage_root_of",root_cost);(strlit "ws_get_account_optional",optional_cost)].
Definition refreshed:=account_layers++account_seed.
Lemma account_prices_ok:Y2C refreshed.
Proof.
apply YkXu;[|vm_compute;reflexivity].
refine(YNg _ _ _ _ _ _ root_layers_covered account_decl _).
refine(YbZ _ _ _ Yc3);intros input ctxt s0 k _;apply Yfi;exact account_price.
Qed.
Definition Yl6a:N:=Eval vm_compute in match Yl6G table_limit QMl.set_price(over refreshed)YUh with Some n=>n|None=>0 end.

Lemma Yl6b:Yl6G table_limit QMl.set_price(over refreshed)YUh=Some Yl6a/\dead_cost replay<=Yl6a.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Yl6G QMl.set_price over YUh Yl6a refreshed.
Theorem Yl6c:phase_ok StateRoot Yl6a.
Proof.
refine(YbZ _ _ _(YaA _ _ Ykp5(YaA _ _ account_prices_ok(YaA _ _ YkeO(funded_mpt _ Yl6H))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)(proj2 Yl6b)).
- refine(funded_root_paid replay en table_limit QMl.set_price YUh(over refreshed)_(Counts en At _)_ _ _ _(proj1 Yl6b)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(Yn _ _ _ _ _ _ At As)).
Qed.
End QMZ.

Module QdUP.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIV QyL Qnh Qlh Qij QcJ4 QcJ9 QdOd QdPE QdPH QdR2 QdPD QdRF QdRG QdRJ QdRj QdS6 QBZ QUS Qq1 QaX QJ QeM QeO Qfm QiJ.
Open Scope N_scope.

Import Qzl QdS7 QdSG QdSN QdST Qzq QdTD QZx Q2k QdTi QL5 QdUD QdNd QdNY QdNc QdOc QdUE QMR QdUN QMZ.
Definition Yl6d:=replaced Yl6L StateRoot Yl6a.
Lemma Yl6e:YJp Yl6d.
Proof. exact(YCN _ _ _ Yl6M Yl6c). Qed.
Definition account_quote:=QcJ4.clock_quote(Yhx1(Yhuq Yl6d)).
Definition account_bound:N:=8447091741329670431835062828708188421.
Example account_checked:account_quote=account_bound.
Proof. vm_compute;reflexivity. Qed.
End QdUP.

Module QNX.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QkJ Qul.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Import QxB QdLB.
Lemma Yc5J(p c:word 64):YBV(p+c)%w ->w2n c<=Ypl(w2n p)0(w2n c) ->
w2n c+1<=Ypl(w2n p)0(w2n c+1).
Proof.
intros M Bound;pose proof(YkRP p c M);pose proof(YkRN(w2n p)0(w2n c)(w2n c+1)ltac:(lia)ltac:(lia));lia.
Qed.
Definition Yl6f:N:=1000+200*Yi7.
Theorem Yl6g F:@Ycm F YI(Yh guestFn_u256_from_be)Yl6f.
Proof.
refine(Ytw F[(strlit "bswap64",Ygo 200)]40 _[strlit "p";strlit "n"]_ _ _).
{ apply specs_cons;[exact(YkRy F)|apply specs_nil]. }
intros vs w Sh;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?];[destruct b as[[n]|?|? ?]| |].
all:unfold guestFn_u256_from_be;walk;unfold Yl6f in*;try solve[unfold after;lia].
all:apply(Yfk(fun l _ a=>exists c x3 x2 x1 x0:word 64,l=[(strlit "i",ValWord c);(strlit "l3",ValWord x3);(strlit "l2",ValWord x2);(strlit "l1",ValWord x1);(strlit "l0",ValWord x0);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=Ypl(w2n p)0(w2n c) /\a<=100+200*w2n c));
[eexists _,_,_,_,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia]|].
all:intros l w2 a(c&x3&x2&x1&x0& -> &Le&Co);pose proof(YkRM(w2n p)(w2n c)(Ymu p)(N.lt_le_incl _ _(Ymu c)));reduce;split;[unfold after;lia|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ymu n);lia))).
all:walk;try solve[unfold after;lia].
all:assert(New:w2n c+1<=Ypl(w2n p)0(w2n c+1))by(apply Yc5J;assumption).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;unfold after;lia].
Qed.
End QNX.

Module QL7.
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
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX.
Definition limb_args:=match FLOOKUP Yi(strlit "u256_from_be")with Some(ps,_)=>ps|None=>[]end.
Lemma Yl6h:FLOOKUP Yi(strlit "u256_from_be")=Some(limb_args,(Yh guestFn_u256_from_be,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition Yl6i:=(strlit "u256_from_be",Yl6f)::refreshed.
Lemma Yl6j:Y2C Yl6i.
Proof.
refine(YNg _ _ _ _ _ _ account_prices_ok Yl6h _).
refine(YbZ _ _ _ Yc3);intros input ctxt s0 k _;apply Yfi;apply Yl6g.
Qed.
Definition Yl6k:=List.map strlit["ws_storage_trie";"ws_get_storage";"stor_lookup";"record_pre_state_read";"get_pre_tx_storage";"idx_start_storage"].
Definition ws_prices:=paid_table(over Yl6i)funded_prices Yl6k.
Definition ws_layers:=[(strlit "idx_start_storage",5779068574797671);(strlit "get_pre_tx_storage",5710870954529063);
(strlit "record_pre_state_read",51638118288557);(strlit "stor_lookup",2511725354439);
(strlit "ws_get_storage",5656721110886042);(strlit "ws_storage_trie",2835519209103653)]++funded_prices.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>
Yeh witness_rate QG.entry_call(set_clock k s0) (Ycq ws_layers)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yl6j funded_environment)).
intros input ctxt s0 k(E&R).
exact(Ykgl witness_rate _ _ _ Yl6k E _ _ R ws_checked).
Qed.
End QL7.

Module QOp.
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
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX Qfp QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdNc QdLD.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over Yl6i)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>
Yeh witness_rate QG.entry_call(set_clock k s0) (Ycq hot_layers)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yl6j ws_environment)).
intros input ctxt s0 k(E&R).
refine(Ykgl witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply YHV;[exact R|].
intros ps p sh L;rewrite QdLD.alloc_lookup in L;injection L as _<- _;apply QdNc.alloc_paid.
Qed.

Lemma hot_prices_checked:
Ycq hot_layers(strlit "op_sstore")=Some 13661053299522928/\
Ycq hot_layers(strlit "op_sload")=Some 5844696147918335.
Proof. vm_compute;split;reflexivity. Qed.
End QOp.

Module QQp.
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

Import Qpb QtV QxZ.
Definition hot_rows:list Ydu:=[(strlit "op_sstore",([],13661053299522928));(strlit "op_sload",([],5844696147918335))].

Import Qfp QsZ.
Local Abbreviation dispatch:=(Yh guestFn_op_dispatch).
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 witness_rate root start p n ->
Yb7 round_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=round_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
List.Forall(YdY round_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition dispatch_price:N:=5618953139587921605401.
Lemma Yl6l:
walk round_rate(known(Ydo Yie)sharp_rows)Yg4 hot_rows 200[]dispatch=Some dispatch_price.
Proof. vm_cast_no_check(eq_refl(Some dispatch_price)). Qed.
Local Opaque walk known Ydo Yg4.
Theorem dispatch_paid {F} root(start:state 64 F):
List.Forall(YbV root start)Yie ->
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
Yb7 round_rate root start dispatch dispatch_price.
Proof.
intros G E s Site M H.
refine(walk_ok round_rate _ Yg4 _ root start(Ylj root start _ G)
(YmB root start) (hot_valid root start E)200%nat dispatch[]_ s Yl6l Site M H _).
intros x a v D;discriminate D.
Qed.
End QQp.

Module Q2E.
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

Import Qpb QtV QxZ Qfp QsZ QQp.





Local Opaque paid_quote YaX Ydo.
End Q2E.

Module QEK.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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

Import Qpb QtV QxZ Qfp QsZ QQp.


Import QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM.
Lemma Yl6m {F} r(s t:state 64 F)k:
Ya s(strlit "done")(n2w 0) ->evaluate(Ybv,s)=(r,t) ->
source_work YI Ybv s=Some k ->r=None/\ t=s/\ k=5.
Proof.
intros D E W;cbv[Ybv YV Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 0)))by
(cbn[eval];rewrite D;reflexivity);rewrite Off in E,W end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[reflexivity|];split;[reflexivity|injection W as<-;reflexivity].
Qed.

Lemma Yl6n {F} (s u:state 64 F)j:panSem.code s=Yi ->
evaluate(YfU,Ya5 s)=(None,u) ->
source_work YI YfU(Ya5 s)=Some j ->
j<=28 \/Ya u(strlit "done")(n2w 0).
Proof.
intros C Select J.
destruct(YahL _ _ _ Select J)as[(_&_&L)|(pc&y&n&Pc&Call&N& -> & ->)];[left;lia|right].
assert(D:Ya y(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)y n C Call N).
unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcQ,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.

Lemma Yl6o {F} C(s:state 64 F)a b n:
panSem.code s=Yi ->mapped s ->has_heap s ->a+5<=n ->28+b<=n ->
Yfx C(Ya5 s)YfU a ->
(forall u,evaluate(YfU,Ya5 s)=(None,u) ->has_heap u ->Yfx C u Ybv b) ->
Yfx C(Ya5 s) (Seq YfU Ybv) (1+n).
Proof.
intros Code M H A B P Q r t k E Nt W.
rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YfU,Ya5 s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI YfU(Ya5 s))as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ L Nt J)as(X&Y);injection W as<-.
split;[change(1+j+owed C(Some z)u<=1+n+C*room(Ya5 s));lia|exact Y].
- destruct(YaN YI Ybv u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+n+C*room(Ya5 s))|exact Y2].
destruct(Yl6n s u j Code L J)as[Small|Off].
+assert(Fl:floor_ok YfU=true)by(vm_compute;reflexivity).
pose proof(N.mul_le_mono_l _ _ C(proj1(YhK _(Ya5 s)u None Fl M H L eq_refl)));lia.
+destruct(Yl6m r u t h Off E Hw)as(-> & -> & ->);cbn[owed resumes];lia.
Qed.

Definition select_quote:=paid_quote(YaX(Ydo Yie)) [(dispatch_name,dispatch_price)]YfU.
Definition select_flat:N:=5618953139587921605532.
Local Transparent Yi guestAst.
Lemma select_computed:select_quote=Some select_flat.
Proof. vm_cast_no_check(eq_refl(Some select_flat)). Qed.


Local Opaque normal_quote_using Ydo YaX Ybv.
End QEK.

Module Q6p.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q1N QEK Qld.
Theorem hot_frames_from rate cheap dear:139+storage_cheap<=cheap ->139+YVN<=cheap ->
covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)rate cheap) ->YFT rate YV dear ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
Yb7 rate Yal sys(Yh guestFn_run_frames) (ledger_total 98 cheap dear YE7(YE7+98))).
Proof.
intros Cs Cc Split Dear.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Split)(YaA _ _(YaA _ _ Dear Ykzr)
(YaA _ _ Yc3(YkjQ _ 3(YaA _ _ Yc3 YfK)))))).
intros input ctxt s0 k((D&Rounds) & (Row&Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold Yf2 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YkkC 98 cheap dear rate ltac:(lia)_ _
(YlA rate _ _ Yal sys YV dear Top Row)_ _ _(fun h=>Fund sys h Top)).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;exact(YklC input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc s u n p j(Yn _ _ _ _ _ _ Top R)).
- intros s t q Me G;exact(YkkD s t q Me G).
Qed.






 
End Q6p.

Module QdUQ.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qd3b Qd3f Qb9x Q9f Qll Qck Qax Qci QaT QjD QaP QaK Q9K Qab QaG Qag QaO Qaq Qaf Qap QQ QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel Qa2 QDz QdZ Qpt QY Qao QT QU QbQy QAA QaF Qac QJ Qb6 QmE QMf.

Import QOe QjB Qm0 Qpe QpO Qak QN Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qxc Qpj QlB Qix QdND QdNE Q21 Qf0 Qcy QbP QkG QfN Qzg Qdg Qet QcO Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB Qai QbC QaX QbY Qcm.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QdNH.
Definition Yl6p(u:T):Prop:=exists parent child tab hp,
YF u parent/\Ya u(strlit "child")child/\YiX u parent(YklT parent child tab) /\
Yo u hp/\w2n hp<=w2n Yz/\YH parent/\YH child/\w2n child+280<=w2n parent/\
scratchStart<=w2n tab/\w2n tab+88<=w2n child.
Theorem Yl6q input ctxt s0 k(fin u:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start 1 ->YjRU start 0 ->Yf47 start 0 ->
YD QG.entry_call start(0+1) ->YC QG.entry_call start(0+1) ->
Yklm start ->Ykln start ->
reached QG.entry_call start Qcx.finish_body fin ->2<=clock fin ->reached Qcx.finish_body fin Ydd u ->
Yl6p u.
Proof.
intros D start Heads Facts Clean U P Live Stop Fin Fclk Vu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdEQ start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(Yn _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(YeQ pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YV(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(YaE _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yz<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(YiEZ input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ye0J _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ye04 _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YnR head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj1L input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YXZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yz)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcD _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YXZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yz)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg8u pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaK pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(Full _ _ _ Chain)as((l& (_& (PackC&Tail&_) &_)) &_).
pose proof(Tail parent prev(or_introl eq_refl))as PackP.
destruct PackC as(tab&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&Rord&_).
destruct(Yklc pre child tab keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&P24&Small).
assert(Tabs:scratchStart<=w2n tab/\w2n tab+88<=w2n child)by(destruct Order as(O1&O2&O3&O4&O5);lia).
destruct Tabs as(T0&T1).
assert(RecTab:w2n rec<=w2n tab)by(destruct Order as(O1&O2&O3&O4&O5);lia).
pose proof(YklU pre parent prev child tab PackP Fp Fc Gp0 T0 T1)as OwnP.
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yz)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QJR.Yik9 fin u _(proj1 Mf)Vu(proj1 QJR.YikA))as Lu.
destruct(Yklj fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 _)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memory 64 _)Fsn)as Msn;change(memory sn=memory fin)in Msn.
pose proof(Yac _ _ _ _ Psn)as Stage.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mrs.
destruct(YgOh input ctxt s0 k 1 fin child D Heads Fin ltac:(lia)ActF)as(Rows&Data).
pose proof(YTm fin sn child(f_equal(@memory _ _)Fsn)(f_equal(@memaddrs _ _)Fsn)(f_equal(@be _ _)Fsn)Rows)as Seed.
assert(FlagS:Yj sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kd=n2w 2))as[Two|Other];[|rewrite<-(Skip Other);unfold Yj in Flag|-*;rewrite<-Mu;exact Flag].
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso].
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yj1A fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
apply NZ;unfold Yj in NZ,Flag|-*;rewrite Mu in Flag.
rewrite(proj2(YgOi fin sn m child Mrs Fsn Kn Ks NZ Seed Data Pre)(child+n2w 160)%w)in Flag;[exact Flag|].
change(w2n Yz)with scratchStart;rewrite Yq by lia;lia. }
destruct(YdEi _ site Ci Route)as(mid&ep&_&Mid&Epi&End).
assert(Same:Yl fin=Yl pre).
{ change(Yl mid=Yl pre)in Mid;rewrite Fs,End,<-Mid;apply(Yhzy mid ep child).
- change(code(Yl mid)=Yi);rewrite Mid;exact Ci.
- unfold YF;rewrite(f_equal(@globals 64 _)Mid:globals mid=globals pre);exact Ev.
- unfold Yj in FlagS|-*;rewrite(f_equal(@memory 64 _)Mid:memory mid=memory pre),<-Hi,<-Msn;[exact FlagS|].
change(w2n Yz)with scratchStart;rewrite Yq by lia;lia.
- exact Epi. }
pose proof(f_equal(@memory 64 _)Same)as Mfp;change(memory fin=memory pre)in Mfp.
pose proof(f_equal(@globals 64 _)Same)as Gfp;change(globals fin=globals pre)in Gfp.
 
assert(Keep:(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory m a=memory pre a) /\memory m(child+n2w 136)%w=memory pre(child+n2w 136)%w).
{ destruct(classic(kd=n2w 2))as[Two|Other].
2:{ rewrite(Skip Other),Msn,Mfp;split;reflexivity. }
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yj1A fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
rewrite<-Mfp,<-Msn;split.
- exact(proj1(proj2(Clean fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)))).
- exact(YklR input ctxt s0 k 0 136 eq_refl D U P Facts fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)). }
destruct Keep as(Keep&Keep136).
destruct(YiIn fin sn m Mf Fsn Pre)as(_&Grow).
assert(Alloc:YaJ sourceBase(globals u)).
{ apply(Yj18 m u v ww _ Eq),Grow;rewrite Gfp;destruct Ready as(ks&ns&od&pos&next&rt&tg&c&_&_&_&_&_&_&_&_&_&_&_&_&_&A&_);exact A. }
destruct Alloc as(hp&Ptr&_&Lim).
pose proof Fp as(_&FpHi&_);change(w2n parent+280<=2965299200)in FpHi.
assert(OwnU:YiX u parent(YklT parent child tab)).
{ apply(Yklk pre u parent _);[| |exact FpHi|exact OwnP].
- intros a A0 A1(lg&Lg&La);rewrite Mu;apply Keep;[|right];
destruct PackP as(tp&kp&np&op&cp&zp&dp&_&_&Op&_&Gpp&Low&_);pose proof(Low lg Lg);destruct Op as(Q1&Q2&Q3&Q4&Q5);lia.
- unfold Yj;rewrite Mu;apply Keep;rewrite Yq by lia;lia. }
assert(Space:w2n child+280<=w2n parent)by lia.
exists parent,child,tab,hp;exact(conj ActU(conj Kid(conj OwnU(conj Ptr(conj Lim(conj Fp(conj Fc(conj Space(conj T0 T1))))))))).
Qed.
End QdUQ.

Module QdUR.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF QQ Qad Qae Qgv Qbc Qo0 QZ Qay Qf0 Qaw QaD QNL QaO.

Import Qat QaE Qc7 Quy QwI QD1.


Definition append_tail:=match Yh guestFn_log_append with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yl6r {F}(s t:state 64 F)l data n cap rv k:
mapped s ->Ya s(strlit "l")l ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_lst_push)s=Some k ->k<=100.
Proof.
intros M List Data N Cap Room Run Work.
destruct(YaaJ _ _ _ _ _ _ _ _ Run Work)as(v&z&j&Read&B&W& ->).
pose proof(YsZ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(YaaJ _ _ _ _ _ _ _ _ B W)as(v&last&h&ReadCap&SeqRun&SeqWork& ->).
pose proof(YsZ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Bind:Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Ne&Ce).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
rewrite Ybb in SeqWork;cbn[work_layer]in SeqWork.
rewrite evaluate_eqn in SeqWork;cbn[evaluate_body eval]in SeqWork;rewrite Ne,Ce in SeqWork;cbn[ValWord word_cmp]in SeqWork;rewrite Low in SeqWork;cbn iota in SeqWork.
rewrite(evaluate_eqn panLang.Skip)in SeqWork;cbn[evaluate_body]in SeqWork.
cbn[eval ValWord word_cmp negb]in SeqWork;rewrite ?Ne,?Ce in SeqWork;cbn[eval ValWord word_cmp]in SeqWork;rewrite ?Low in SeqWork.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in SeqWork.
cbn[negb]in SeqWork.
repeat match type of SeqWork with context[evaluate ?x]=>destruct(evaluate x)as[[?|]?]end;
vm_compute in SeqWork;injection SeqWork as<-;vm_compute;discriminate.
Qed.
Import Qaa QJ.
Lemma Yl6s {F}(s t:state 64 F)ev l data count cap rv k:
mapped s ->Ya s(strlit "e")ev ->Yj s ev 88=panSem.Word l ->
Yfa s l data count cap ->count<cap ->cap<dimword 64 ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_log_append)s=Some k ->k<=128.
Proof.
intros M E List(Base&N&C)Fit Size Run W.
destruct(YaZE _ _ _ _ _ _ _ _ _ Run W)as(args&b&ls&sh&slot&z&last&j&h&Args&Look&Call&Work&Body&Hw& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsZ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return slot),z))in Call.

assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
pose proof(Yl6r(YLy s l)z l data(n2w count)(n2w cap)slot j M eq_refl Base N C Lt Call Work)as J.
assert(Q:YaEF YI 3 append_tail=Some 6)by(vm_compute;reflexivity).
pose proof(YQ _ _ _ _ Call(M:mapped(YLy s l)))as Mz.
pose proof(YZa YI 3 append_tail 6 Q(set_var(strlit "slot")slot(set_locals(locals s)z))h(proj1 Mz)Hw)as H.
change(YI(Yh guestFn_log_append)+ (j+h)<=128).
assert(D:YI(Yh guestFn_log_append)<=20)by(vm_compute;discriminate).
lia.
Qed.
End QdUR.

Module QdUS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QlN QaAE Qgr QS6 QgD QcN Qas Qbt QzR Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qnw QSK QzW QeP Qg6 QM8 QiM Qoh Qbb Qcl QeI Q1c QaI Qfv QgL QajE Qbz Qajo QacB QakG QdH Qbj QdB Qbp Qn5 QaF Qd5 QaO Qaq QcF Qbd Qkk QakJ QayX QayY QB1 QhE Qb8 QAs Qrj Q7p Qcg Qap QayZ QRG Qb9 QhR QRh QRK Qb9f Qb9g QLD Q93 QaMb Qm0 QbM Q87 Qae QLI Qb9h Qf0 QNL Qsx.

Import Qy0 QdUR QEA QbS Qat QaE.
Open Scope N_scope.
Definition Yl6t:N:=3825909825795.
Definition Yl6u cap:=64-N.log2 cap.
Definition Yl6v {F}(s:state 64 F)parent:=
match Yj s parent 88 with
|panSem.Word l=>match Yj s l 16 with
|panSem.Word c=>Yl6u(w2n c)*Yl6t
end
end.
Lemma Yl6w {F}(s t:state 64 F)r k:
mapped s ->evaluate(Yh guestFn_log_append,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_log_append)s=Some k ->k<=Yl6t.
Proof.
refine(YkVH F(strlit "log_append") [(strlit "e",One);(strlit "log",One)] (Yh guestFn_log_append)One Yl6t _ _ s r t k);vm_compute;reflexivity.
Qed.
Theorem Yl6x {F}(s t:state 64 F)parent entry cursor rv(P:footprint)k:
mapped s ->YH parent ->Yo s cursor ->w2n cursor<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
YiX s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_log_append)s=Some k ->
YiX t parent P/\k+Yl6v t parent<=128+Yl6v s parent.
Proof.
intros M Fr H Hi Band PubP Own E Log Run W.
destruct(Yf8Q s t parent entry cursor rv P M Fr H Hi Band PubP Own E Log Run)as(Post&Keep).
split;[exact Post|].
destruct Own as(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep).
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf8P s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
assert(PubT:Yj t parent 88=panSem.Word l)by(unfold Yj;rewrite Keep by exact PubP;exact Pub).
unfold Yl6v;rewrite Pub,PubT,(proj2(proj2 Words)),(proj2(proj2 Header)).
destruct(count<?cap)eqn:Spare;rewrite !w2n_n2w,!N.mod_small by lia.
- apply N.ltb_lt in Spare;pose proof(Yl6s s t parent l data count cap rv k M E Pub Words Spare ltac:(lia)Run W);lia.
- pose proof(Yl6w _ _ _ _ M Run ltac:(discriminate)W).
assert(B:N.log2 cap<64)by(apply N.log2_lt_pow2;[lia|change(2^64)with(dimword 64);lia]).
unfold Yl6u;rewrite N.log2_double by lia;nia.
Qed.
End QdUS.

Module QdUT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QlN QaAE Qgr QS6 QgD QcN Qas Qbt QzR Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qnw QSK QzW QeP Qg6 QM8 QiM Qoh Qbb Qcl QeI Q1c QaI Qfv QgL QajE Qbz Qajo QacB QakG QdH Qbj QdB Qbp Qn5 QaF Qd5 QaO Qaq QcF Qbd Qkk QakJ QayX QayY QB1 QhE Qb8 QAs Qrj Q7p Qcg Qap QayZ QRG Qb9 QhR QRh QRK Qb9f Qb9g QLD Q93 QaMb Qm0 QbM Q87 Qae QLI Qb9h Qf0 QNL Qsx.
Import Qy0 Qb9i Qll Qbw Qds Qbq QDT Qag QaU Qwe Qkw QqE QaMU Qah Qce ProtectedGlobal Qaa.

Import QYC QdUS QaX QmG Qiu QdZ QaE Qat Qc7.
Open Scope N_scope.
Theorem Yl6y {F}(start x t:state 64 F)parent hp(P:footprint)k:
mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached Ydd start YWg x ->YiX x parent P ->
evaluate(YWg,x)=(None,t) ->source_work YI YWg x=Some k ->
YiX t parent P/\k+Yl6v t parent<=150+Yl6v x parent.
Proof.
intros M Fr Ev Hp Limit Band Pub At Owned Run W.
destruct(YahQ _ _ _ _ _ Run W)as(y&i&h&Go&Iw&Step&Hw& ->).
destruct(YCu _ _ _ _ _ Go Iw)as(vs&body&ls&rt&rv&z&j&Args&Look&Body&Work& -> & ->).
lazymatch type of Go with evaluate(panLang.Call _ ?f ?args,x)=_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;exact(conj Args(conj Look(Yet9 _ _ _ _ _ Go))))end.
assert(Site:=reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Check:keeps_key(strlit "ev")YmA Ydd=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydd start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf8S start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).

destruct(Yl6x en z parent entry cursor rv P j Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body Work)as(Post&Price).
destruct(YHx _ _ _ _ Step)as(v&_& ->).
split;[exact Post|].
rewrite Ybb in Hw;cbn[work_layer]in Hw;injection Hw as<-.
change(1+(8+j)+4+Yl6v z parent<=150+Yl6v en parent).
lia.
Qed.
End QdUT.

Module QdUU.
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

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qab QhL Qdl Qa0t QxH QaP.

Import QcZ Qpt QQi QmO QdY QtG QbW QcK Qc9 QpD.

Import Qap QaF Qm0 Qad Qae Qll QdUT QdUS QdTb Qy0 QJ Qaa Qc0 QaMb QNL QaO.
Local Opaque YdJ.
Lemma Yl6z F:@Ycm F YI YWg 3825909825808.
Proof.
refine(@Ye6 F _ YaOX _ _ _).
change(fst Yaai=Some 3825909825808);rewrite checked_log_copy_prices;reflexivity.
Qed.
End QdUU.

Module QdUV.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import Qab QhL Qdl Qa0t QxH QaP.

Import QcZ Qpt QQi QmO QdY QtG QbW QcK Qc9 QpD.

Import Qap QaF Qm0 Qad Qae Qll QdUT QdUS QdTb Qy0 QJ Qaa Qc0 QaMb QNL QaO.

Import QZ9 QdUU QY.
Local Abbreviation i:=(strlit "i").
Local Abbreviation x:=(strlit "p").
Local Abbreviation b:=(@Var 64 Local x).
Local Abbreviation w:=(8%N).
Local Abbreviation body:=YWg.
Local Abbreviation g:=Yaah.
Definition Yl7A:=4+3825909825808+155*YHl 8+64*Yl6t.
Theorem credit_scan {F}(start s:state 64 F)parent hp(P:footprint):
mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached Ydd start YrR s ->YiX s parent P ->

Qc9.YbL s YrR Yl7A.
Proof.
intros M0 Fr Ev Hp Lim Band Pub Site Own r t n E Nt W.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Must:must i body=Some(x,b,w))by reflexivity.
assert(Fixed:framed x body=true)by reflexivity.
assert(Step:framed_stride i body=Some 1)by reflexivity.
assert(Pos:0<w)by lia.
assert(Small:w<=2^62)by(vm_compute;discriminate).
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ change((exists j,Ya s i j) \/eval s(Cmp Less(Var Local i) (Var Local(strlit "n")))=None);unfold Ya;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ unfold YrR in W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W;rewrite Q in W;injection W as<-;unfold Yl7A;change(YI(While g body))with 4;lia. }
set(near:=fun j:N=>Ykb8 b=Some x/\YkbC s b(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YHl w).
{ intros m All;destruct(All 0 ltac:(lia))as(_&a&A&_).
refine(record_room(a+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(_&a' &A' &N);rewrite A in A';injection A' as<-.
replace(a+j0*n2w w+n2w(j*w))%w with(a+(j0+n2w j)*n2w w)%w;[exact N|exact(YkXS a j0 j w)]. }

set(rank:=fun(st:state 64 F) (v:N)=>155*(YHl w-v)+Yl6v st parent).
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YHl w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)x=FLOOKUP(locals s)x/\reached Ydd start YrR st/\YiX st parent P/\m=rank st v).
assert(Init:inv s(rank s 0)).
{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|auto 8]]]. }
eapply N.le_trans;[refine(Yl5G YI g body inv 3825909825808 _ _ s r t Init E Nt n W)|].
2:{ assert(Max:Yl6v s parent<=64*Yl6t).
{ unfold Yl6v;destruct(Yj _ _ _)as[l];destruct(Yj _ _ _)as[c];apply N.mul_le_mono_r;unfold Yl6u;lia. }
unfold rank,Yl7A;change(YI(While g body))with 4;lia. }
intros st m z res u(v&Idx&Le&Done&Map&Dt&At&Owned& ->)Test NZ Fuel Run OK j J.
pose proof(Yl6z F(dec_clock st)res u j Map Run OK J)as Stop.
pose proof(Yary _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YkbK i _ body(dec_clock st)u x b w Map Idx Must Run)as[Bn N];split;[exact Bn|exact(YkbJ(dec_clock st)s b x _ w Bn Dt N)]. }
assert(Lt:v<YHl w)by(apply Enough;intros jj JJ;destruct(N.eq_dec jj v)as[->|D];[exact Rv|apply Done;lia]).

assert(Here:reached Ydd start body(dec_clock st))by
exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Test NZ ltac:(lia))).
destruct(Yl6y _ _ _ _ _ _ j M0 Fr Ev Hp Lim Band Pub Here Owned Run J)as(NextOwn&Pay).
change(Yl6v(dec_clock st)parent)with(Yl6v st parent)in Pay.
exists(rank u(v+1));split;[unfold rank;lia|split].
2:{ change(YI(While g body))with 4;unfold rank;lia. }
exists(v+1);split;[rewrite YkXT;exact Next|].
split;[lia|split;[intros j0' J0;destruct(N.eq_dec j0' v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YQ _ _ _ _ Run Map)|split].
- rewrite<-Dt;exact(Ybk _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ Test NZ ltac:(lia)Run(or_introl eq_refl)))|auto].
Qed.
Example scan_limit:Yl7A=249286797236702. Proof. vm_compute;reflexivity. Qed.
End QdUV.

Module QdUW.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qd3b Qd3f Qb9x Q9f Qll Qck Qax Qci QaT QjD QaP QaK Q9K Qab QaG Qag QaO Qaq Qaf Qap QQ QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel Qa2 QDz QdZ Qpt QY Qao QT QU QbQy QAA QaF Qac QJ Qb6 QmE QMf.

Import QOe QjB Qm0 Qpe QpO Qak QN Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qxc Qpj QlB Qix QdND QdNE Q21 Qf0 Qcy QbP QkG QfN Qzg Qdg Qet QcO Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB Qai QbC QaX QbY Qcm.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qd3T QdUQ QdUV QdNH.
Theorem Yl7B(u s:T):
mapped u ->Yl6p u ->reached Ydd u(Seq YrR YwM)s ->
Qc9.YbL s YrR Yl7A.
Proof.
intros Mp(parent&child&tab&hp&Ev&Kid&Own&Ptr&Lim&Fp&Fc&Below&T0&T1)As.
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YfSS u parent child Mp Ev Kid ltac:(lia)Fp s As)as Pre.
pose proof(Yf8X u s parent _ Fp Pre Own)as Owns.

refine(credit_scan _ _ parent hp(fun a=>a=(parent+n2w 88)%w)Mp Fp Ev Ptr Lim _ eq_refl(reached_child _ _ _ _ _ _ As(seq_left_run _ _ _))_).
- intros a ->;right;rewrite Yq by lia;lia.
- exact(YjQY _ _ _ _(fun a Read=>or_introl Read)Owns).
Qed.
End QdUW.

Module QdUX.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qll QCP.
Local Abbreviation merge_site:=(Seq YrR YwM).
Local Definition log_site(p:prog 64):bool:=match p with
|Seq(While _(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "log_append")
|_=>false end.
Local Abbreviation in_round:=ProofBatch0156.QCP.in_round.
Local Abbreviation merge_call:=ProofBatch0156.QCP.merge_call.
Example log_routes:
forallb(Ywg[strlit "incorporate_child_on_success"]log_site in_round)(functions guestAst)=true/\
excludes_site log_site in_round YV=true/\
forallb(Ywg[strlit "finish_child"]merge_call in_round)(functions guestAst)=true/\
excludes_site merge_call in_round YV=true/\
YeZ merge_call Qcx.finish_body=List.repeat Ydd 4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem Yl7C {F}(s en:state 64 F):code s=Yi ->reached YV s merge_site en ->
exists fin u,reached YV s Qcx.finish_body fin/\reached Qcx.finish_body fin Ydd u/\
reached Ydd u merge_site en.
Proof.
intros C At;destruct log_routes as(R1&R2&R3&R4&Sites).
destruct(YtY _ _ _ R1 YV s _ en C R2 At eq_refl)as(f&c&x&args&b&ls&rt&Nm&Ac&Here&Enter&In).
apply one_name in Nm;subst f.
assert(Mc:merge_call c=true).
{ destruct c;cbn[YN]in Here;try contradiction;destruct Here as[->_];apply bool_decide_spec;reflexivity. }
destruct(YtY _ _ _ R3 YV s _ x C R4 Ac Mc)as(f&c2&x2&args2&b2&ls2&rt2&Nm2&Ac2&Here2&Enter2&In2).
apply one_name in Nm2;subst f.
assert(Fn2:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcx.finish_body,One)))by(vm_compute;reflexivity).
pose proof Enter2 as(vs2&_&Look2&_).
pose proof(Yai x2 _ _ _ _ _ _ _ _(YP _ _ C _ _ Ac2)Fn2 Look2)as ->.
assert(Afin:reached YV s Qcx.finish_body(set_locals ls2(dec_clock x2))).
{ eapply reached_child;[exact Ac2|].
destruct c2;cbn[YN]in Here2;try contradiction;destruct Here2 as[-> ->];[eapply called_run|eapply bound_run];exact Enter2. }
pose proof(Yc5 merge_call _ _ _ _(YP _ _ C _ _ Afin)In2 Mc)as Found.
rewrite Sites in Found.
assert(Ec:c=Ydd)by exact(List.repeat_spec _ _ _ Found);subst c.
exists(set_locals ls2(dec_clock x2)),x;split;[exact Afin|split;[exact In2|]].
eapply Yn;[|exact In].
eapply reached_child;[apply reached_root|].
destruct Here as[_ E];rewrite<-E in Enter;eapply called_run;exact Enter.
Qed.
End QdUX.

Module Q2M.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QdUW QdUQ QdUX QdUV Qll.
Theorem Yl7D:covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YV s ->
forall en,reached YV s(Seq YrR YwM)en ->Qc9.YbL en YrR Yl7A).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 2 _ YklV)(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK))))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)s At en Inside.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock(k+2)s0)M Bs(YgY _(proj1 M)Sites))as(U&P).
set(start:=set_clock(k+2)s0)in*.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YUx start(0+1))
by(intros q Late R;exact(YIB input ctxt s0(k+2)(0+1)D(YiT _ _ Setters)
(proj1(Yn1 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YUx start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(YjRh input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(YjRY input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:Yklm start).
{ intros head pre Hd Px On Late Op.
pose proof(YaE _ _ _ _(QcO.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykln start).
{ intros head pre Hd Px On Late Dn;exact(YjRf input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(Yl7C s en(YP _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(Yos 2 _ _ _ _(Yn _ _ _ _ _ _ At Fin))as LF.

pose proof(Yl6q input ctxt s0(k+2)(Yhw 2 fin)(Yhw 2 u)D Heads1 Facts0 Clean0 U1 P1 Lv St LF(N.le_add_l _ _)
(Yos 2 _ _ _ _ Vu))as Ready.
exact(Yl7B u en(path_mapped _ _ _ _(M:mapped(set_clock k s0)) (Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Fin Vu)))Ready Ven).
Qed.
End Q2M.

Module Q2l.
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

Import Qpb QtV QxZ Qfp QsZ QQp.


Import Qvx Qll QdUV QD1.
Definition YXC:=Yh guestFn_incorporate_child_on_success.
Definition Yl7E:=Seq YrR YwM.
Definition Yl7F n(p:prog 64):option N:=match p with
|Seq(While _ _)_=>Some(1+(Yl7A+n))
|_=>None end.


Lemma Yl7G n:marked_regions(Yl7F n)YXC=[(Yl7E,1+(Yl7A+n))].
Proof. reflexivity. Qed.

Definition Yl7H:N:=108292931407104013113.
Definition Yl7a:N:=108293180693901249945.

Definition Yl7b m:=YdJ(YaX m)YwM.
Definition Yl7c m:=region_quote(Yl7F Yl7H) (fun _ _=>None) (YaX m)YXC.
Lemma Ykfg:let m:=Ydo Yie in
andb(Qq1.YfN(Yl7b m)Yl7H)
(Qq1.YfN(Yl7c m)Yl7a)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque region_quote YaX Ydo normal_quote_using YwM.
Lemma Yl7d {F} p q a b(s:state 64 F) :
mapped s ->Qc9.YbL s p a -> (forall u,evaluate(p,s)=(None,u) ->Qc9.YbL u q b) ->
Qc9.YbL s(Seq p q) (1+(a+b)).
Proof.
intros M left right r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaN YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J).
pose proof(right u eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Theorem Yl7e {F} root(start:state 64 F):
List.Forall(YbV root start)Yie ->
(forall s,reached root start Yl7E s ->Qc9.YbL s YrR Yl7A) ->
Yb2 root start YXC Yl7a.
Proof.
intros G Log.
pose proof(YLV _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)Ykfg)as[H1 H2].
pose proof(Qq1.Ygh _ _ H1)as Tail;unfold Yl7b in Tail.
pose proof(Qq1.Ygh _ _ H2)as Quote;unfold Yl7c in Quote.
refine(Y5W(Yl7F Yl7H) (fun _ _=>None)_
(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)
Env _ _ _ _ Quote).
- apply YUJ;rewrite Yl7G;intros q a[E|[]];injection E as<- <-.
intros s r t k At M.
refine(Yl7d YrR YwM Yl7A Yl7H s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YNN root start _ _ Env YwM Yl7H(YSR _)_ u rr tt jj _ _).
+change(YdJ(YaX(Ydo Yie))YwM=Some Yl7H);exact Tail.
+exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+exact(YQ _ _ _ _ L M).
- unfold YXC;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
Qed.
End Q2l.

Module QQW.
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
Definition split_all:list rng:=[(0,31);(32,63);(64,83);(84,84);(85,85);(86,95);(96,159);(160,164);(165,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition YUn:list(mlstring*list rng):=Eval vm_compute in
[(strlit "start_child",[top;(2,2);top;top;top;top;top;top])]++
List.map(fun f=>(strlit f,tops f)) ["generic_create";"op_create";"op_create2"].
Definition split_rows m:=YiW round_rate(known m sharp_rows)Yg4 200 YUn(hot_rows++Ykks round_rate m).

Definition Yl7f:N:=190449326950711034165.
Lemma Yl7g:let m:=Ydo Yie in
YFs round_rate m(split_rows m)split_all=Some Yl7f.
Proof. vm_cast_no_check(eq_refl(Some Yl7f)). Qed.
Lemma Yl7h {F} (s:state 64 F)x l:covers 0 l=true ->exists a,List.In a l/\knows s[(x,a)].
Proof.
intros Cv.
assert(Kn:exists a,List.In a l/\knows s[(x,a)]).
{ destruct(FLOOKUP(locals s)x)as[v|]eqn:V.
- assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w0]|?|? ?];[|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]].
destruct(Ykbc l 0(w2n w0)Cv ltac:(lia)ltac:(pose proof(w2n_lt w0)as Lt;change(dimword 64)with 18446744073709551616 in Lt;lia))as(a&Ia&Ha);exists a;split;[exact Ia|exact Ha]. }
destruct In0 as(a&Ia&Ra);exists a;split;[exact Ia|];intros y b u A L;cbn[rassoc]in A;destruct(YeO y x)as[->|];[|discriminate A].
injection A as<-;rewrite V in L;injection L as<-;exact Ra.
- exists(List.hd top l);split;[destruct l;[discriminate Cv|left;reflexivity]|].
intros y b u A L;cbn[rassoc]in A;destruct(YeO y x)as[->|];[rewrite V in L;discriminate L|discriminate A]. }

exact Kn.
Qed.
Local Opaque walk known Ydo Yg4.

Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YDb root start f args out) ->
List.Forall(YdY round_rate root start)R ->
YFs round_rate m R split_all=Some n ->
Yb7 round_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl7h s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YNA(YTr round_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YTr in Q.
destruct(walk_ok round_rate _ Yg4 R root start A
(YmB root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Theorem Yl7i {F} root(start:state 64 F):
List.Forall(YbV root start)Yie ->
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
Yb7 round_rate root start(Yh guestFn_op_dispatch)Yl7f.
Proof.

intros G E.
refine(split_cost root start _ _ _(Ylj _ _ _ G)_ Yl7g).
unfold split_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykku _ _ _ _ G)].
Qed.
End QQW.

Module QFC.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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

Import Qpb QtV QxZ Qfp QsZ QQp.


Import QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM.

Import QEK Q2M Q2l QQW.
Definition Yl7j:=(strlit "incorporate_child_on_success",Yl7a)::Yie.
Definition Yl7k:N:=348951820471369690961.
Lemma Yl7l:YdJ(YaX(Ydo Yl7j))Ybv=Some Yl7k.
Proof. vm_cast_no_check(eq_refl(Some Yl7k)). Qed.
Definition select_quote:=paid_quote(YaX(Ydo Yie)) [(dispatch_name,Yl7f)]YfU.
Definition select_flat:N:=190449326950711034296.
Local Transparent Yi guestAst.
Lemma select_computed:select_quote=Some select_flat.
Proof. vm_cast_no_check(eq_refl(Some select_flat)). Qed.
Definition Yl7m:=2+(1+(28+Yl7k)).
Local Opaque normal_quote_using Ydo YaX Ybv.
Theorem Yl7n:YsJ Yie ->YFT round_rate YV Yl7m.
Proof.
intro Given;refine(YbZ _ _ _(YaA _ _ Given(YaA _ _ hot_environment Yl7D))).
intros input ctxt s0 k(G&E&Logs)s At M H.
specialize(G s At).
assert(B:Yeh witness_rate YV s(Qld.Ycq hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh round_rate YV s(Qld.Ycq[(dispatch_name,Yl7f)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(Yl7i _ _ G B). }

pose proof(YLV _ _ _ G)as Env.
assert(G2:List.Forall(YbV YV s)Yl7j).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC Yl7a _(Yl7e _ _ G(Logs s At))).
vm_compute;reflexivity. }
pose proof(YLV _ _ _ G2)as Env2.
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at round_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(28+Yl7k))eq_refl _).
refine(Yl6o _ s select_flat Yl7k _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P select_computed _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
assert(Fl:floor_ok Ybv=true)by(vm_compute;reflexivity).
refine(YzW round_rate YV s _ _ Fl _ u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
refine(YNN YV s _ _ Env2 Ybv Yl7k(YSR _)_).
change(YdJ(YaX(Ydo Yl7j))Ybv=Some Yl7k).
exact Yl7l.
Qed.
End QFC.

Module Q54.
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

Import QQW.


Definition Yl7o:list rng:=Eval vm_compute in
(List.map(fun k=>(N.of_nat k,N.of_nat k)) (List.seq 0 19))++[(19,2^64-1)].
Definition pre_quote:=split_price(known(Ydo Yie)sharp_rows)Yg4 100
(strlit "idx") (Yh guestFn_run_precompile)Yl7o.

Import QxY QK9 Qyj QeM QeO.
 
Definition pre_price:N:=2270977039220978401.




Local Opaque split_price Ydo known Yg4 sharp_rows.






Local Opaque Ykkt.
End Q54.

Module QFH.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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

Import Qpb QtV QxZ Qfp QsZ QQp.


Import QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM.

Import QEK Q2M Q2l QQW QFC.
Definition Y44:=List.map(fun f=>(strlit f,tops f)) ["set_code";"create_finish";"finish_child"].
Definition exit_rows m:=YiW round_rate(known m sharp_rows)Yg4 200 Y44[].
Definition exit_cost m:=walk round_rate(known m sharp_rows)Yg4(exit_rows m)200[]Ybv.

Definition exit_flat:N:=162441735324450576226.
Lemma exit_checked:YfN(exit_cost(Ydo Yl7j))exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)Yl7j ->
Yb7 round_rate root start Ybv exit_flat.
Proof.
intros G s At M H.
refine(walk_ok round_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.
Definition exit_price:=2+(1+(select_flat+5)).
End QFH.

Module QdUY.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI.
Import alignment.

Import Qc7 QaDq Qgk Qfp.
 
Theorem Yl7p {F} (s t:state 64 F)tab heap cap lanes ret k:
mapped s ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w(8*lanes)) ->
Yjs cap(8*lanes) ->YjC cap(8*lanes) ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_grow)s=Some k ->
forall C,12<=C ->k+C*room t<=471+C*room s.
Proof.
intros M T H B L D V E S Fit Big Run Work C Rate.
pose proof(YaaY s t tab cap(8*lanes)ret k M T D V E S Fit Run Work)as Price.
rewrite YaaZ in Price.
destruct(YbjU s t tab heap cap(8*lanes)ret(proj1 M)T H B L D V E S Fit Big Run)
as(((nodes&order& (_&Sep&_) &_&Keys&_&_&Ord) &_) &
ord&stop&Ord' &Stop&End&Limit&_).
rewrite Ord in Ord';injection Ord' as<-.
rewrite(YDg s heap H L),(YDg t stop Stop Limit).
nia.
Qed.

Lemma Yl7q {F} (s t:state 64 F)tab heap cap lanes k:
mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w(8*lanes)) ->Yjs cap(8*lanes) ->
YjC cap(8*lanes) ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
evaluate(Yuq,s)=(None,t) ->source_work YI Yuq s=Some k ->forall rate,12<=rate ->k+rate*room t<=473+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp B Lim E W rate R12;unfold Yuq in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
cbn[extra.OPT_MMAP eval]in E,W;rewrite T in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
destruct(YaN YI(Yh guestFn_htab_grow)entry)as(j&J);rewrite J in W;injection W as<-.
pose proof(Yl7p entry z tab heap cap lanes _ j M ltac:(reflexivity)Hp B Lim Dc C Ds S Fit Big R J rate R12)as Bound.
destruct(negb _)in E;[discriminate E|injection E as<-].
change(2+(j+0)+rate*room z<=473+rate*room entry);lia.
Qed.
End QdUY.

Module QdUZ.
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
Import Qo0 Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec Qak QY Qc7 QbS Qmk QxH QpD Qaw Ql6 QQ Qgv QaD QcK Quy QwI QgT QcV Qc2 Qbf Qap QeX QaG Qa36.

Import Qad Qae Qlw Qnv QdUY Qgk Qfp.
Lemma Yl7r {F} (s t:state 64 F)tab heap cap lanes ret k:
mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w(8*lanes)) ->Yjs cap(8*lanes) ->
YjC cap(8*lanes) ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
eval s YzS=Some(ValWord(n2w 1)) ->
let p:=Seq(If YzS Yuq panLang.Skip)YabW in
evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YI p s=Some k ->forall rate,12<=rate ->k+rate*room t<=496+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp Low Lim G p E W rate Rate.
destruct(YaaS _ _ _ _ _ _(fun a b v R=>Yio(If YzS Yuq panLang.Skip)eq_refl a b _ R)E W)
as(u&j&h&Guard&J&End&H& ->).
pose proof(YQ _ _ _ _ Guard M)as Mu.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YhK(If YzS Yuq panLang.Skip)s u _ ltac:(vm_compute;reflexivity)M Hs Guard eq_refl))as Hu.
pose proof(proj1(YhK YabW u t _ ltac:(vm_compute;reflexivity)Mu Hu End eq_refl))as Lt.
pose proof(N.mul_le_mono_l _ _ rate Lt)as Lr.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite G in Guard.
rewrite Ybb in J;cbn[work_layer]in J;rewrite G in J.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard,J.
rewrite<-Ybb in J;destruct(YaN YI Yuq s)as(a&A);rewrite A in J;injection J as<-.
pose proof(Yl7q _ _ _ heap cap lanes _ M T Dc C Ds S Fit Big Hp Low Lim Guard A rate Rate)as Cost.
pose proof(Ye6 _ Yy5 _ _(eq_refl:YdJ Yvz YabW=Some 15)u _ _ _ Mu End ltac:(discriminate)H)as Last.
change(1+(7+a+h)+rate*room t<=496+rate*room s);lia.
Qed.
Lemma YNk {F} key sh e q(s t:state 64 F)out k:
evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) ->source_work YI(Dec key sh e q)s=Some k ->
exists v u j,eval s e=Some v/\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\
source_work YI q(set_var key v s)=Some j/\ room t=room u/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-Ybb in W.
destruct(YaN YI q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as -> <-;injection W as<-.
exists v,u,j;auto.
Qed.
Theorem Yl7s {F} (s t:state 64 F)tab free next heap cap lanes ret k:
mapped s ->Ya s(strlit "t")tab ->
(forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w(8*lanes)) ->
memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w) ->
cap<dimword 64 ->Yjs cap(8*lanes) ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_node)s=Some k ->YjC cap(8*lanes) ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
forall rate,12<=rate ->k+rate*room t<=512+rate*room s.
Proof.
intros M T Fields Small Fits E W Big Hp Low Lim rate Rate.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK(Yh guestFn_htab_new_node)s t _ ltac:(vm_compute;reflexivity)M Hs E eq_refl)))as Drop.
destruct(Fields _ _(or_introl eq_refl))as(Df&Fv).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
destruct(Fields _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&Cv).
destruct(Fields _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&Sv).
rewrite YabY in E,W.
destruct(YNk _ _ _ _ _ _ _ _ E W)as(f&last&a&Read&Body&A&Loc1& ->).
rewrite(Ydg _ _ _ _ T Df Fv)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(F1:Ya one(strlit "f")free)by apply YaS.
destruct(bool_decide(free=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst free.
assert(G:eval one YHK=Some(ValWord(n2w 0)))by(cbn[YHK eval];rewrite F1;reflexivity).
destruct(YabZ _ _ _ _ _ _ _ G Body A)as(b&Rest&B& ->).
destruct(YNk _ _ _ _ _ _ _ _ Rest B)as(v&u&c&Read&End&C&Loc2& ->).
change(eval one(Yez 64)=Some v)in Read;rewrite(Ydg _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(N2:Ya two(strlit "next")next)by apply YaS.
assert(Test:eval two YzS=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YzS;cbn[eval];rewrite(Ydg two tab 80 _ T2 Dc Cv),N2;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
destruct(cap<?w2n next).
+pose proof(Yl7r two u tab heap cap lanes ret c M T2 Dc Cv Ds Sv Fits Big Hp Low Lim Test End C rate Rate).
rewrite Loc1,Loc2;change(5+(6+(5+c))+rate*room u<=512+rate*room two);lia.
+destruct(YabZ _ _ _ _ _ _ _ Test End C)as(d&Fin&D& ->).
pose proof(Ye6 _ Yy5 _ _(eq_refl:YdJ Yvz YabW=Some 15)two _ _ _ M Fin ltac:(discriminate)D).
change(5+(6+(5+(9+d)))+rate*room t<=512+rate*room s);lia.
- assert(G:eval one YHK=Some(ValWord(n2w 1)))by
(cbn[YHK eval];rewrite F1;cbn[ValWord word_cmp];rewrite Z;reflexivity).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
rewrite Ybb in A;cbn[work_layer]in A;rewrite(evaluate_eqn(If _ _ _))in A;cbn[evaluate_body]in A;rewrite G in A.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body,A.
destruct(evaluate(YabV,one))as[[r|]u]eqn:R;[injection Body as -> ->|exact(False_ind _(Yaba one u R))].
rewrite<-Ybb in A;destruct(YaN YI YabV one)as(j&J);rewrite J in A;injection A as<-.
pose proof(Ye6 _ Yy5 _ _(eq_refl:YdJ Yvz YabV=Some 21)one _ _ _ M R ltac:(discriminate)J).
change(5+(1+(4+j))+rate*room t<=512+rate*room s);lia.
Qed.
End QdUZ.

Module QdUa.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG QdUZ Qfp Qgk Qc7.
Lemma bind_credit {F} key sh f es q(s t:state 64 F)out k:
evaluate(DecCall key sh f es q,s)=(Some(panSem.Return out),t) ->
source_work YI(DecCall key sh f es q)s=Some k ->
exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YI b(set_locals ls(dec_clock s))=Some j/\
let cont:=set_var key val(set_locals(locals s)z)in
evaluate(q,cont)=(Some(panSem.Return out),u) /\ source_work YI q cont=Some h/\
room t=room u/\ k=YI(DecCall key sh f es q)+(j+h).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(b,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(cont:=st)in*end.
destruct(evaluate(q,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaN YI b entry)as(j&J);rewrite J in W.
destruct(YaN YI q cont)as(h&H);rewrite H in W;injection W as<-.
exists vs,b,ls,rt,v,z,u,j,h;repeat split;assumption.
Qed.
Lemma Yl7t {F} (s t:state 64 F)tab free next cap stride q ret k n heap lanes rate:
stride=8*lanes ->YjC cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->12<=rate ->floor_ok q=true ->
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->cap<dimword 64 ->Yjs cap stride ->
(forall(entry z:state 64 F)idx,mapped entry ->Ya entry(strlit "t")tab ->memory entry=memory s ->memaddrs entry=memaddrs s ->globals entry=globals s ->
evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return idx),z) ->
let cont:=set_var(strlit "n")idx(set_locals(locals s)z)in
forall u h,evaluate(q,cont)=(Some(panSem.Return ret),u) ->source_work YI q cont=Some h ->h<=n) ->
let p:=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]q in
evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YI p s=Some k ->
k+rate*room t<=2+512+n+rate*room s.
Proof.
intros Str Big Hp Low Lim C Fl M T Head Fit Sizes Post p E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
subst stride.
pose proof(Yl7s entry z tab free next heap cap lanes val j M ltac:(reflexivity)Head Fit Sizes Call J Big Hp Low Lim rate C)as Price.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YhK(Yh guestFn_htab_new_node)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz.
pose proof(YQ _ entry _ _ Call M)as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK q cont u _ Fl Mz Hz Tail eq_refl)))as Drop.
change(rate*room u<=rate*room z)in Drop.
pose proof(Post entry z val M ltac:(reflexivity)eq_refl eq_refl eq_refl Call u h Tail H).
rewrite End;change(2+(j+h)+rate*room u<=2+512+n+rate*room entry);lia.
Qed.
Theorem Yl7u {F} (s t:state 64 F)tab heap free next cap stride size ret k:
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 0)%w ->Yj s tab 0=panSem.Word(n2w size) ->
cap<dimword 64 ->size+32<dimword 64 ->Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_leaf)s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->
k+rate*room t<=643+96*Ytd size+rate*room s.
Proof.
intros Map T Header Hp Low Lim D Len Small Size Fits Large E W.
intros lanes rate Str C;rewrite Y26 in E,W.
replace(643+96*Ytd size)with(2+512+(129+96*Ytd size))by lia.
eapply(Yl7t s t tab free next cap stride Y1e ret k _ heap lanes rate Str Large Hp Low Lim C ltac:(vm_compute;reflexivity)Map T Header Small Fits);[|exact E|exact W].
intros entry z idx M Te Mem Dom Gl Run;cbv zeta;intros u h End Cost.
assert(Head:Y03 entry tab heap cap stride).
{ destruct(Header 80(n2w cap) (or_intror(or_intror(or_introl eq_refl))))as(Dc&Cell80).
destruct(Header 8(n2w stride) (or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
unfold Y03,Yo,Yj in*;rewrite Gl,Dom,Mem;auto. }
pose proof(Yaby _ _ _ _ _ _ _(proj1 M)Te Head Low Lim Fits Large Run)as Equal.
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),Dom;exact D).
assert(Lc:Yj cont tab 0=panSem.Word(n2w size))by(change(Yj z tab 0=panSem.Word(n2w size));rewrite Equal;unfold Yj;rewrite Mem;exact Len).
exact(YaZD cont tab size(YQ _ _ _ _ Run M)Tc Dc Lc Size _ _ _ End ltac:(discriminate)Cost).
Qed.
Theorem Yl7v {F} (s t:state 64 F)tab free next cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->cap<dimword 64 ->Yjs cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_internal)s=Some k ->
forall heap lanes rate,stride=8*lanes ->YjC cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->12<=rate ->
k+rate*room t<=557+rate*room s.
Proof.
intros M T Fields Fit Sizes E W heap lanes rate Str Big Hp Low Lim C.
eapply(Yl7t s t tab free next cap stride Yabb ret k 43 heap lanes rate Str Big Hp Low Lim C ltac:(vm_compute;reflexivity)M T Fields Fit Sizes);[|exact E|exact W].
intros entry z idx Map _ _ _ _ Call;cbv zeta;intros u h End Work.
pose proof(YQ _ _ _ _ Call Map)as Mz.
lazymatch type of End with evaluate(_,?st)=_=>exact(Ye6 Yvz Yy5 _ _ Yabc st _ _ _ Mz End ltac:(discriminate)Work)end.
Qed.
End QdUa.

Module QdUb.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW.

Import QdUa Qw4 Qfp Qgk.
Theorem Yl7w {F} (s t:state 64 F)tab free next cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->
cap<dimword 64 ->Yjs cap stride ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
source_work YI Yoq s=Some k ->forall heap lanes rate,stride=8*lanes ->YjC cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->12<=rate ->
k+rate*room t<=653+rate*room s.
Proof.
intros M T Head Fit Sizes E W heap lanes rate Str Big Hp Low Lim C.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")
[Var Local(strlit "t");Var Local(strlit "d")]Yut)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;destruct(FLOOKUP(locals s) (strlit "d"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yl7v st z tab free next cap stride val j M eq_refl Head Fit Sizes Call J heap lanes rate Str Big Hp Low Lim C)as ACost;
pose proof(YQ _ st _ _ Call M)as Map end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ye6 Yvz Yy5 Yut 93 Yabe st _ _ _ Map Tail ltac:(discriminate)H)as Relink end.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(proj2(YhK(Yh guestFn_htab_new_internal)st z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK Yut st u _ ltac:(vm_compute;reflexivity)Map Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
change(j+rate*room z<=557+rate*room s)in ACost.
rewrite End;change(3+(j+h)+rate*room u<=653+rate*room s);lia.
Qed.
End QdUb.

Module QdUc.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9 Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qwd QuW Qa35 Qdj Quy QeX QdM Qad QaH Qaw QaG QaP QYL Qlw QoT Qae Qak QgM Qn8 QY Qa0B Qbf Qoe Qac Qa37 QdUb QdUZ QdUa Qgk QwI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yl7x {F} (s t:state 64 F)tail size price ret k:
mapped s ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->
Yab5 size=Some price ->
evaluate(Yab7 tail,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yab7 tail)s=Some k ->
exists(cont u:state 64 F)d h,cont=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s) /\ Ya cont(strlit "d")d/\ w2n d<=size*8/\ mapped cont/\
evaluate(tail,cont)=(Some(panSem.Return ret),u) /\ source_work YI tail cont=Some h/\ room t=room u/\ k<=8+price+h.
Proof.
intros M Size Fit P E W;change(Some(11+229*size)=Some price)in P;injection P as<-.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Run&J&Tail&H&Ret& ->).
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Size;rewrite Size in A.
destruct(eval s(Var Local(strlit "key"))),(eval s Yoe);try discriminate A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 database_declarations)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>
pose proof(Yab6 st z size _ j M eq_refl ltac:(lia)Run ltac:(discriminate)J)as Bound;
destruct(YabO st z size _ eq_refl Fit Run)as(d& -> &Width);
pose proof(@YB9 F _(fun x=>x) (fun _=>false)ltac:(intros f Fail;discriminate Fail) (Yh guestFn_htab_first_diff)eq_refl st z _(proj1 M)Run)as Frame;
pose proof(YQ _ st _ _ Run M)as Map end.
do 4 eexists;split;[|split;[|split;[exact Width|split;[|split;[exact Tail|split;[exact H|split;[exact Ret|];change(8+(j+h)<=8+(11+229*size)+h);lia]]]]]];
[apply YaXv;[reflexivity|exact Frame]|apply YaS|exact Map].
Qed.
Theorem Yl7y {F} (s t:state 64 F)tail nodes root bits live tag d width ret k:
mapped s ->YqV s nodes bits live tag ->live root ->Ya s(strlit "d")d ->
w2n d<=w2n bits ->w2n d<=width ->
eval s(YwV 40)=Some(ValWord nodes) ->eval s(YwV 56)=Some(ValWord root) ->
evaluate(YEM tail,s)=(Some(panSem.Return ret),t) ->
source_work YI(YEM tail)s=Some k ->
exists(u fin:state 64 F)h,mapped u/\ Yl u=Yl s/\
FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\
FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YI tail u=Some h/\ room t=room fin/\ k<=13+YabB width+h.
Proof.
intros M O Live D Cut Width Nodes Root E W.
destruct(YNk _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A&R1& ->).
change(eval s(YwV 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(YNk _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B&R2& ->).
destruct(YNk _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C&R3& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YwV 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YwV 56)=eval s(YwV 56))by(unfold YwV;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabP s nodes root)in*.
destruct(YaaS _ _ _ _ _ _(@YacQ F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(YabE entry u nodes bits live tag root d width None j M O Live
ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
ltac:(repeat(apply Yat;[discriminate|]);exact D) (YaS _ _ _)Cut Width Loop ltac:(discriminate)J)as Cost.
pose proof(proj1(Y8D(strlit "t")Yr2 eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(Y8D(strlit "value")Yr2 eq_refl entry u _ Loop)I)as Val.
unfold YacM in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabP in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YQ _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+YabB width+h);lia.
Qed.
Definition Yl7z size:=option_map(fun search=>search+(1300+96*Ytd size)) (YabQ size).
End QdUc.

Module QdUd.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qbf Qwd QuW Qa35 Qdj Quy QeX QdM Qad QaH Qaw QaG QaP Qac QYL Qlw QoT Qae Qak QgM Qn8 QY Qa37 Qa2x Qoe QwI Qa0B QbS Qmk Qg1 Qc7 QLY QdUa QdUc Qgk Qfp.
Lemma YlA0 {F} (s t:state 64 F)ret k rest rate:
has_heap s ->
mapped s ->
(forall u h,evaluate(YacR,s)=(Some(panSem.Return ret),u) ->
source_work YI YacR s=Some h ->h+rate*room u<=rest+rate*room s) ->
evaluate(YacT,s)=(Some(panSem.Return ret),t) ->
source_work YI YacT s=Some k ->k+rate*room t<=N.max 19(6+rest)+rate*room s.
Proof.
intros Hs M Tail E W;unfold YacT in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s YacS)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Test.
- destruct(evaluate(YPT,s))as[[r|]u]eqn:R;[injection E as -> ->|exact(False_ind _(YacV _ _ R))].
rewrite<-Ybb in W;destruct(YaN YI YPT s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Ye6 _ Yy5 _ _ YacW s _ _ _ M R ltac:(discriminate)H).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK YPT s t _ ltac:(vm_compute;reflexivity)M Hs R eq_refl))).
change(1+(4+h)+rate*room t<=N.max 19(6+rest)+rate*room s);lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W.
rewrite<-Ybb in W;destruct(YaN YI YacR s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Tail _ _ E H);change(1+(5+h)+rate*room t<=N.max 19(6+rest)+rate*room s);lia.
Qed.
Theorem YlA1 {F} (s t:state 64 F)size rest price ret k rate:
has_heap s ->
mapped s ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 ->
(forall fuel val(u:state 64 F)h,let cont:=set_clock fuel(set_var(strlit "eq")val s)in
evaluate(YacR,cont)=(Some(panSem.Return ret),u) ->
source_work YI YacR cont=Some h ->h+rate*room u<=rest+rate*room s) ->
YacX size rest=Some price ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->source_work YI Yq1 s=Some k ->k+rate*room t<=price+rate*room s.
Proof.
intros Hs M Len Fit Tail Quote E W;unfold YacX in Quote;destruct(YYH size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+N.max 19(6+rest))=Some price)in Quote;assert(P:price=8+p+N.max 19(6+rest))by congruence.
rewrite YacU in E,W;destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)
as(vs&body&ls&sh&val&z&fin&j&h&A&L&Call&J&End&H&Same& ->).
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite Len in A;
destruct(eval s Yoe),(eval s(Var Local(strlit "key")));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZl entry size p j Price eq_refl Fit J)as Cmp.
pose proof(Y0J entry z _(proj1 M)Call)as Frame.
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Eq:cont=set_clock(clock cont) (set_var(strlit "eq")val s))by(apply YaXv;[reflexivity|exact Frame]).
pose proof(YlA0 cont fin ret h rest rate ltac:(rewrite Eq;exact Hs) (YQ _ entry _ _ Call M)
ltac:(intros u n;rewrite Eq;apply Tail)End H)as Post.
rewrite Eq in Post;rewrite Same;change(8+(j+h)+rate*room fin<=price+rate*room s);change(h+rate*room fin<=N.max 19(6+rest)+rate*room s)in Post;lia.
Qed.
Definition YlA2 size:=
match Yl7z size with Some rest=>YacX size rest|None=>None end.
End QdUd.

Module QdUe.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW.

Import QdUa Qw4 Qfp Qgk QdUb Qmy QKY QsT Qas Qa5.
Definition YlA3 {F}(s:state 64 F)hp r:=
exists e:state 64 F,YK7 e hp r/\memory s=memory e/\memaddrs s=memaddrs e/\globals s=globals e.
Lemma YlA4 {F} (s t:state 64 F)hp r value ret k rate:
mapped s ->Ya s(strlit "t")(Yx r) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
YlA3 s hp r ->12<=rate ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
source_work YI Yjy s=Some k ->
k+rate*room t<=1300+96*Ytd(Yau r)+rate*room s.
Proof.
intros M T V(e&Ready&Mem&Dom&Gl)C E W.
destruct(YeWa e hp r Ready)as(pos&next&live&slots&Rd&Pool&Bal&Nx&C2&Sb&An&S8).
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")
[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
pose proof A as Args;pose proof L as Lookup.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A.
destruct(FLOOKUP(locals s) (strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.

assert(Te:Ya entry(strlit "t")(Yx r))by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(Val value))by reflexivity.
pose proof(YeWX e entry _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans(proj1 M)(eq_sym(proj1(proj1 Ready))))Mem Dom ltac:(change(globals entry)with(globals s);rewrite Gl;reflexivity)Te)as Re.
pose proof(YeWc e entry _ _ _ _ _ Pool Mem Dom)as Pe.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")(Yx r))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof(YQ _ entry _ _ Call M)as Mc.
destruct(YeWd entry z r hp pos next live slots value val Re M Ve Pe Bal Nx C2 Sb An S8 Call cont(proj1 Mc)eq_refl eq_refl eq_refl Tc)as(_&pos2&free2&next2&R2).
destruct Re as(_&_&Lay&Head&Hp&Low&Lim&Small&Fit&Large&Size&_).
destruct Lay as(_&_&_&_&_& (D&Cell) &_).
pose proof(Yl7u entry z _ _ _ _ _ _ _ val j M Te Head Hp Low Lim D Cell Small Size Fit Large Call J(table_lanes r)rate eq_refl C)as Leaf.
destruct R2 as(_&_&_&H2&Hp2&Lo2&Hi2&Sm2&F2&L2&_).
pose proof(Yl7w cont u _ _ _ _ _ ret h Mc Tc H2 Sm2 F2 Tail H hp(table_lanes r)rate eq_refl L2 Hp2 Lo2 Hi2 C)as Internal.
change(room cont)with(room z)in Internal.
rewrite End;change(4+(j+h)+rate*room u<=1300+96*Ytd(Yau r)+rate*room entry);lia.
Qed.
End QdUe.

Module QdUf.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qbf Qwd QuW Qa35 Qdj QdM Qad QaH Qaw QaG QaP Qac QYL QoT Qae Qak QgM Qn8 QY Qa37 Qa2x Qoe Qa0B QbS Qmk Qg1 Qc7 QLY Qec QiG Quy Qlw QeX Qnv QdUa QdUZ QdUd Qgk Qfp QwI.


Definition set_leaf_branch:=Seq(If Ymm YrC panLang.Skip)Yq1.
Lemma YlA5 {F} (s t:state 64 F)ret k a b rate:
(forall u h,evaluate(YrC,s)=(Some(panSem.Return ret),u) ->source_work YI YrC s=Some h ->h+rate*room u<=a+rate*room s) ->
(forall u h,evaluate(Yq1,s)=(Some(panSem.Return ret),u) ->source_work YI Yq1 s=Some h ->h+rate*room u<=b+rate*room s) ->
evaluate(set_leaf_branch,s)=(Some(panSem.Return ret),t) ->source_work YI set_leaf_branch s=Some k ->
k+rate*room t<=N.max(5+a) (6+b)+rate*room s.
Proof.
intros First Cmp E W;unfold set_leaf_branch in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Ymm)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Test.
- destruct(evaluate(YrC,s))as[[r|]u]eqn:R;[injection E as -> ->|exact(False_ind _(YaaK _ _ R))].
rewrite<-Ybb in W;destruct(YaN YI YrC s)as(h&H);rewrite H in W;injection W as<-.
pose proof(First _ _ eq_refl H);change(1+(4+h)+rate*room t<=N.max(5+a) (6+b)+rate*room s);lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W.
rewrite<-Ybb in W;destruct(YaN YI Yq1 s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Cmp _ _ E H);change(1+(5+h)+rate*room t<=N.max(5+a) (6+b)+rate*room s);lia.
Qed.

Definition YlA6 size root:=
option_map(fun comparison=>18+YNw root(size*8)+
N.max(5+(655+96*Ytd size)) (6+comparison))
(YlA2 size).



Eval vm_compute in(List.map(fun size=>YlA6 size(n2w 1)) [20;28;32;52;60]).
End QdUf.

Module QdUg.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9 Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qwd QuW Qa35 Qdj QdM Qad QaH Qaw QaG QaP QYL QoT Qae Qak QgM Qn8 QY Qbf Qac QdUb Qa37 Qa2x Qoe Qa0B QbS Qmk Qg1 Qc7.

Import QLY Qec QiG Quy Qlw QeX Qnv QdUa QdUZ Qgk Qfp QwI.

Import QdUe QdUc QdUd QdUf Qmy Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma same_data {F}(s u:state 64 F)hp r:YlA3 s hp r ->memory u=memory s ->memaddrs u=memaddrs s ->globals u=globals s ->YlA3 u hp r.
Proof. intros(e&Ready&M&D&G)A B C;exists e;rewrite A,B,C;auto. Qed.
Theorem YlA7 {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root bits live tag value ret k price free rec:
tab=Yx rec ->size=Yau rec ->YlA3 s heap rec ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) ->YqV s nodes bits live tag ->live root ->size*8<=w2n bits ->
Yan s tab 56 root ->Ydf s tab free idx cap stride ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->w2n idx<=cap+1 ->
YdE s tab keys nodes order pos size stride cap ->
Yl7z size=Some price ->
evaluate(YacR,s)=(Some(panSem.Return ret),t) ->
source_work YI YacR s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Tab Bytes Packet M T V K O Live Wbit(Dr&R)Head Hp Low Limit Min Next Layout Quote E W.
intros lanes rate Str Rate;unfold Yl7z,YabQ in Quote;destruct(Yab5 size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(5+(2+(5+(1+YabB(8*size)))))+(1300+96*Ytd size))=Some price)in Quote.
assert(P:price=8+p+(5+(2+(5+(1+YabB(8*size)))))+(1300+96*Ytd size))by congruence.
destruct(Yl7x _ _ _ _ _ _ _ M K ltac:(pose proof(w2n_lt bits);lia)Price E W)as
(cont&z&d&j&Same&D&Bound&Map&Setup&J&R1&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(Yl7y st z Yjy nodes root bits live tag d(8*size)ret j Map O Live D ltac:(lia)ltac:(lia)
(Ydg st tab 40 nodes Ts Dn N) (Ydg st tab 56 root Ts Dr R)Setup J)
as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&R2&Prefix).
change(Yl u=Yl s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(U:YlA3 u heap rec)by exact(same_data s u heap rec Packet Mem Dom Globals).
pose proof(YlA4 u fin heap rec value ret h rate Mu ltac:(rewrite<-Tab;exact Tu')Vu' U Rate Alloc H)as Cost.
rewrite<-Bytes in Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
Theorem YlA8 {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root bits live tag value ret k price free rec:
tab=Yx rec ->size=Yau rec ->YlA3 s heap rec ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) ->YqV s nodes bits live tag ->live root ->size*8<=w2n bits ->
Yan s tab 56 root ->Ydf s tab free idx cap stride ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->w2n idx<=cap+1 ->
YdE s tab keys nodes order pos size stride cap ->
YlA2 size=Some price ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
source_work YI Yq1 s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Tab Bytes Packet M T V K O Live Bits Slot Head Hp Low Limit Min Next Layout Quote E W.
intros lanes rate Str Rate;unfold YlA2 in Quote;destruct(Yl7z size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(pose proof(w2n_lt bits);change(dimword 64)with 18446744073709551616 in*;lia).
eapply(YlA1 s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
refine(YlA7 cont u tab heap idx size stride keys nodes order pos cap root bits live tag value ret h rest free rec Tab Bytes Packet M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lanes rate Str Rate);
try assumption;try exact Slot;try exact Head;try exact Hp;try exact Layout;try exact O.
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Lemma YlA9 {F} (s t:state 64 F)tab heap idx size stride cap ret k lanes rate free:
stride=8*lanes ->12<=rate ->
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free idx cap stride ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->Yan s tab 0(n2w size) ->
cap<dimword 64 ->size+32<dimword 64 ->Yjs cap stride ->YjC cap stride ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->source_work YI YrC s=Some k ->
k+rate*room t<=655+96*Ytd size+rate*room s.
Proof.
intros Eq Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&Last& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Yl7u entry z tab heap free idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J lanes rate Eq Rate)as Bound.
pose proof(YQ _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ye6 Yvz Yy5 _ _ YaaI st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YhK(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*Ytd size+rate*room entry);lia.
Qed.
Theorem YlAA {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root live tag value ret k price free rec:
tab=Yx rec ->size=Yau rec ->YlA3 s heap rec ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
YqV s nodes(n2w(size*8))live tag ->live root ->Yan s tab 56 root ->
Ydf s tab free idx cap stride ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->w2n idx<=cap+1 ->
YdE s tab keys nodes order pos size stride cap ->
YlA6 size root=Some price ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Tab Bytes Packet M T V O Live Root Head Hp Low Lim Min Next Layout Quote E W.
intros lanes rate Eq Rate;unfold YlA6 in Quote;destruct(YlA2 size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+YNw root(size*8)+N.max(5+(655+96*Ytd size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+YNw root(size*8)+N.max(5+(655+96*Ytd size)) (6+cmp))by congruence.
pose proof Layout as((Hdr&RN&RO) &RK&Room&Count&Sz&Len&Str&Ks&Ns&_).
change(w2n Yz)with 2952790016 in RO.
assert(Fits:Yjs cap stride/\ YjC cap stride).
{ unfold Yjs,YjC;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YNk _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YNk _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=YNw root(size*8)).
{ eapply(YaYj entry tab(n2w size)nodes root live tag(size*8)M eq_refl);[| | |exact Call|discriminate|exact Cost].
- intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];assumption.
- intro;rewrite word_mul_n2w;split;assumption.
- rewrite w2n_n2w,N.mod_small by lia;lia. }
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(YNk _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1&R4& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YQ _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydf st0 tab free idx cap stride)by(unfold Ydf,Yj in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yo st0 heap)by(unfold Yo;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yan s tab off w ->Yan st0 tab off w)by(unfold Yan,Yj;intros;rewrite Mem,Dom;assumption).
assert(Lu:YdE st0 tab keys nodes order pos size stride cap)by(unfold YdE,Yan,Yj in*;rewrite Dom,Mem;exact Layout).
assert(Ou:YqV st0 nodes(n2w(size*8))live tag)by(unfold YqV,YkI,Yfq in*;rewrite Dom,Mem;exact O).
pose proof(YlA5 st0 last ret h1(655+96*Ytd size)cmp rate
(fun u n=>YlA9 st0 u tab heap idx size stride cap ret n lanes rate free Eq Rate Map Ts Hu Hp0 Low Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits))
(fun u n Run Work=>YlA8 st0 u tab heap idx size stride keys nodes order pos cap root(n2w(size*8))live tag value ret n cmp free rec Tab Bytes(same_data s st0 heap rec Packet Mem Dom Gl)Map Ts Vs Len0 Ou Live
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Slots _ _ Root)Hu Hp0 Low Lim Min Next Lu Cmp Run Work lanes rate Eq Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdUg.

Module QdUh.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa Qa38 QLY Qa37 QiG Qnv Qdj QhN.

Import QdUf Qgk.
Definition YlAB(size:N):=match YlA6 size(n2w 1)with Some k=>k|None=>0 end.
Lemma YlAC size root:
size=20 \/size=28 \/size=32 \/size=52 \/size=60 ->
root<>n2w 0 ->YlA6 size root=Some(YlAB size).
Proof.
intros Width NZ;unfold YlA6,YNw,YaYh.
destruct(bool_decide(root=n2w 0))eqn:R;[apply bool_decide_spec in R;contradiction|].
destruct Width as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity.
Qed.
End QdUh.

Module QdUi.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9 Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qwd QuW Qa35 Qdj QdM Qad QaH Qaw QaG QaP QYL QoT Qae Qak QgM Qn8 QY Qbf Qac QdUb Qa37 Qa2x Qoe Qa0B QbS Qmk Qg1 Qc7.

Import QLY Qec QiG Quy Qlw QeX Qnv QdUa QdUZ Qgk Qfp QwI.

Import QdUe QdUc QdUd QdUf Qmy Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QdUg QcN QdUh Qdz QsT QaI.
Lemma YlAD {F}(s t:state 64 F)other ret k rate n:
Ya s(strlit "leaf")(n2w 0) ->
(forall u j,evaluate(YrC,s)=(Some(panSem.Return ret),u) ->source_work YI YrC s=Some j ->j+rate*room u<=n+rate*room s) ->
let p:=Seq(If Ymm YrC panLang.Skip)other in
evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YI p s=Some k ->k+rate*room t<=5+n+rate*room s.
Proof.
intros Zero Arm p E W.

assert(G:eval s Ymm=Some(ValWord(n2w 1)))by(cbn[Ymm eval];rewrite Zero;reflexivity).
unfold p in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in E,W;cbn[evaluate_body]in E,W;rewrite G in E,W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in*.
destruct(evaluate(YrC,s))as[[r|]u]eqn:R.
- injection E as -> ->;rewrite<-Ybb in W.
destruct(YaN YI YrC s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Arm _ _ eq_refl J).
change(1+(4+j)+rate*room t<=5+n+rate*room s);lia.
- exact(False_ind _(YaaK s u R)).
Qed.
Theorem YlAE {F} (s t:state 64 F)tab next cap size ret k free hp stride lanes rate:
mapped s ->Ya s(strlit "t")tab ->Yd6 s tab ->
Ydf s tab free next cap stride ->Yo s hp ->w2n tab+88<=w2n hp ->w2n hp<=w2n Yz ->Yan s tab 0(n2w size) ->
cap<dimword 64 ->size+32<dimword 64 ->Yjs cap stride ->YjC cap stride ->stride=8*lanes ->12<=rate ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k ->
k+rate*room t<=702+96*Ytd size+rate*room s.
Proof.
intros Map T Empty Head Hp Low Lim Len Sm Size Fit Big Eq Rate E W.

destruct(YNk _ _ _ _ _ _ _ _ E W)as(len&u&c1&_&E1&W1&R1& ->).
destruct(YNk _ _ _ _ _ _ _ _ E1 W1)as(vstride&v&c2&_&E2&W2&R2& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ E2 W2)as(vs&b&ls&rt&val&z&u2&j&h&A&L&Call&J&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
pose proof(YaZI entry tab Te Empty _ _ _ Call ltac:(discriminate)J)as Lookup.
pose proof(YaZH entry z tab val Te Empty Call)as ->.
pose proof(YaaL entry z tab _ Te Empty Call)as Mem;change(memory z=memory s)in Mem.
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
pose proof(YQ _ _ _ _ Call(Map:mapped entry))as Mz.
destruct(YNk _ _ _ _ _ _ _ _ Tail H)as(keys&last&cost&_&Final&Work&R4& ->).
lazymatch type of Final with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).

pose proof(YyK entry z _(proj1 Map)Call)as Frame.
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Hd:Ydf st0 tab free next cap stride)by(unfold Ydf,Yj in*;change(memory st0)with(memory z);change(memaddrs st0)with(memaddrs z);rewrite Mem,Dom;exact Head).
assert(Ln:Yan st0 tab 0(n2w size))by(unfold Yan,Yj;change(memory st0)with(memory z);change(memaddrs st0)with(memaddrs z);rewrite Mem,Dom;exact Len).
assert(Ptr:Yo st0 hp)by(unfold Yo;rewrite Gl;exact Hp).
pose proof(YlAD st0 last _ ret cost rate(655+96*Ytd size)Zero
(fun u j=>YlA9 st0 u tab hp next size stride cap ret j lanes rate free Eq Rate Mz T0 Hd Ptr Low Lim Ln Sm Size Fit Big)Final Work)as Price.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+cost))))+rate*room last<=702+96*Ytd size+rate*room st0);lia.
Qed.

Lemma YlAF size:Yky size ->702+96*Ytd size<=YlAB size.
Proof. intros[[->|[->|[->| ->]]]| ->];vm_compute;discriminate. Qed.

Theorem YlAG {F} (s t:state 64 F)hp r value ret k rate:
YK7 s hp r ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->12<=rate ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k ->
k+rate*room t<=YlAB(Yau r)+rate*room s.
Proof.
intros Ready V Rate Run Work.
pose proof Ready as(M&T&Hp&Lim&Base&Width&S8&Data).
destruct Data as(Half&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Before&Shape).
pose proof Lay as((B&NR&OR) &_&KR&_&Sz&Len&_).
assert(Low:w2n(Yx r)+88<=w2n hp)by lia.
assert(Min:2<=YcZ(table_arrays_at r))by(unfold YcZ;lia).
destruct Shape as[(_&Empty&_)|(_&root&tag& (Index&_))].
- rewrite YEN in OR.
pose proof(YlAF _ Width)as Le.
refine(N.le_trans _ _ _(YlAE s t _ _ _ _ ret k _ hp _(table_lanes r)rate M T Empty Head Hp Low Lim Len _ _ _ _ eq_refl Rate Run Work) (proj1(N.add_le_mono_r _ _ _)Le)).
all:try(unfold Yjs,YjC;intros d[->|[->| ->]]);change(dimword 64)with 18446744073709551616;nia.
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
rewrite word_mul_n2w in Tree.
assert(NZ:root<>n2w 0)by(intro E;specialize(Before root Top);rewrite E in Before;change(0<0<w2n next)in Before;lia).
refine(YlAA s t _ hp next _ _ _ _ _ pos _ root live tag value ret k _ _ r eq_refl eq_refl _ M T V Tree Top Root Head Hp Low Lim Min ltac:(lia)Lay(YlAC _ _ _ NZ)Run Work(table_lanes r)rate eq_refl Rate).
+exists s;auto.
+unfold Yky in Width;tauto.
Qed.
End QdUi.

Module QdUj.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Lemma YlAH n:Yky n ->YlAB n<=60718.
Proof. intros[[->|[->|[->| ->]]]| ->];vm_compute;discriminate. Qed.

Definition YlAI {F} root(start:state 64 F):=forall u,
reached root start(Yh guestFn_htab_set)u ->exists hp r,YK7 u hp r.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start YGX s ->mapped s ->12<=rate ->
evaluate(YGX,s)=(None,t) ->
source_work YI YGX s=Some k ->
k+rate*room t<=60728+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YbkO(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkC _ _ _ _ Run))]. }
destruct(P _(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(hp&row&Ready).
destruct(YZ7 _ _ _ Look)as(tab&key&val&_&T&K&V).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YaN YI(Yh guestFn_htab_set)en)as(j&J).
pose proof(YlAG en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(YlAH _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold YGX in Work;rewrite Ybb in Work;cbn[work_layer]in Work;unfold Yih in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkC _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(6+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.
End QdUj.

Module QdUk.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QxB QnU QdLI Qi6 QkJ QTQ QEM QbS QbW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
 
Import QdLJ.
Lemma key_budget F:@Ycm F YI(Yh guestFn_sk_make)1700.
Proof.
refine(YkSa[(strlit "memcpy",_)]20 _[strlit "addr";strlit "key"]_ _ _);[tables;exact(Y9Q F)|].
intros[|a[|b[|? ?]]]w kx L Hx;try discriminate L;clear L.
destruct a as[[?]|?|? ?],b as[[?]|?|? ?];unfold guestFn_sk_make;walk.
all:apply Hx;unfold after,YiE in*;change(w2n(n2w(a:=64)20))with 20 in*;change(w2n(n2w(a:=64)32))with 32 in*;lia.
Qed.
End QdUk.

Module QdUl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI QdUk QXb.
Definition YlAJ:=match Ykhd with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YlAK:=match YlAJ with Seq p _=>p|_=>Skip end.
Definition YlAL:=match YlAK with If e _ _=>e|_=>Const(n2w 0)end.
Definition mark_bind:=match YlAK with If _ p _=>p|_=>Skip end.
Definition mark_args:=match mark_bind with DecCall _ _ _ _(Call _ _ xs)=>xs|_=>[]end.
Definition YlAM:prog 64:=Call(Some(None,None))(strlit "htab_set")mark_args.
Lemma mark_shape:mark_bind=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");RField 1(Var Local(strlit "s"))]YlAM.
Proof. reflexivity. Qed.

Theorem YlAN {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start YlAM s ->mapped s ->12<=rate ->
evaluate(YlAM,s)=(None,t) ->
source_work YI YlAM s=Some k ->
k+rate*room t<=60728+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")mark_args(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkC _ _ _ _ Run))]. }
destruct(P _(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(hp&row&Ready).
destruct(YZ7 _ _ _ Look)as(tab&key&val&_&T&K&V).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YaN YI(Yh guestFn_htab_set)en)as(j&J).
pose proof(YlAG en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(YlAH _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold YlAM in Work;rewrite Ybb in Work;cbn[work_layer]in Work;unfold Yih in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkC _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(7+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.
Theorem YlAO {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start mark_bind s ->mapped s ->has_heap s ->12<=rate ->
evaluate(mark_bind,s)=(None,t) ->source_work YI mark_bind s=Some k ->
k+rate*room t<=62432+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite mark_shape in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "sk_make")[Var Local(strlit "addr");RField 1(Var Local(strlit "s"))]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_sk_make).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YlAM,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YlAM,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaN YI(Yh guestFn_sk_make)entry)as(j&J);rewrite J in W.
destruct(YaN YI YlAM cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YlAM cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(YlAN root start cont u h rate P C(YQ _ _ _ _ B M)Rate Q H).
pose proof(key_budget F entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YhK(Yh guestFn_sk_make)entry z _ eq_refl M Heap B eq_refl)))).
change(4+(j+h)+rate*room u<=62432+rate*room s);lia.
Qed.
End QdUl.

Module QdUm.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI.

Import QdUl QXb.
Lemma YlAP:YlAJ=Seq YlAK YbkX.
Proof. reflexivity. Qed.
Lemma YlAQ:YlAK=If YlAL mark_bind Skip.
Proof. reflexivity. Qed.
Lemma YlAR:Ykhd=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "inner");Var Local(strlit "i")]YlAJ.
Proof. reflexivity. Qed.
Lemma select_credit {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start YlAK s ->mapped s ->has_heap s ->12<=rate ->
evaluate(YlAK,s)=(None,t) ->source_work YI YlAK s=Some k ->
k+rate*room t<=62437+rate*room s.
Proof.
intros P A M Heap Rate E W;rewrite YlAQ in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s YlAL)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ mark_bind Skip s w G))as At.
destruct(negb _).
- rewrite<-Ybb in W.
destruct(YaN YI mark_bind s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YlAO root start s t j rate P At M Heap Rate E J).
change(5+j+rate*room t<=62437+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=62437+rate*room s);lia.
Qed.
Lemma YlAS {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start YlAJ s ->mapped s ->has_heap s ->12<=rate ->
evaluate(YlAJ,s)=(None,t) ->source_work YI YlAJ s=Some k ->
k+rate*room t<=62442+rate*room s.
Proof.
intros P A M Heap Rate E W;rewrite YlAP in A,E,W.
destruct(Ya4 _ _ _ _ E)as(u&L&R).
rewrite Ybb in W;cbn[work_layer]in W;rewrite L,<- !Ybb in W.
destruct(YaN YI YlAK s)as(j&J).
destruct(YaN YI YbkX u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Heap Rate L J).
pose proof(Ye6 Yvz Yy5 YbkX 4 eq_refl u _ _ h(YQ _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8S YbkX eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=62442+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start Ykhd s ->mapped s ->has_heap s ->12<=rate ->
evaluate(Ykhd,s)=(None,t) ->source_work YI Ykhd s=Some k ->
k+rate*room t<=62498+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YlAR in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "inner");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YlAJ,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YlAJ,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaN YI(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaN YI YlAJ cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YlAJ cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(YlAS root start cont u h rate P C(YQ _ _ _ _ B M) (proj2(YhK(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl))Rate Q H).
pose proof(Ye6 Yvz Yy5(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YhK(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=62498+rate*room s);lia.
Qed.
End QdUm.

Module QdUn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE Qa4 QJ Qgk Qfp.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Theorem paid_early_exit {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:Yb7 C root start body terminal ->
(forall s r t k,reached root start body s ->mapped s ->has_heap s ->
evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->
source_work YI body s=Some k ->k+C*room t<=price+C*room s) ->
(forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->
forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->
Yfx C s(While g body) (terminal+YI(While g body)+(YI(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaN YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[owed resumes]in X;
try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back(dec_clock s)_ u j(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H B ltac:(auto)J)as Stay;
change(room(dec_clock s))with(room s)in Stay;
destruct next as(m&smaller&next);
destruct(YaN YI(While g body)u)as[h Hw];
destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);
rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End QdUn.

Module QdUo.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI Qdl QcK QdUm QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition YlAT:=While scan_guard Ykhd.
Theorem scan_credit {F} root(start s:state 64 F)count rate:
YlAI root start ->reached root start YlAT s ->mapped s ->has_heap s ->12<=rate ->
Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->
Yfx rate s YlAT(Ykhf+4+62502*YF6 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=Ykhd).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\
exists i,Ya st index_key i/\ fuel=Ye5 count-Ye5 i).
refine(paid_early_exit rate root start scan_guard body Inv 62498 Ykhf _ _ _(YF6 count)s A M H _).
- apply YzW;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye6 F _ YLt _ _ Ykhg x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(Yio body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye5 i<Ye5 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yio body Falls _ _ _ B)|].
pose proof(YhS index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQ7 i 1(Ye5 count)Lt ltac:(rewrite N.add_0_r;unfold Ye5;apply N.mod_lt;discriminate))as Step.
exists(Ye5 count-Ye5(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybk bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdUo.

Module QdUp.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdUj QdUo QXb Qgk Qfp Qae.
Theorem YlAU {F} root(start s:state 64 F)inner count n:
reached root start YXc s ->YlAI root start ->has_heap s ->mapped s ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord inner]) ->
Yj s inner 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YXc(30+Ykhf+12*(1+w2n Yz)+62502*n+YMd).
Proof.
intros At P Heap M Name Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))Ykhd).
set(work:=Ykhf+4+62502*YF6 count+12*(1+w2n Yz)).
pose proof(Ykhj count n Le Small)as V.
assert(Exact:Qc9.YbL s YXc(declaration_work YXc(1+(work+YMd)))).
{ apply(YVP YXc s(1+(work+YMd)));intros v In.
pose proof In as Iv;cbn[eval]in In;rewrite Name in In;injection In as<-.
intros cap A.
assert(T:Ya(set_var(strlit "inner")(ValWord inner)s)(strlit "inner")inner)by(unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YsZ _ _ _ _ _ _ T Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)(set_var(strlit "inner")(ValWord inner)s))).
apply(YGU loop Ykhe work YMd entry M);[|exact(@Ye6 F _ YLt _ _ Ykhh)].
assert(R:reached root start YlAT entry).
{ unfold entry;eapply reached_child;[|apply seq_left_run with(q:=Ykhe)].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
eapply reached_child;[exact At|exact(dec_run _ One _ _ _ _ Iv eq_refl)]. }
assert(Q:Yfx 12 entry YlAT(Ykhf+4+62502*YF6 count)).
{ apply(scan_credit root start entry count 12 P R M Heap ltac:(lia));
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Q r t k E Ok W)as(B&_).
destruct Heap as(low&Floor);pose proof(YkgN low entry Floor);unfold work;lia. }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
first[change(declaration_work YXc(1+(work+YMd)))with(2+(5+(2+(1+(work+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(3+(5+(2+(1+(work+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(4+(5+(2+(1+(work+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(5+(5+(2+(1+(work+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(6+(5+(2+(1+(work+YMd)))))in B].

unfold work in*;lia.
Qed.
End QdUp.

Module QdUq.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI.

Lemma select_credit {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start item_if s ->mapped s ->12<=rate ->
evaluate(item_if,s)=(None,t) ->source_work YI item_if s=Some k ->
k+rate*room t<=60733+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YGX Skip s w G))as At.
destruct(negb _).
- rewrite<-Ybb in W.
destruct(YaN YI YGX s)as(j&J);rewrite J in W;injection W as<-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=60733+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=60733+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start YKH s ->mapped s ->12<=rate ->
evaluate(YKH,s)=(None,t) ->source_work YI YKH s=Some k ->
k+rate*room t<=60738+rate*room s.
Proof.
intros P A M Rate E W;rewrite YbkZ in A,E,W.
destruct(Ya4 _ _ _ _ E)as(u&L&R).
rewrite Ybb in W;cbn[work_layer]in W;rewrite L,<- !Ybb in W.
destruct(YaN YI item_if s)as(j&J).
destruct(YaN YI YbkX u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(Ye6 Yvz Yy5 YbkX 4 eq_refl u _ _ h(YQ _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8S YbkX eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=60738+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:
YlAI root start ->reached root start YBC s ->mapped s ->has_heap s ->12<=rate ->
evaluate(YBC,s)=(None,t) ->source_work YI YBC s=Some k ->
k+rate*room t<=60794+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YbkY in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YKH,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YKH,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaN YI(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaN YI YKH cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YKH cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YQ _ _ _ _ B M)Rate Q H).
pose proof(Ye6 Yvz Yy5(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YhK(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=60794+rate*room s);lia.
Qed.
End QdUq.

Module QdUr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI Qdl QcK QdUq QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YBC.
Theorem scan_credit {F} root(start s:state 64 F)count rate:
YlAI root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->
Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->
Yfx rate s union_scan(union_step+4+60798*YF6 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YBC).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\
exists i,Ya st index_key i/\ fuel=Ye5 count-Ye5 i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 union_step _ _ _(YF6 count)s A M H _).
- apply YzW;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye6 F _ YLt _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(Yio body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye5 i<Ye5 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yio body Falls _ _ _ B)|].
pose proof(YhS index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQ7 i 1(Ye5 count)Lt ltac:(rewrite N.add_0_r;unfold Ye5;apply N.mod_lt;discriminate))as Step.
exists(Ye5 count-Ye5(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybk bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdUr.

Module QdUs.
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
Import alignment.
Import QVD QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN Qaw8 Qaw9 QaI QAS QOI QlO Qax Qmy QaMa Qd3T Qap Qih Qck QFJ QdT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section UnionReady.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial(Yh guestFn_htab_union_into)start.
Hypothesis Src:Ya start(strlit "src")(Yx src).
Hypothesis Dst:Ya start(strlit "dst")(Yx dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yau src=Yau dst.
Hypothesis Unique:forall q,List.In q rows ->Yx dst<>Yx q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Theorem YlAV:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB start hp dst ->YcY start hp owns(dst::rows) ->
forall u,reached(Yh guestFn_htab_union_into)start(Yh guestFn_htab_set)u ->exists h r,YK7 u h r.
Proof.
intros H A Hi Strong G u R.
assert(Code:code start=Yi)by exact(YP _ _(proj1 M)_ _ Root).
assert(Seed:YeI7 start hp owns dst rows(Yl start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YU9 start(Yl start)hp owns _ eq_refl G). }
destruct(Yf8 YFF(fun _=>false)YIz(proj1 setter_incoming_checked)
(proj2 setter_incoming_checked)(Yh guestFn_htab_union_into)start u(Yh guestFn_htab_set)Code eq_refl eq_refl R eq_refl)
as(site&caller&At&Edge& [Bad|(fn&args&ls&rt&Name&Here&Enter&Eu)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(YbkS site args Here(YaT _ _(proj1 union_set_arguments_checked)_ _ _ _ Code(proj2 union_set_arguments_checked)At))as[-> ->].
pose proof(YbkM start(YeI7 start hp owns dst rows)Code
(YeI8 initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds)YGX caller Seed At eq_refl)
as(h&a&Hc&Ac& (Lo&Hh) &_&_&Group&_).
assert(Fr:Yl u=Yl(Yl caller))by(rewrite Eu;reflexivity).
pose proof(YU9(Yl caller)u h owns _ Fr Group)as Gu.
destruct(YbkT start u(Yx dst)Code Dst R)as(cl&key&val&_&T&_).
exists h,(YdA dst a);split;[exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root R))|split;[destruct dst;exact T|split;[|split;[exact Hh|exact(proj1(proj1 Gu _(or_introl eq_refl)))]]]].
unfold Yo;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord h));rewrite Fr;exact Hc.
Qed.
End UnionReady.

 
End QdUs.

Module QdUt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI Qdl QcK QdUq QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Import QdUr QxH Qa0Y Qae.
Definition union_allowance n:=union_step+14+60798*n+12*(1+w2n Yz).
Theorem union_credit_work {F}(s:state 64 F)src count n:
mapped s ->has_heap s ->YlAI YyF s ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YyF(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+60798*n+12*(1+w2n Yz)).
replace(union_allowance n)with(declaration_work YyF(1+(work+2)))
by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+60798*n+12*(1+w2n Yz));unfold work;lia).
apply(YVP YyF s(1+(work+2)));intros cap A.
pose proof(YsZ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGU union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye6 F _ YLt(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YyF s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yfx 12 entry union_scan(union_step+4+60798*YF6 count)).
{ apply(scan_credit YyF s entry count 12 P At M H ltac:(lia));
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(Ykhj count n Le Small).
destruct H as(low&Floor);pose proof(YkgN low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import QVD QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN Qaw8 Qaw9 QaI QAS QOI QlO Qax Qmy QaMa Qd3T Qap Qih Qck QFJ QdT.

Import QdUs.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:
mapped initial ->reached QG.entry_call initial YyF s ->
Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->
List.In src rows ->Yau src=Yau dst ->
(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaB s hp dst ->YcY s hp owns(dst::rows) ->
Yj s(Yx src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YyF(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yx src)count n(path_mapped _ _ _ _ M R)_
(YlAV initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdUt.

Module QdUu.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QoX Qel QdNJ QbE7 QawQ QawP Qb8q Qc53 Qc54 Qb8w Qb8t Qb8u Qb8s Qvw QoK QawM QdZ QlO Qasc Quf Q21 QXb QdNI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation YBO:=(Yh guestFn_htab_union_into).
Import Qa2 Qaa Qao QdUt QdNK Qc9.

Import Qb06 QaR Qmy QdUj.
Theorem mark_ready {F} (s u:state 64 F)bs tx msg fence first owns:
mapped s ->reached YLn s(Yh guestFn_htab_set)u ->
Y7 u bs tx msg fence first owns ->exists h q,YK7 u h q.
Proof.
intros M A(h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&Ts&_&Bind&_&Grp&_).
destruct(Y0H s u tx(proj1 M)A Ts)as(tab&key&_&Cell&T&_).
set(spec:=Build_record_table 24 52 56 32).
assert(In:List.In spec tx_rows)by(unfold spec,tx_rows;cbn;tauto).
destruct(Ybl u tx _ fresh spec Bind In)as(pre&q&post& -> & (_&Field) &_).
change(Yj u tx 24=Word(Yx q))in Field;rewrite Cell in Field;injection Field as ->.
exists h,q;split;[exact(path_mapped _ _ _ _ M A)|split;[exact T|split;[exact Ptr|split;[exact Hi|]]]].
refine(proj1(proj1 Grp q _)).
apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity.
Qed.
End QdUu.

Module QTW.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdUj QdUo QXb Qgk Qfp Qae QdUp.
Definition YlAW n:=68000000000000+62502*n+12*(1+w2n Yz).
Theorem YlAX {F}(s:state 64 F)n:
YlAI YLn s ->has_heap s ->mapped s ->Ykhn s n ->n<2^63 ->Qc9.YbL s YLn(YlAW n).
Proof.
intros P Heap M(tx&outer&addr&Ts&Slot&Addr&Values)Small.
set(scan:=30+Ykhf+12*(1+w2n Yz)+62502*n+YMd).
assert(Exact:Qc9.YbL s YLn(5+(YI Ykhb+(get_price+(1+(7+scan)))))).
{ apply(Ykhk s(strlit "outer")One(Yba(strlit "ts")32)Ykhb);intros v V.
assert(v=ValWord outer)as ->.
{ cbn[Yba Yfn eval extra.OPT_MMAP]in V;rewrite Ts in V;change(mem_load One(tx+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in V.
rewrite(proj1 WORD_ADD_0)in V;cbn[mem_load mem_load_f]in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Slot;rewrite Slot in V;injection V as<-;reflexivity. }
set(en:=set_var(strlit "outer")(ValWord outer)s).
assert(O:Ya en(strlit "outer")outer)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya en(strlit "addr")addr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Entry:forall body ls rt,QJ.entry_call en(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]body ls rt ->
body=Yh guestFn_htab_get/\rt=Comb[One;One] /\FLOOKUP ls(strlit "t")=Some(ValWord outer) /\FLOOKUP ls(strlit "key")=Some(ValWord addr)).
{ intros body ls rt(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite O,A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code en)with(code s)in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as<- <- <-;repeat split;reflexivity. }
change Ykhb with(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_rest).
apply(Ykhl _ _ _ _ _ get_price(1+(7+scan))en M).
- intros body ls rt E;destruct(Entry body ls rt E)as(-> &_).
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
intros r t k Run Ok W;exact(@YLt F _ _ _ _ _ Fn Ykhr(set_locals ls(dec_clock en))r t k M Run Ok W).
- intros body ls rt v u E Run Shape;destruct(Entry body ls rt E)as(-> & -> &Lt&Lk).
set(st:=set_locals ls(dec_clock en))in*.
pose proof(Yyj st u v(proj1 M)Run)as Fr;change(Yl st)with(Yl s)in Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
set(af:=set_var(strlit "m")v(set_locals(locals en)u)).
assert(Name:FLOOKUP(locals af)(strlit "m")=Some v)by(unfold af;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change destroy_rest with(Seq destroy_guard YXc).
apply(YsB af destroy_guard YXc 7 scan).
+intros r t k Ru Ok W;exact(@Ye6 F _ YLt _ _ Ykhs af r t k Mu Ru Ok W).
+intros w Go;destruct(YLz st u v Run)as[Miss|(x&val&_&_&Hit)].
*exfalso;rewrite Miss in Name;exact(Ykhq af w Name Go).
*destruct(YH2 v Shape)as(flag&value&Pair);pose proof Hit as Both;rewrite Pair in Both;injection Both as _ Value;subst val.
assert(Found:evaluate(Yh guestFn_htab_get,st)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),u))by(rewrite<-Hit;exact Run).
destruct(Ykht s af n value Fr(YND st u outer addr value _(proj1 M)Lt Lk Values Found))as(c&G&Le).
rewrite Hit in Name;pose proof(Ykhp af w value Name Go)as ->.
assert(R:reached YLn s YXc af).
{ eapply reached_child;[|exact(seq_right_run destroy_guard _ af af Go)].
eapply reached_child;[|exact(continuation_run(strlit "m")_ _ _ destroy_rest en _ _ _ _ _ E Run Shape Shape)].
eapply reached_child;[apply reached_root|exact(dec_run _ One _ _ _ _ V eq_refl)]. }
assert(Haf:has_heap af)by(change(has_heap(Yl u));rewrite Fr;exact Heap).
exact(YlAU YLn s af value c n R P Haf Mu Name G Le Small). }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B;unfold scan,YlAW in*.
change(YI Ykhb)with 3 in B||(let x:=eval vm_compute in(YI Ykhb)in change(YI Ykhb)with x in B).
unfold get_price,YMd,Ykhf in*;lia.
Qed.
Import QdUu Q21 Qw2 QaR.
Definition Yn7:=YlAW inner_limit.
Theorem YlAY {F}(s:state 64 F)tx hp log key outer prior addr:
mapped s ->YmG s tx hp log key outer prior ->Ya s(strlit "addr")addr ->
(forall u,reached YLn s(Yh guestFn_htab_set)u ->
exists bs tx' msg fence first owns,Y7 u bs tx' msg fence first owns) ->
Qc9.YbL s YLn Yn7.
Proof.
intros M D A Sites.
refine(YlAX s inner_limit _ _ M(YklY s tx hp log key outer prior addr D A)eq_refl).
- intros u R;destruct(Sites u R)as(bs&tx' &msg&fence&first&owns&G).
exact(mark_ready s u bs tx' msg fence first owns M R G).
- destruct D as(_&_&_&_&H&Hi&_);exists 0,hp;split;[exact H|lia].
Qed.
End QTW.

Module QCH.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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

Import Qpb QtV QxZ Qfp QsZ QQp.


Import QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM.

Import QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP.
Definition YoL:=(strlit "destroy_storage",Yn7)::List.tl Yie.


Definition dispatch_quote:=let m:=Ydo YoL in YFs round_rate m(split_rows m)split_all.

Definition mark_flat:N:=3939428576834312937.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Definition mark_select:N:=3939428576834313068.
Lemma mark_select_ok:paid_quote(YaX(Ydo YoL)) [(dispatch_name,mark_flat)]YfU=Some mark_select.
Proof. vm_cast_no_check(eq_refl(Some mark_select)). Qed.
Local Opaque walk known Ydo Yg4.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Ydo gs in YFs round_rate m(split_rows m)split_all=Some q) ->
List.Forall(YbV root start)gs ->
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
Yb7 round_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _(Ylj _ _ _ G)_ Check).
unfold split_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykku _ _ _ _ G)].
Qed.
End QCH.

Module Qtl.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition evm_tag:mlstring:=strlit "EvmErr".
Definition alive(r:option(panSem.result 64)):bool:=match r with Some(Exception tag _)=>YgZ tag evm_tag|_=>resumes r end.
Lemma YlAZ r:alive r=true ->resumes r=true.
Proof. destruct r as[[]|];cbn;intro H;first[exact H|reflexivity]. Qed.
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Definition YfJ s p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->alive r=true ->
k+C*room t<=b+C*room s/\has_heap t.
Lemma YlAa s p b:Yfx C s p b ->YfJ s p b.
Proof.
intros P r t k E Nt W A;destruct(P r t k E Nt W)as(X&Y);pose proof(YlAZ r A)as R;unfold owed in X;rewrite R in X;exact(conj X(Y R)).
Qed.
Lemma YlAb s t p b:evaluate(p,s)=(None,t) ->YfJ s p b ->Yfx C s p b.
Proof.
intros E P r u k E' Nt W;rewrite E in E';injection E' as<- <-;destruct(P None t k E ltac:(discriminate)W eq_refl)as(X&Y);split;[exact X|intros _;exact Y].
Qed.
Lemma YuC s p a b:YfJ s p a ->a<=b ->YfJ s p b.
Proof. intros P L r t k E Nt W A;destruct(P r t k E Nt W A)as(X&Y);split;[lia|exact Y]. Qed.
Lemma YlAc s key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->YfJ(set_var key v s)q n) ->YfJ s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W A;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;discriminate A].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;discriminate A].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J A)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+C*room z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma Yub s p q a b:YfJ s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->YfJ u q b) ->YfJ s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W A;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J A)as(X&Y);injection W as<-;split;[change(1+j+C*room u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J eq_refl)as(X&Y).
destruct(Q u eq_refl Y _ _ _ E Nt Hw A)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+C*room t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YlAd s e p q n:(forall w,eval s e=Some(ValWord w) ->YfJ s(if negb(bool_decide(w=n2w 0))then p else q)n) ->YfJ s(If e p q) (YI(If e p q)+n).
Proof.
intros P r t k E Nt W A;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;discriminate A].
rewrite<-?Ybb in W;specialize(P w eq_refl).
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
- destruct(YaN YI q s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ E Nt J A)as(X&Y);split;[lia|exact Y].
- destruct(YaN YI p s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ E Nt J A)as(X&Y);split;[lia|exact Y].
Qed.
Lemma YOX s key sh f args q a b:mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->YfJ(set_locals ls(dec_clock s))body a) ->
(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YfJ en q b) ->
YfJ s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros M P Q r t k E good W A.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection E as<- <-;first[discriminate A|
destruct(Bd _ _ _ B Good J A)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X;injection W as<-;split;[change(room(empty_locals z))with(room z);nia|exact Y]]].
destruct(Bd _ _ _ B Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;
destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe good Hw A)as(X2&Y2);
change(room entry)with(room z)in X2 end.
injection W as<-;split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room y)end;nia|exact Y2].
Qed.
 
Lemma Y2n gap s key sh f args q a b:mapped s ->has_heap s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->Qc9.YbL(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z<=room s ->room z+gap<=room s) ->
(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YfJ en q b) ->
YfJ s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*gap))).
Proof.
intros M H P Ok Less Q r t k E good W A.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YhK _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection E as<- <-;first[discriminate A|
injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);injection W as<-;split;[nia|exact Y]]].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd U)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;
destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe good Hw A)as(X2&Y2);
change(room entry)with(room z)in X2 end.
injection W as<-;split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room y)end;clear -X X2 Lt;assert(C*room z+C*gap<=C*room s)by nia;lia|exact Y2].
Qed.
Lemma alive_call s kind f args a b:mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->YfJ(set_locals ls(dec_clock s))body a) ->YhI(panLang.Call kind f args)=true ->
(forall dst tag key h,kind=Some(dst,Some(tag,(key,h))) ->tag=evm_tag) ->
(forall dst tag key h en,kind=Some(dst,Some(tag,(key,h))) ->child_run(panLang.Call kind f args)s h en ->mapped en ->has_heap en ->YfJ en h b) ->
YfJ s(panLang.Call kind f args) (YI(panLang.Call kind f args)+(a+b)).
Proof.
intros M P Pure Tg Hd r t k E good W A.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;
try solve[injection E as<- <-;discriminate A].
- destruct(Bd _ _ _ B Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(W0:Some(YI(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;discriminate A|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room z)end;nia|exact Y]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|discriminate A].
destruct Y as(low&Al);destruct kd.
+split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room z)end;nia|exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold YhI in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[Yayz]in D;apply bool_decide_spec in D;congruence. }
destruct(YkgM low z Al)as(hp&Hp&Rz).
lazymatch goal with|-_+C*room ?u<=_/\ _=>assert(Au:YaJ(w2n hp)(globals u))by
(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);
pose proof(YkgN _ u Au)as Ru end.
split;[nia|eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;
try solve[injection E as<- <-;destruct(Bd _ _ _ B Good J A)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X;injection W as<-;split;[change(room(empty_locals z))with(room z);nia|exact Y]].
pose proof(Tg _ _ _ _ eq_refl)as T0;subst label.
destruct(bool_decide(eid=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst eid|
injection E as<- <-;destruct(Bd _ _ _ B Good J A)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X;injection W as<-;split;[change(room(empty_locals z))with(room z);nia|exact Y]].
destruct(Bd _ _ _ B Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct(FLOOKUP(eshapes s)evm_tag)as[shape|]eqn:Sh;[|injection E as<- <-;discriminate A].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|injection E as<- <-;discriminate A].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?Ybb in W.
lazymatch type of E with evaluate(_,?entry)=_=>
destruct(YaN YI handler entry)as[h Hw];
destruct(Hd _ _ _ _ entry eq_refl(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V)Mz Y _ _ h E good Hw A)as(X2&Y2);
change(room entry)with(room z)in X2;
change(source_work YI handler entry)with(source_work YI handler entry)in W;rewrite Hw in W end.
injection W as<-;split;[nia|exact Y2].
Qed.
Lemma YlAe s p q a b:mapped s ->has_heap s ->floor_ok p=true ->Qc9.YbL s p a ->
(forall u,evaluate(p,s)=(None,u) ->room u+1<=room s) ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->YfJ u q b) ->YfJ s(Seq p q) (1+(a+(b-C))).
Proof.
intros M H Ok P Less Q r t k E Nt W A;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J)as Le;injection W as<-.
destruct(YhK p s u _ Ok M H L(YlAZ _ A))as(U&Y);split;[change(1+j+C*room u<=1+(a+(b-C))+C*room s);nia|exact Y].
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X.
destruct(YhK p s u _ Ok M H L eq_refl)as(_&Hu);pose proof(Less u eq_refl)as Lt.
destruct(Q u eq_refl Hu _ _ _ E Nt Hw A)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+C*room t<=1+(a+(b-C))+C*room s);nia|exact Y2].
Qed.
Lemma YHw s p b:floor_ok p=true ->mapped s ->has_heap s ->Qc9.YbL s p b ->YfJ s p b.
Proof. intros Ok M H B;exact(YlAa _ _ _(YIf C s p b Ok M H B)). Qed.
Lemma YlAf s tag e:YgZ tag evm_tag=false ->YfJ s(panLang.Raise tag e)0.
Proof.
intros Ne r t k E Nt W A;exfalso;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;first[discriminate A|cbn in A;congruence].
Qed.
End Rules.
End Qtl.

Module QAG.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Open Scope N_scope.
Import Qpb.

Local Opaque evaluate Yi source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma at_grow gap s key sh f args q a b:mapped s ->has_heap s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->Qc9.YbL(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yfx C en q b) ->
Yfx C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*gap))).
Proof.
intros M H P Ok Less Q r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YhK _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);clear -X X2 Lt;assert(C*room z+C*gap<=C*room s)by nia;lia|exact Y2].
Qed.
End Rules.
Definition alloc_name:mlstring:=strlit "alloc".
Lemma alloc_decl:FLOOKUP Yi alloc_name=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_less {F} gap(s:state 64 F)e n body ls rt v z:mapped s ->has_heap s ->eval s e=Some(ValWord n) ->gap<=w2n n ->
QJ.entry_call s alloc_name[e]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s.
Proof.
intros M H Ev Pos(vs&Args&L&Ck)E;cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine((fun Q=>_)(QdSH.alloc_takes _ z n v(M:mapped(set_locals _(dec_clock s)))H _ E)).
- destruct Q as[Q _];match type of Q with _<=room ?x=>change(room x)with(room s)in Q end;lia.
- unfold Ya;cbn;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(YIp T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
 
Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint grow fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
|Dec x _ e q=>plus(Some(YI p)) (grow fuel(setr x(range l e)l)q)
|Seq a b=>plus(Some 1) (plus(flat_at l a) (grow fuel(behind a l)b))
|DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YI p)) (plus(call_part f args l)
(match args with[e]=>if andb(YgZ f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else grow fuel(rdrop x l)q
|_=>grow fuel(rdrop x l)q end))else None
|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YDb root start f args out.
Hypothesis Xs:YJ2 root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(Ykkn p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(Ykko a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(YeO x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem grow_ok fuel:forall p l n(s:state 64 F),grow fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yfx C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yfx C s q m).
{ intros q m Qm Rq;destruct(Y2T T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YIf C s q m Ok M H B). }
destruct p;cbn[grow]in Q;try exact(Fl _ _ Q Re).
- apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YQ _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yfx C s(DecCall y sh f args ?q)_=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qc9.YbL(set_locals ls(dec_clock s))body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;
exact(proj1(Y1H root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];
assert(Pl:grow fuel(rdrop y l)q=Some b ->Yfx C s(DecCall y sh f args q) (YI(DecCall y sh f args q)+(a+b)));
[intro Qp;apply Ykkk;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with YgZ ?f _=_=>destruct(YeO f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply(at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less(fst(flat(range l e)))s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(Y2T T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YIf C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QAG.

Module QdUv.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG Qtl.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Inductive fact:=Wd|NZ|K(c:word 64).
Definition key:=(mlstring*option N)%type.
Definition zenv:=list(key*fact).
Definition cost:=option N.
Definition kexp(k:key):exp 64:=match k with(x,None)=>Var Local x|(x,Some i)=>RField i(Var Local x)end.
Definition vfact(f:fact) (v:panSem.v 64):Prop:=match f with Wd=>exists w,v=ValWord w|NZ=>exists w,v=ValWord w/\w<>n2w 0|K c=>v=ValWord c end.
Definition holds {F} (l:zenv) (s:state 64 F):=forall k f v,List.In(k,f)l ->eval s(kexp k)=Some v ->vfact f v.
Definition ieqb(a b:option N):bool:=match a,b with None,None=>true|Some x,Some y=>x=?y|_,_=>false end.
Definition keqb(a b:key):bool:=andb(YgZ(fst a) (fst b)) (ieqb(snd a) (snd b)).
Definition weqb(a b:word 64):bool:=w2n a=?w2n b.
Lemma YlAg a b:keqb a b=true ->a=b.
Proof.
destruct a as[x i],b as[y j];unfold keqb;cbn[fst snd];intro H;apply andb_true_iff in H as[A B].
destruct(YeO x y)as[->|];[|discriminate A];destruct i,j;try discriminate B;[apply N.eqb_eq in B;subst|];reflexivity.
Qed.
Lemma YlAh a b:weqb a b=true ->a=b.
Proof. unfold weqb;intro H;apply N.eqb_eq in H;exact(proj1(w2n_11 _ _)H). Qed.
Lemma YlAi a b:weqb a b=false ->a<>b.
Proof. unfold weqb;intros H ->;rewrite N.eqb_refl in H;discriminate H. Qed.
Definition better(f g:fact):bool:=match f,g with _,Wd=>false|Wd,_=>true|NZ,K _=>true|_,_=>false end.
Fixpoint look(l:zenv)k:option fact:=match l with[]=>None|(a,f)::r=>if keqb a k then match look r k with Some g=>if better f g then Some g else Some f|None=>Some f end else look r k end.
Lemma YlAj l k f:look l k=Some f ->List.In(k,f)l.
Proof.
revert f;induction l as[|[a g]r IH];intros f Q;cbn[look]in Q;[discriminate Q|].
destruct(keqb a k)eqn:E;[|right;exact(IH _ Q)].
apply YlAg in E;subst a;destruct(look r k)as[h|];[destruct(better g h)|];injection Q as<-;first[right;exact(IH _ eq_refl)|left;reflexivity].
Qed.
Definition keyof(e:exp 64):option key:=match e with Var Local x=>Some(x,None)|RField i(Var Local x)=>Some(x,Some i)|_=>None end.
Lemma YlAk e k:keyof e=Some k ->e=kexp k.
Proof. destruct e as[ |[]x| |i[ |[]x| | | | | | | | | | | | | |]| | | | | | | | | | | |];try discriminate;intros[= <-];reflexivity. Qed.
Definition ef(l:zenv) (e:exp 64):option fact:=match e with panLang.Const w=>Some(K w)|panLang.Load One _=>Some Wd|_=>match keyof e with Some k=>look l k|None=>None end end.
Definition killx x(l:zenv):zenv:=List.filter(fun a=>negb(YgZ(fst(fst a))x))l.
Definition YlAl(e:exp 64):option(bool*key*word 64):=match e with
|Cmp asm.Equal a(panLang.Const c)=>option_map(fun k=>(true,k,c)) (keyof a)
|Cmp asm.NotEqual a(panLang.Const c)=>option_map(fun k=>(false,k,c)) (keyof a)|_=>None end.
Definition rf e(b:bool) (l:zenv):zenv:=match YlAl e with Some(pos,k,c)=>if Bool.eqb pos b then(k,K c)::l else if weqb c(n2w 0)then(k,NZ)::l else l|None=>l end.
Definition gk e(l:zenv):option bool:=match YlAl e with Some(pos,k,c)=>match look l k with
|Some(K d)=>Some(Bool.eqb pos(weqb d c))|Some NZ=>if weqb c(n2w 0)then Some(negb pos)else None|_=>None end|None=>None end.
Section Facts.
Context {F:Type}.
Implicit Types s t:state 64 F.
Lemma ef_ok l s e f v:holds l s ->ef l e=Some f ->eval s e=Some v ->vfact f v.
Proof.
intros H Q E;unfold ef in Q.
assert(Dflt:match keyof e with Some k=>look l k|None=>None end=Some f ->vfact f v).
{ destruct(keyof e)as[k|]eqn:Ke;[|discriminate];intro L;apply YlAk in Ke;subst e;exact(H k f v(YlAj _ _ _ L)E). }
destruct e;try exact(Dflt Q).
- injection Q as<-;cbn[eval]in E;injection E as<-;reflexivity.
- destruct s0;try exact(Dflt Q);injection Q as<-;cbn[eval]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;cbn[mem_load mem_load_f]in E;destruct(classical_dec _)in E;[|discriminate E].
destruct(memory s w)eqn:Mw;try discriminate E;injection E as<-;eexists;reflexivity.
Qed.
Lemma YlAm s t x i:FLOOKUP(locals s)x=FLOOKUP(locals t)x ->eval s(kexp(x,i))=eval t(kexp(x,i)).
Proof. intro E;destruct i;cbn[kexp eval];rewrite E;reflexivity. Qed.
Lemma YlAn l s t x:holds l s ->(forall y,y<>x ->FLOOKUP(locals t)y=FLOOKUP(locals s)y) ->holds(killx x l)t.
Proof.
intros H Q[y i]f v I E;unfold killx in I;apply List.filter_In in I as[I Ne];cbn[fst]in Ne.
destruct(YeO y x)as[->|Dy];[discriminate Ne|].
rewrite(YlAm t s y i(Q y Dy))in E;exact(H _ _ _ I E).
Qed.
Lemma YlAo l s t:locals t=locals s ->holds l s ->holds l t.
Proof. intros Q H[y i]f v I E;rewrite(YlAm t s y i ltac:(rewrite Q;reflexivity))in E;exact(H _ _ _ I E). Qed.
Lemma holds_cons l s k f:holds l s ->(forall v,eval s(kexp k)=Some v ->vfact f v) ->holds((k,f)::l)s.
Proof. intros H Q k' f' v[[= <- <-]|I]E;[exact(Q v E)|exact(H _ _ _ I E)]. Qed.
Lemma YlAp s e pos k c w:YlAl e=Some(pos,k,c) ->eval s e=Some(ValWord w) ->
exists d,eval s(kexp k)=Some(ValWord d) /\(w<>n2w 0<->(if pos then d=c else d<>c)).
Proof.
intros Q E;destruct e as[ | | | | | | | | | | |op a b| | | |];try discriminate Q;cbn[YlAl]in Q.
destruct op;try discriminate Q;destruct b as[z| | | | | | | | | | | | | | |];try discriminate Q;destruct(keyof a)as[k0|]eqn:Ke;try discriminate Q;injection Q as<- <- <-;
apply YlAk in Ke;subst a;cbn[eval]in E;destruct(eval s(kexp k0))as[[[d]| |]|];try discriminate E;exists d;(split;[reflexivity|]);injection E as<-;cbn[word_cmp];
(destruct(bool_decide(d=z))eqn:B;[apply bool_decide_spec in B|assert(d<>z)by(intro X;pose proof(proj2(bool_decide_spec(d=z))X);congruence)]);cbn[negb];
split;intro X;try assumption;try congruence;try(intro Y;vm_compute in Y;discriminate Y);try(exfalso;apply X;reflexivity).
Qed.
Lemma rf_ok l s e w:holds l s ->eval s e=Some(ValWord w) ->holds(rf e(negb(bool_decide(w=n2w 0)))l)s.
Proof.
intros H E;unfold rf;destruct(YlAl e)as[[[pos k]c]|]eqn:G;[|exact H].
destruct(YlAp s e pos k c w G E)as(d&D&T).
destruct(bool_decide(w=n2w 0))eqn:B;cbn[negb].
- apply bool_decide_spec in B;destruct pos;cbn[Bool.eqb].
+destruct(weqb c(n2w 0))eqn:Z;[|exact H];apply YlAh in Z;subst c;apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;exists d;split;[reflexivity|intro X;apply(proj2 T X B)]].
+apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;cbn[vfact];destruct(classic(d=c))as[->|N0];[reflexivity|destruct(proj2 T N0 B)]].
- assert(Nw:w<>n2w 0)by(intro X;pose proof(proj2(bool_decide_spec(w=n2w 0))X);congruence);destruct pos;cbn[Bool.eqb].
+apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;cbn[vfact];rewrite(proj1 T Nw);reflexivity].
+destruct(weqb c(n2w 0))eqn:Z;[|exact H];apply YlAh in Z;subst c;apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;exists d;split;[reflexivity|exact(proj1 T Nw)]].
Qed.
Lemma gk_ok l s e w b:holds l s ->eval s e=Some(ValWord w) ->gk e l=Some b ->negb(bool_decide(w=n2w 0))=b.
Proof.
intros H E Q;unfold gk in Q;destruct(YlAl e)as[[[pos k]c]|]eqn:G;[|discriminate Q].
destruct(YlAp s e pos k c w G E)as(d&D&T);destruct(look l k)as[f|]eqn:L;[|discriminate Q].
pose proof(H k f _(YlAj _ _ _ L)D)as V.
assert(R:forall P:Prop,(w<>n2w 0<->P) ->(P ->negb(bool_decide(w=n2w 0))=true) /\(~P ->negb(bool_decide(w=n2w 0))=false)).
{ intros P I;split;intro X;destruct(bool_decide(w=n2w 0))eqn:B;try reflexivity;exfalso.
- apply bool_decide_spec in B;exact(proj2 I X B).
- apply X,(proj1 I);intro Y;pose proof(proj2(bool_decide_spec(w=n2w 0))Y);congruence. }
destruct f as[| |x];[discriminate Q| |].
- destruct(weqb c(n2w 0))eqn:Z;[|discriminate Q];injection Q as<-;apply YlAh in Z;subst c;destruct V as(y& [= <-] &Ny).
destruct pos;cbn[negb];[apply(proj2(R _ T));exact Ny|apply(proj1(R _ T));exact Ny].
- injection Q as<-;cbn[vfact]in V;injection V as ->;destruct(weqb x c)eqn:Z.
+apply YlAh in Z;subst x;destruct pos;cbn[Bool.eqb];[apply(proj1(R _ T));reflexivity|apply(proj2(R _ T));intro X;apply X;reflexivity].
+apply YlAi in Z;destruct pos;cbn[Bool.eqb];[apply(proj2(R _ T));exact Z|apply(proj1(R _ T));exact Z].
Qed.
 
Definition through(d:exp 64):option key:=match d with Op asm.Add[a;panLang.Const c]=>if w2n c<?2701131776 then keyof a else None|_=>None end.
Definition stored(l:zenv)d e:zenv:=match through d,ef l e with Some k,Some _=>(k,NZ)::l|_,_=>l end.
Lemma YlAq l s t d e:mapped s ->holds l s ->evaluate(panLang.Store d e,s)=(None,t) ->locals t=locals s/\holds(stored l d e)t.
Proof.
intros M H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s d)as[[[a]| |]|]eqn:Ed;try discriminate E;destruct(eval s e)as[v|]eqn:Ee;[|discriminate E].
destruct(mem_stores a(flatten v) (memaddrs s) (memory s))as[m|]eqn:Ms;[|discriminate E];injection E as<-.
split;[reflexivity|].
apply(YlAo _ s);[reflexivity|].
unfold stored;destruct(through d)as[k|]eqn:Td;[|exact H];destruct(ef l e)as[f|]eqn:Fe;[|exact H].
apply holds_cons;[exact H|intros u U].
pose proof(ef_ok l s e f v H Fe Ee)as V.
assert(Wv:exists w,v=ValWord w)by(destruct f;[exact V|destruct V as(w& -> &_);eauto|cbn in V;eauto]);destruct Wv as(w& ->).
change(flatten(ValWord w))with[panSem.Word w]in Ms;cbn[mem_stores]in Ms;unfold mem_store in Ms.
destruct(classical_dec _)as[Dom|]in Ms;[|discriminate Ms].
rewrite(proj2 M)in Dom;pose proof(proj1(QyJ.YkOK a Dom))as Low.
destruct d as[ | | | | | | | | |op es| | | | | |];try discriminate Td;cbn[through]in Td;destruct op;try discriminate Td.
destruct es as[|a0[|[c| | | | | | | | | | | | | | |] [|]]];try discriminate Td.
destruct(N.ltb_spec(w2n c)2701131776)as[Sm|];[|discriminate Td];apply YlAk in Td;subst a0.
cbn[eval extra.OPT_MMAP]in Ed;rewrite U in Ed.
destruct u as[[x]| |];try(cbn in Ed;discriminate Ed);cbn in Ed;injection Ed as<-;exists x;split;[reflexivity|intros ->].
rewrite ?WORD_ADD_0 in Low;cbn in Low;lia.
Qed.
End Facts.
End QdUv.

Module QdUw.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG Qtl.

Import QdUv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition addc(c:cost)n:cost:=option_map(fun x=>x+n)c.
Definition addo(c d:cost):cost:=match c,d with Some x,Some y=>Some(x+y)|_,_=>None end.
Definition within(c:cost)B:bool:=match c with Some x=>x<=?B|None=>false end.
Definition spec:=(cost*cost)%type.
Definition zeroish(v:panSem.v 64):Prop:=v=ValWord(n2w 0) \/v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Definition nzw(l:zenv)e:bool:=match ef l e with Some NZ=>true|Some(K c)=>negb(weqb c(n2w 0))|_=>false end.
Definition rnz(l:zenv)e:bool:=match e with panLang.RStruct[a;b]=>orb(nzw l a) (nzw l b)|panLang.RStruct _=>false|_=>nzw l e end.
Definition posts(sp:spec)sh x(l:zenv) (c:cost):list(zenv*cost):=let l':=killx x l in let f:=addo c(fst sp)in
match snd sp with None=>[(l',f)]|Some z=>match sh with
|One=>[(((x,None),K(n2w 0))::l',addc c z);(((x,None),NZ)::l',f)]
|Comb[One;One]=>[(((x,Some 0),K(n2w 0))::((x,Some 1),K(n2w 0))::l',addc c z);(((x,Some 0),NZ)::l',f);(((x,Some 1),NZ)::l',f)]
|_=>[(l',f)]end end.
Fixpoint every {A B} (g:A ->option(list B)) (xs:list A):option(list B):=match xs with[]=>Some[]|a::r=>match g a,every g r with Some x,Some y=>Some(List.app x y)|_,_=>None end end.
Definition infact(l:zenv) (a:key*fact):bool:=match look l(fst a),snd a with
|Some NZ,NZ=>true|Some(K c),NZ=>negb(weqb c(n2w 0))|Some(K c),K d=>weqb c d|_,_=>false end.
Definition inJ(J:list zenv)l:bool:=List.existsb(fun j=>List.forallb(infact l)j)J.
Section Walk.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Section Loop.
Variable W:zenv ->cost ->option(list(zenv*cost)).
Variable e:exp 64.
Variable st:N.
Definition jexits:list(zenv*cost):=List.map(fun j=>(rf e false j,None)) (List.filter(fun j=>match gk e j with Some true=>false|_=>true end)J).
Definition stable:bool:=List.forallb(fun j=>match gk e j with Some false=>true|_=>match W(rf e true j)None with Some ps=>List.forallb(fun b=>inJ J(fst b))ps|None=>false end end)J.
Fixpoint unroll(u:nat) (l:zenv) (c:cost):option(list(zenv*cost)):=match u with O=>None|S u=>
let c1:=addc c st in let stop:=(rf e false l,c1)in match gk e l with Some false=>Some[stop]|g=>
match W(rf e true l)c1 with None=>None|Some ps=>
option_map(fun xs=>match g with None=>stop::xs|_=>xs end) (every(fun b=>if inJ J(fst b)then Some jexits else unroll u(fst b) (snd b))ps)end end end.
End Loop.
Fixpoint zw fuel(l:zenv) (c:cost) (p:prog 64):option(list(zenv*cost)):=match fuel with O=>None|S fuel=>let c1:=addc c(YI p)in match p with
|panLang.Skip=>Some[(l,c1)]
|Dec x _ e q=>let l':=killx x l in option_map(List.map(fun a=>(killx x(fst a),snd a))) (zw fuel(match ef l e with Some f=>((x,None),f)::l'|None=>l' end)c1 q)
|Assign Local x e=>let l':=killx x l in Some[(match ef l e with Some f=>((x,None),f)::l'|None=>l' end,c1)]
|Assign Global _ _=>Some[(l,c1)]
|panLang.Store d e=>Some[(stored l d e,c1)]
|Seq a b=>match zw fuel l c1 a with None=>None|Some ps=>every(fun x=>zw fuel(fst x) (snd x)b)ps end
|If e a b=>match gk e l with Some true=>zw fuel(rf e true l)c1 a|Some false=>zw fuel(rf e false l)c1 b
|None=>match zw fuel(rf e true l)c1 a,zw fuel(rf e false l)c1 b with Some x,Some y=>Some(List.app x y)|_,_=>None end end
|While e q=>let W:=fun l c=>zw fuel l c q in if stable W e then unroll W e(YI p)5 l c else None
|panLang.Raise _ _=>Some[]
|panLang.Return e=>if orb(rnz l e) (within c1 B)then Some[]else None
|DecCall x sh f _ q=>match every(fun a=>zw fuel(fst a) (snd a)q) (posts(G f)sh x l c1)with Some ps=>Some(List.map(fun a=>(killx x(fst a),snd a))ps)|None=>None end
|panLang.Call(Some(None,None))f _=>Some[(l,addo c1(fst(G f)))]
|panLang.Call(Some(Some(Local,x),h))f _=>match FLOOKUP Yi f with None=>None|Some(_,(_,rt))=>
match h with None=>Some(posts(G f)rt x l c1)|Some(_,(y,hd))=>match zw fuel(killx y l) (addo c1(fst(G f)))hd with None=>None|Some ps=>Some(List.app(posts(G f)rt x l c1)ps)end end end
|_=>None end end.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition spec_ok f(sp:spec):Prop:=forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->forall(vs:list(panSem.v 64))s r t k,mapped s ->
locals s=FEMPTY|++ZIP(List.map fst ps,vs) ->List.Forall2(fun p v=>snd p=shape_of v)ps vs ->evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YI body s=Some k ->
(forall n,fst sp=Some n ->k<=n) /\(forall z v,snd sp=Some z ->r=Some(panSem.Return v) ->zeroish v ->k<=z).
Hypothesis Gs:forall f,spec_ok f(G f).
Definition YlAr(c:cost)k(d:cost):Prop:=match d with None=>True|Some m=>exists x,c=Some x/\x+k<=m end.
Definition concl(c:cost)out r t k:Prop:=match r with
|None=>exists a,List.In a out/\holds(fst a)t/\YlAr c k(snd a)
|Some(panSem.Return v)=>zeroish v ->exists x,c=Some x/\x+k<=B
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Lemma YlAs c n k d:YlAr(addc c n)k d ->YlAr c(n+k)d.
Proof. destruct d as[m|];[|trivial];intros(x&Q&L);destruct c as[y|];[|discriminate Q];injection Q as<-;exists y;split;[reflexivity|lia]. Qed.
Lemma YlAt c n:YlAr c n(addc c n).
Proof. destruct c as[x|];[exists x;split;[reflexivity|lia]|exact I]. Qed.
Lemma YlAu c a b d e0:YlAr c a d ->YlAr d b e0 ->YlAr c(a+b)e0.
Proof. destruct e0 as[m|];[|trivial];intros P(x& -> &L);destruct P as(y& -> &L2);exists y;split;[reflexivity|lia]. Qed.
Lemma YlAv c n out r t k:concl(addc c n)out r t k ->concl c out r t(n+k).
Proof.
destruct r as[[]|];cbn[concl];try trivial.
- intros H Z;destruct(H Z)as(x&Q&L);destruct c as[y|];[|discriminate Q];injection Q as<-;exists y;split;[reflexivity|lia].
- intros(a&I0&H&L);exists a;split;[exact I0|split;[exact H|exact(YlAs _ _ _ _ L)]].
Qed.
Lemma YlAw c d a b out r t:YlAr c a d ->concl d out r t b ->concl c out r t(a+b).
Proof.
intro L;destruct r as[[]|];cbn[concl];try trivial.
- intros H Z;destruct(H Z)as(x& -> &L2);destruct L as(y& -> &L3);exists y;split;[reflexivity|lia].
- intros(x&I0&H&L2);exists x;split;[exact I0|split;[exact H|exact(YlAu _ _ _ _ _ L L2)]].
Qed.
Lemma YlAx c out out' r t k:(forall a,List.In a out ->List.In a out') ->concl c out r t k ->concl c out' r t k.
Proof. intro I0;destruct r as[[]|];cbn[concl];try trivial;intros(a&Ia&H);exists a;split;[exact(I0 a Ia)|exact H]. Qed.
Lemma YlAy {A C} (g:A ->option(list C))xs out:every g xs=Some out ->forall a,List.In a xs ->exists o,g a=Some o/\forall b,List.In b o ->List.In b out.
Proof.
revert out;induction xs as[|x r IH];intros out Q a Ia;[destruct Ia|cbn[every]in Q].
destruct(g x)as[y|]eqn:Gx;[|discriminate Q];destruct(every g r)as[z|];[|discriminate Q];injection Q as<-.
destruct Ia as[->|Ia];[exists y;split;[exact Gx|intros b I0;apply List.in_or_app;left;exact I0]|].
destruct(IH z eq_refl a Ia)as(o&Go&S0);exists o;split;[exact Go|intros b I0;apply List.in_or_app;right;exact(S0 b I0)].
Qed.
Lemma nzw_ok l s e v:holds l s ->nzw l e=true ->eval s e=Some v ->v<>ValWord(n2w 0).
Proof.
intros H Q E;unfold nzw in Q;destruct(ef l e)as[f|]eqn:Fe;[|discriminate Q];pose proof(ef_ok l s e f v H Fe E)as V;destruct f;[discriminate Q| |].
- destruct V as(w& -> &N0);intros[=X];exact(N0 X).
- cbn in V;subst v;intros[=X];subst c;unfold weqb in Q;rewrite N.eqb_refl in Q;discriminate Q.
Qed.
Lemma rnz_ok l s e v:holds l s ->rnz l e=true ->eval s e=Some v ->~zeroish v.
Proof.
intros H Q E.
assert(One0:nzw l e=true ->(forall vs,v<>panSem.RStruct vs) ->~zeroish v)by(intros N0 S0[Z|Z];[exact(nzw_ok l s e v H N0 E Z)|exact(S0 _ Z)]).
assert(Wd0:nzw l e=true ->forall vs,v<>panSem.RStruct vs).
{ intros N0 vs ->;unfold nzw in N0;destruct(ef l e)as[f|]eqn:Fe;[|discriminate N0];pose proof(ef_ok l s e f _ H Fe E)as V;destruct f;[discriminate N0|destruct V as(w&X&_);discriminate X|discriminate V]. }
destruct e;try exact(One0 Q(Wd0 Q)).
destruct l0 as[|a[|b[|]]];try discriminate Q;cbn[rnz]in Q.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[x|]eqn:Ea;[|discriminate E];destruct(eval s b)as[y|]eqn:Eb;[|discriminate E];injection E as<-.
intros[Z|Z];[discriminate Z|injection Z as -> ->];apply orb_true_iff in Q as[Q|Q];[exact(nzw_ok l s a _ H Q Ea eq_refl)|exact(nzw_ok l s b _ H Q Eb eq_refl)].
Qed.
Lemma inJ_ok l s:holds l s ->inJ J l=true ->exists j,List.In j J/\holds j s.
Proof.
intros H Q;apply List.existsb_exists in Q as(j&Ij&Q);exists j;split;[exact Ij|].
intros k f v Ik E;pose proof(proj1(List.forallb_forall _ _)Q _ Ik)as Q0;unfold infact in Q0;cbn[fst snd]in Q0.
destruct(look l k)as[g|]eqn:L;[|discriminate Q0];pose proof(H _ _ _(YlAj _ _ _ L)E)as V;destruct g,f;try discriminate Q0.
- exact V.
- cbn in V;subst v;eexists;split;[reflexivity|];intro X;subst;unfold weqb in Q0;rewrite N.eqb_refl in Q0;discriminate Q0.
- apply YlAh in Q0;subst;exact V.
Qed.
 
Lemma YlAz f sh x l c s t v k:holds l s ->shape_of v=sh ->(forall y,y<>x ->FLOOKUP(locals t)y=FLOOKUP(locals s)y) ->FLOOKUP(locals t)x=Some v ->
(forall n,fst(G f)=Some n ->k<=n) ->(forall z,snd(G f)=Some z ->zeroish v ->k<=z) ->
exists a,List.In a(posts(G f)sh x l c) /\holds(fst a)t/\YlAr c k(snd a).
Proof.
intros H Sh Oth X Fl Ze.
pose proof(YlAn l s t x H Oth)as H'.
assert(Lf:YlAr c k(addo c(fst(G f))))by(destruct c as[y|];[|exact I];destruct(fst(G f))as[n|];[|exact I];exists y;split;[reflexivity|specialize(Fl n eq_refl);lia]).
assert(Lz:forall z,snd(G f)=Some z ->zeroish v ->YlAr c k(addc c z))by(intros z Q Z;destruct c as[y|];[|exact I];exists y;split;[reflexivity|specialize(Ze z Q Z);lia]).
assert(Plain:exists a,List.In a[(killx x l,addo c(fst(G f)))] /\holds(fst a)t/\YlAr c k(snd a))by(eexists;split;[left;reflexivity|split;[exact H'|exact Lf]]).
unfold posts;destruct(snd(G f))as[z|]eqn:Sz;[|exact Plain].
destruct sh as[|shs|nm];[| |exact Plain].
- destruct v as[[w]| |];try discriminate Sh;destruct(classic(w=n2w 0))as[->|Nw].
+eexists;split;[left;reflexivity|split;[|exact(Lz z eq_refl(or_introl eq_refl))]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;injection U as<-;reflexivity].
+eexists;split;[right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;injection U as<-;exists w;split;[reflexivity|exact Nw]].
- destruct shs as[|[| |] [|[| |] [|]]];try exact Plain.
destruct v as[|vs|];try discriminate Sh;destruct vs as[|v1[|v2[|]]];try discriminate Sh;injection Sh as S1 S2.
destruct v1 as[[a]| |];try discriminate S1;destruct v2 as[[b]| |];try discriminate S2.
destruct(classic(a=n2w 0))as[->|Na];[destruct(classic(b=n2w 0))as[->|Nb]|].
+eexists;split;[left;reflexivity|split;[|exact(Lz z eq_refl(or_intror eq_refl))]].
apply holds_cons;[apply holds_cons;[exact H'|]|];intros u U;cbn[kexp eval]in U;rewrite X in U;cbn in U;injection U as<-;reflexivity.
+eexists;split;[right;right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;cbn in U;injection U as<-;exists b;split;[reflexivity|exact Nb]].
+eexists;split;[right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;cbn in U;injection U as<-;exists a;split;[reflexivity|exact Na]].
Qed.
End Sound.
End Walk.
End QdUw.

Module QdUx.
Import Qgd Qap Qcaf Qcag QcZg Q7b QcZe QcZ6 Qie Qia QcK6 Qkt Qmq Qbe Qa4 QwT Qiv Qh0 Qa2 QjB QU QcZ QaO QwY Qcg Qar Qdg QbB Qjf QUF Qqp QcZu Qbfx Qd1.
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
Import Qb6 QY QdC Qcx QZ QaF QcO QQ QaL Qcm Qab Qcu QJ QaV Qac QcZS Q6Q QkO QcK4 QlZ QcJ QiI Qkm Qaa QN Qaz Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import Qd3Y Qd3W Qd3X QbY Qba QfN QcZ6 Qd3Z Qd0v Qd0u QdD QrS QcP4 Qb0t Qbe Qa4 Qix QbH QaX QBk Qd3V Qai Qdg QbB Qov QbC QG Qcf Qcc8 Qcc7 QV6 Qwy.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=
exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,
YjLf bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\
Ykb head(cut+1)(YjLe bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Import QaY QaU.
Definition YlB0(start:T)lower:=forall head x,
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->lower+1<=clock x ->YbR start x ->
YjQl x/\
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(r,z) ->lower<=clock z ->YjQi en parent prev).

Definition YlB1(x:T)lower:=(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(r,z) ->lower<=clock z ->YjQi en parent prev).

Theorem YlB2 input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->
forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->
Yao Yar x=true ->cut+1<=clock x ->YjQl x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut) ->
YlB1 x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(YdO _ _ _ _ _ Route)as Path.
pose proof(Y5S _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)
as(bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&owns&Pack&Fuel).
destruct(Ycu _ _ _ U0 P0)as(U&P).
destruct(YjLi bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)
D U P Seeds Pack Fuel)as(Keep&Heads&_).
destruct(Keep x Pre On Tick)as(Hist&Live).
destruct(Heads x Hist On Tick)as(Active&Storage).
pose proof Pack as((Site&Origin&M) & (_&Nib&Sponge&Low&Floor&PL&Bound&Geo&Room) &_&Cover&_).
assert(HeapWords:forall enS,reached driver head Qcx.finish_body enS ->Ybt enS log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcx.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcx.finish_body enS ->Ybt enS log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
Yqx).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXp input ctxt s0 k cut Qcx.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcx.finish_body enS ->Ybt enS log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygm start Qcx.finish_body enS).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YHj input ctxt s0 k cut Qcx.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin
(Yn _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yck head x Pre)as Loop.
destruct(YeQ x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YjQp _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a&f&_&Same&Epi&Test&End).
assert(Eq:Yl en=Yl f)by(transitivity(Yl(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(YjQo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest
Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq
(Yn _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.

Theorem YlB3 input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->
(forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->
Yao Yar x=true ->cut+1<=clock x ->YbR start x ->
YjQl x/\(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut)) ->
YlB0 start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved&Data).
split;[exact Saved|].
exact(YlB2 input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.

Import Qgd Qap Qcaf Qcag QcZg Q7b QcZe QcZ6 Qie Qia QcK6 Qkt Qmq Qbe Qa4 QwT Qiv Qh0 Qa2 QjB QU QcZ QaO QwY Qcg Qar Qdg QbB Qjf QUF Qqp QcZu Qbfx Qd1.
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
Import Qb6 QY QdC Qcx QZ QaF QcO QQ QaL Qcm Qab Qcu QJ QaV Qac QcZS Q6Q QkO QcK4 QlZ QcJ QiI Qkm Qaa QN Qaz Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import Qd3Y Qd3W Qd3X QbY Qba QfN QcZ6 Qd3Z Qd0v Qd0u QdD QrS QcP4 Qb0t Qbe Qa4 Qix QbH QaX QBk Qd3V Qai Qdg QbB Qov QbC QG Qcf Qcc8 Qcc7 QV6 Qwy.

Import Qd3a Qm8 Qny QlB Qzp Qyt Qlq QxM QwU Qln Qcy QkG QaM.

Import Qd3h Qbaz Qbv5 QfA.

Import Qd3i.
Theorem YlB4 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjRq start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.

apply(YlB3 input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply YjRp;exact(Saved head x At Pre On Time Bank)|].
exact(YjRo input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QdUx.

Module QdUy.
Import QdUx.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u Qd3v.
Open Scope N_scope.
Theorem YlB5 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjT3 start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(YlB4 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YjSE input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(YjSF input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open&Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D):mapped start)
(Yn _ _ _ _ _ _ At(Yck head x Pre)))as Mx.
destruct(YaN YI YV(dec_clock x))as(j&W).
destruct(YnJ(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc&u&b&n&Pc&Byte&Call&_&End&_)].
- exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 QZ Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QY QbY QgA Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import QcPS QUl Q6r BBCopy Qlx Qus.
Import QaF Qd3z.
Open Scope N_scope.
Theorem YlB6 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTH start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlB5 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YjTD input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(Yn _ _ _ _ _ _ H(QcO.Yck head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YeQ x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YaN YI YV(dec_clock x))as(j&W).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YlR _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaE _ _ _ _(QcO.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(YjRn input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(YjTE b))as[Plain|Other].
- destruct(YjTF input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(Y7H input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base&n& (G0&ev0&rec0&E&_&Al&_) &Cap).
assert(Pay:Y7O x).
{ split;[exists n;split;[exact G0|unfold Yayu;lia]|].
intros child A;unfold YF in A,E;rewrite E in A;injection A as<-;exact Al. }
destruct(YHZ _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiFp x site Pay eq_refl Ready)as(Copy&Store&_).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64
(YyG start site cut M(Yae _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as((hp&old&fresh&warm&_&_&Max&B&T&F&Msg&EndHeap&Ptr&_) &_).
change(w2n Yz)with scratchStart in Max.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(YjTG input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY QgA Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QZ QaF QcPS QUl Q6r BBCopy Qlx Qus QY QbM QbRo QQT QbEv QbBe.
Import Qd40.
Open Scope N_scope.
Theorem YlB7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTM start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlB6 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(YjTL site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_&_&Buf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(YjTJ input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY QgA Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QZ QaF QcPS QUl Q6r BBCopy Qlx Qus QY QbM QbRo QQT QbEv QbBe.
Import Qd40 QbS2 Qbfm Qet Qzg QcA Qd5 Q5t Qff Qbw Qd41.
Open Scope N_scope.
Theorem YlB8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
saved_log_left start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlB7 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& ((_&Full) &_) &_).
destruct(Full ev rec tail C)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yad site ev)by exact Bf.
destruct(YuG site ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybp site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydy site ev)as Al.
destruct(YgEW start site u root stack ev rec tail l(w2n b)_ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank&_).
apply(YEZ x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YglG start site u root stack ev rec tail l(w2n b)_ _ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YzZ ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v Qjq QbF QbZ QnO QkF Qb4 QaX Qd3l Qd3k Qd3j QbI Qh7 Qa6 QaL QbB Qdg Qd3n Qaa QcO Qbe Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS Qar Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QaF QcPS QUl Q6r BBCopy Qlx Qus QbRo QQT QbEv QbBe.
Import Qd40 QbS2 Qbfm Qzg QcA Qd5 Q5t Qff Qbw Qd41 QdC QXd Qeo Qbg QbY4 Qxf QbMw QbHk QbHn QbHm QY QT QU QeZ Qd3 QZ QFs QaU Qoo QcJp Qa8 QCY QaE Qac QWR QhT Qiu QGL Qa2 Qat QkM Qaz Qby Qgy QS8 QcJr QkP QbXq Qc7H Qc7G Qkv QgA Qfb Qb3 Qet QGW QAT QGa QaJ Qap QbM Qaj QwN QEe QaC QgF QQ QbP Qbm QsJ Qab QJ Qgr Qag QUG QcVN QeN Qkm QaI QN Qaq QG Qae Qd42.
Open Scope N_scope.
Theorem YlB9 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTR start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlB8 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as(Rt&_&Before&After&_&_&_&J&Cap).
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YjTQ input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first
D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY QgA Qi8 Qd3u QnH Qd3y Qcm QaM Qxc QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QZ QaF QcPS QUl Q6r BBCopy Qlx Qus QY QbM QbRo QQT QbEv QbBe.
Import Qd40 QbS2 Qbfm Qet Qzg QcA Qd5 Q5t Qff Qbw Qd42 Qd43 Qd44 Q7Y Quo Qef Qyt Qc4 Qd45.
Open Scope N_scope.
Theorem YlBA input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
saved_self_left start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlB9 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H(QcO.Yck head x Pre)))as Mx.
destruct(YaN YI YV(dec_clock x))as(j&Work).
destruct(YjTV(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaE _ _ _ _(QcO.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(YjTU input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open
(Y7H input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)
as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Ix&Target).
pose proof(Yfo x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(YfT bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YiAp input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words&_).
apply(YEZ x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(YjTT input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(YzZ ev rec i Fe Gap Choice))
(YJz site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN QJ QG QaJ Qai Qan Qa8 QbP QqH Qfv QdH Qbcx Qd3 QMM QgF QQ Qaj Qab QGL QUG QjA QaV Qaa Qag QbSC Qbcy QVE QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qxc Qb4 Qak Qac Qd3l Qj8 Qd3y Qav BBCopy QaF Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd45 QbY QlZ Qet QwN QeN Qb6 Qkm QbM Qkz QcVT QZ Qbb4 Qfb.
Import Qd46.
Open Scope N_scope.
Theorem YlBB input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTY start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlBA input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycp site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yev(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yh7 site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(YiUt input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YzZ ev rec i Fe Gap Choice)as(Unt&Hand).
exact(YjTX input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr
D Acc Site U P ltac:(lia)Floor Order Nest(YcD site ev rec Ex)
(conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear)
(YJz site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
Qed.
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
Import QN QJ QG QaJ Qai Qan Qa8 QbP QqH Qfv QdH Qbcx Qd3 QMM QgF QQ Qaj Qab QGL QUG QjA QaV Qaa Qag QbSC Qbcy QVE QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qxc Qb4 Qak Qac Qd3l Qj8 Qd3y Qav BBCopy QaF Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd45 QbY QlZ Qet QwN QeN Qb6 Qkm QbM Qkz QcVT QZ Qbb4 Qfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QjA QbSI QbSJ QbXq QPb QgA Qfb Qet Qan QaJ QZ QfN QaF QbM Qaj QgF QqH QOl QcNd QcNe QdH QQ Qa8 QbP Qbm Qfv QsJ Qab Qai QJ Qac Qag QcVV QcNX QcVS QeN QN QGL QG Qd8.
Import Qd46 QcVW Qd47 Qbfk Qd48.
Open Scope N_scope.
Theorem YlBC input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTe start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlBB input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycp site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yev(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yh7 site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YiUv input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YzZ ev rec i Fe Gap Choice)as(Unt&Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_&Top&_).
rewrite Yq in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YjTd input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr
(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand
(YJz site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN Qbm Qah QaJ Qa9 Qkm QKx QJ QT Qac Qa2 Qao Qkb QcKM QG Qb3 Qap QdH Qai Qvr QbM BBCopy Qav Qj8 QY QQ Qaj Qkv QwN Qab QcKG Qby Qaz QEe Qc8 QcKF Qbcx QZ Qbb4 Qfb QUG Qag Qsu Qaa Qff QDf QbgO QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qxc Qb4 Qak Qd3l Qd3y QaF Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd48 QbP QbY QlZ Qet Qia QcKx QNW.
Import Qd49.
Open Scope N_scope.
Theorem YlBD input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTg start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlBC input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(Yi2j input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site(proj2 L) (proj1 StorageSite))as(Head&_).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qa9 Qkm QKx Qa2 Qao Qkb QcKM QG Qb3 QdH Qai Qvr QbM BBCopy Qaj Qkv QwN Qab QcKG Qby Qaz QEe Qc8 QcKF Qbcx Qbb4 QUG Qag Qsu Qaa Qff QDf QbgO QaL QbB Qa4 Qd3i QkG Qxc Qd3l Qd3y Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd48 QlZ Qet Qia QcKx QNW.
Import Qd49 Q1q Qe4 Qjo QfY QAu Qd3u QtZ Qd3x Qmw QMM Qok Qb6 Qbaz Qbb0 Qd3 QgA Qh7 Qj8 Qfb QfN QbY QaF QaO QbP Qcu Qcg Qoy QmS Q89 Qi5 Qi8 QoN Qc4 QJ Qbe Qav Qbb3 QbR9 Qdg QbRo QQT QnH Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0 QaX QnV Qd4A.
Open Scope N_scope.
Theorem YlBE input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTj start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YlBD input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaN YI YV(dec_clock x))as(j&Work).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YjTi(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(YeJ site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No
(YBg(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(Yxq _ W)as(J&Ji&_).
exfalso;exact(Yi0d b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev&rec&tail&root&stack&Live0&Nest&Spill&_).
pose proof(proj1 Live0)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:Ydw site u ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfg5 site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YF site ev)in Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg43 site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(YzZ ev rec i Fr Gap I)as(A&C).
exact(proj2(Yfg7 site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
Qed.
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
Import Qah Qa9 Qkm QKx Qa2 Qao Qkb QcKM QG Qb3 QdH Qai Qvr QbM BBCopy Qaj Qkv QwN Qab QcKG Qby Qaz QEe Qc8 QcKF Qbcx Qbb4 QUG Qag Qsu Qaa Qff QDf QbgO QaL QbB Qa4 Qd3i QkG Qxc Qd3l Qd3y Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd48 QlZ Qet Qia QcKx QNW.
Import Qd49 Q1q Qe4 Qjo QfY QAu Qd3u QtZ Qd3x Qmw QMM Qok Qb6 Qbaz Qbb0 Qd3 QgA Qh7 Qj8 Qfb QfN QbY QaF QaO QbP Qcu Qcg Qoy QmS Q89 Qi5 Qi8 QoN Qc4 QJ Qbe Qav Qbb3 QbR9 Qdg QbRo QQT QnH Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0 QaX QnV Qd4A Qd4B QuP Qru Qd42 QjT Qd4C Qd4D.
Open Scope N_scope.
Theorem YlBF input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
dispatch_ready 85(YwT cut)start cut ->YjTt start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(YlBE input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(Yxq _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YjTq input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak
D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem YlBG input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
dispatch_ready 85(YwT cut)start cut ->dispatch_ready 255 Yvt start cut ->YjTv start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(YlBF input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold YjTK in W;cbn[List.In]in W|-*;intuition lia. }
destruct(Yxq _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YjTs input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia)
(Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qa9 QKx Qa2 Qao Qkb QcKM Qb3 QdH Qvr QbM BBCopy Qkv QwN QcKG Qby Qaz QEe Qc8 QcKF Qbcx Qbb4 QUG Qag Qsu Qff QDf QbgO Qxc Qd3l Qd3y Qlx Qd40 Qd48 QlZ Qet Qia QcKx QNW.
Import Qd49 Q1q Qe4 Qjo QfY QAu QtZ Qd3x Qmw QMM Qok Qb6 Qbaz Qbb0 Qd3 QgA Qh7 Qj8 Qfb QfN QbY QaF QbP Qcu Qcg Qoy QmS Q89 Qi5 Qi8 QoN Qc4 Qav Qbb3 QbR9 QbRo QQT QnH Qbc QzH QT Qaw QU QZ Qay Qap QaD Qdt QaG QaK Qbf QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qwj QcK Qdh QbL Qx4 Qa0 QnV Qd4A Qd4B QuP Qru Qd42 Qd4D QcRn Qsv Qs2 Qbv5 Qd3m Qba QaO QIg QcZ Qj1 Qkm QjT QaR QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 QZ Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qap Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QY QbY QgA Qi8 Qd3u Qc4 QnH Qd4E.
Open Scope N_scope.
Theorem YlBH input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
dispatch_ready 85(YwT cut)start cut ->dispatch_ready 255 Yvt start cut ->YZk start cut ->YjTy start cut ->YlB0 start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(YlBG input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&_).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first
(fun z=>exists owns,Y7 z bs tx msg fence first owns/\Yi4 head msg owns)
H(fun _ A=>A))as(_&_&_&Route&_).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(YjTx start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result
(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdUy.

Module QdUz.

Import Qd4k QTD QoI QUY Qd4l Qm8 Qd4q Qd4G QcUk Qd4F QcU9 Qd4j QUH Qd4u Qln Qd4r Qd4p Q2D.

Import Qd52 Qd53 Qd54 Qd5m Q2L QWh QTa QxV QVh Qsv Qe4 QrQ QPH QPW QBK Qd5n Qjj Qd5s Qd3p Qzp QcP5 QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qe7 Qk0 QeC QfA QkN Qb5 QuT QvQ QjC QM0 Qt4 Qvr QhA QaM QcO QAi Q0n QeA QjT Qcn QLW Q6R Q4O Qd4x Qd4w QkR QWh Q53 QcoI Qm8 Qkx Qczd Qcnw QJt Qd4v QH0 QYW QcoJ Qd4y QMk QcuC QjS Qai QjJ Qer Qew QdK Qik QJ QdD QwL Qis Qcf Qcy Qaa QN QZr QwO Q1r QBQ QjM Qxl QG QkG Qru Qwo QTl Qnh QuP Qil Qjk Q7j Qd5s QlU QCV Qlr QoF QnX Qff Qju QmU Qt5 Qga Qcm QUN Qny QJl Qd5t Qd5u Qd5v Qd5w Qd5x Qd6e Qd6g Qd6h Qd6i Qd6f Qd6j Qd6k QtJ QrQ Qd4E QvD QdUx QdUy.
Open Scope N_scope.
Lemma YlBI input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
YmW start(lower+1) ->YVa start lower ->
YqB start(lower+1) ->YBk start(lower+1) ->
YAv start(lower+1) ->YiBb start(lower+1) ->lower+1<=clock start ->YlB0 start(lower+1).
Proof.
intros D start U P Hist(Warm&Roll&_)Light Paid Cr Memory.
intro In.
destruct(Ycu _ _ _ U P)as(Up&Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_&_&Meter) &Sites) &_&NextRoll&_).
destruct(Sites In)as((Seeds&_) &_&_&Heads&_).
pose proof Light as(_&_&Destroy&_&_&Writes&Core).
pose proof(YiGQ input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(YiRs input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(YlBH input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy
(YiYj input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch)
(YjZB input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.

Lemma YlBJ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
meter_steps start ->Yo8 start ->
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->lower+1<=clock start ->YlB0 start(lower+1).
Proof.
intros D start Steps(T&Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core&Se&_) &Sender&Create&Self&Transient&Storage&_&Logs&Destruct&Writes).
pose proof(YjZd start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(Ycu _ _ _ U P)as(Up&Pp).
assert(Paid:YBk start(lower+1)).
{ exact(YjZD input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(YlBI input ctxt s0 k lower D U P HistL(proj2(Full lower U P))
(conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.



Import QTD QUY QUH.

Import Qm8 Qjj QlU QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QJ QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QvD QIc QlU Qaa QN QWB QWL QWV QWU QdDx QdE3 QdE4 QdCO QdE6 QdCb QwU Qln QdE0 QdCf QdCg QdDz Qd3l Qd3R QdBu Qd6t Qd3S QdCQ QH0 QdAP Qa4 QaX Qbe QaL QbB QdE8 QdEL Qd6f Qe4 QjM QAk QdIv QdL5 QeM QeO QiJ Qfm QCP Qau Qcf Qde Qcn.
Theorem YlBK:covered_starts(fun _ _ s0 k=>1<=k ->YlB0(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YkOD input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)
as(Sites&Steps&Later&Arrays&Merge).
assert(Metered:QvD.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core&Sender&Create&Self&Transient&Storage&Paid&Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(Ycu _ _ _ U P)as(U1&P1).
apply(YjHe input ctxt s0 k(lower+1+1)D U1 P1).
refine(YjtB input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_&_&_&_&_&_&Pay&_).
exact Pay.
}
pose proof(YjZg input ctxt s0 k D Metered)as History.

destruct(Yc3 input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Sites0&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock k s0)M Bs(YgY _(proj1 M)Sites0))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
exact(YlBJ input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QdUz.

Module QdV0.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck QaT QgM QpO QG QU QbD Qac Qbz.
Open Scope N_scope.

Import Qak Qm0 Qce Qah QaF.
Local Abbreviation root:=Ydd.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Import Q9f.
Local Opaque Yi evaluate.
Theorem destination_exists {F}(start en:state 64 F)parent:
code start=Yi ->YF start parent ->
reached root start union en ->exists dst,Ya en(strlit "dst")dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Yf8 union_header(fun _=>false)named_union Decl Parents
root start en union Code eq_refl eq_refl R eq_refl)
as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf9l site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaT _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc5 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Yba(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YkV 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Yba in T;cbn[eval]in T;rewrite(Ydx caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YP _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists(Yaa(memory caller)parent 136);reflexivity.
Qed.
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
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Import panSem.
Import QiA Qoa QcH Qe2 QOQ Q75 QdP QG QhT QpP Qbh.
Import Qxw QRM QQz QGX QMu QPh QEz Qbw Qbq QaU QaF QbF QU QN QT Qaf Qab QQ Qoy QdB QaC QkU QY QaJ ProtectedGlobal QP1 QoA Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ Qa2 Q6n Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
Import QT QN QU Qbm QdQ Qi3 Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW.
Import extra.
Import QbAX Q78 Q9e Qnf Qh7 QMu QhT QRb Qqx Qox Qd9.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qrw Qqg QcD QbK QQ5 Q29 QwB QrI QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QbD QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO QaD QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ QtB Qbp Qhz QGi QBl QkD Q5G Qaf Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq Qep QaL QaJ QaX Qac.


Import QaG Qay Qa0 Qat QaE Qgv Qll Qa3 QaP QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f Qpe QeX Qx0 QakU Qy8 QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 Qpt QvX QU QpO QaF QZ Qap Qbn QY Qa2 QbQD QJ QQ QT QN Qaa Qab Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQZ QbQG QAA QwB QbQc QFZ Qrj QbJ QbQe Qm0 Qy0 QPV QbQh Qk8 QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi QlQ Qde Qcn QrV Qaj Qau Qai.


Import QbI Qak Qae Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQn QkB Q29 Qcx QbQf QLD QWH Qb9s QEk QAw Qb9i Q4n Q9f QGK QayX Q7p Qzj QbQS QbQT QbQV QbQX QAY QbQb QbQa QbQY QbQd QbQg QbQl QwT QsJ QJR QLB QiP QLI Qd3l Qd3q QzA Qd3r.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F)child parent prev:
mapped u ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YF u parent ->Ya u(strlit "child")child ->
YBF u parent prev ->forall en,reached root u union en ->
exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ YmQ en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:Yaa(memory u)parent 136=tab)by(unfold Yaa;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst&D).
destruct(Yf9o u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfSS u parent child Mu Act Ch Above Fr)
Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:Yaa(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Yaa;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(Yf8S u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YmQ en tab keys nodes ord cap size stride).
{ refine(YUb u en tab keys nodes ord cap size stride R(YbD _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yo in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;exact(conj D Re).
Qed.
End QdV0.

Module QdV1.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qd3b Qd3f Qb9x Q9f Qll Qck Qax Qci QaT QjD QaP QaK Q9K Qab QaG Qag QaO Qaq Qaf Qap QQ QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel Qa2 QDz QdZ Qpt QY Qao QT QU QbQy QAA QaF Qac QJ Qb6 QmE QMf.

Import QOe QjB Qm0 Qpe QpO Qak QN Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qxc Qpj QlB Qix QdND QdNE Q21 Qf0 Qcy QbP QkG QfN Qzg Qdg Qet QcO Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB Qai QbC QaX QbY Qcm.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 

Import QdNH QdV0 QdUx Qd3t QfN Qd3Z QbT QAw.
Lemma exact_site {F}(iter site:state 64 F):
follows_route Yv3 YV iter Yl0 site ->
exists ep,site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k(fin u en:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start 1 ->YlB0 start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->
YD QG.entry_call start(0+1) ->YC QG.entry_call start(0+1) ->
Yklm start ->Ykln start ->
reached QG.entry_call start Qcx.finish_body fin ->2<=clock fin ->reached Qcx.finish_body fin Ydd u ->
reached Ydd u(Yh guestFn_htab_union_into)en ->
exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ YmQ en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdEQ start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(Yn _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(YeQ pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YV(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(YaE _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yz<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(YiEZ input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ye0J _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ye04 _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YnR head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj1L input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YXZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yz)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcD _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YXZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yz)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg8u pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaK pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yz)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QJR.Yik9 fin u _(proj1 Mf)Vu(proj1 QJR.YikA))as Lu.
destruct(Yklj fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).

destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcx.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya6 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev(path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia)Sc Gp1 ActU Kid(YeK _ _ _(YjSx fin u parent prev Ready Lu))en Ven).
Qed.
End QdV1.

Module QdV2.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI.
Import alignment.

Import Qc7 QaDq Qgk Qfp QaH Qaq Q1A.
 
Theorem YlBL {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->
w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->
Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 40 nodes ->
aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_grow)s=Some k ->
forall C,96<=C ->k+C*room t<=471+C*room s.
Proof.
intros M T H L B End Cap Size Ns A Sep Place Fit Big Run Work C Rate.
pose proof(YaaY s t tab cap stride ret k M T(proj1 Cap) (proj2 Cap) (proj1 Size) (proj2 Size)Fit Run Work)as Price.
unfold YaaW in Price.
destruct(Yf7R s t tab heap nodes cap stride ret(proj1 M)T H L B End Cap Size Ns A Sep Place Fit Big Run)
as(ns&os&hp&_&_&_&Keys&Nodes&Ord&Lim&_&_&_&Ptr&_).
rewrite(YDg s heap H L),(YDg t hp Ptr Lim).
clear - Keys Nodes Ord Lim Price Rate.
assert(Units:forall n,Ytd n<=n)by(intros n;unfold Ytd;lia).
pose proof Units as U.
pose proof(U((cap+1)*stride)).
pose proof(U((cap+1)*32)).
pose proof(U((cap+1)*8)).
assert(D:((cap+1)*(stride+40)) + (1+(w2n Yz-w2n hp)) <=1+(w2n Yz-w2n heap))by lia.
pose proof(N.mul_le_mono_l _ _ C D)as Pay.
rewrite N.mul_add_distr_l in Pay.
pose proof(N.mul_le_mono_r _ _(((cap+1)*(stride+40)))Rate)as Paid.
lia.
Qed.
End QdV2.

Module QdV3.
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
Import Qo0 Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec Qak QY Qc7 QbS Qmk QxH QpD Qaw Ql6 QQ Qgv QaD QcK Quy QwI QgT QcV Qc2 Qbf Qap QeX QaG Qa36.

Import Qad Qae Qlw Qnv QdUY Qgk Qfp QaH Qaq QdV2 QdUZ.
Import alignment.
Definition scratch_room {F}(s:state 64 F)(tab heap:word 64)cap:=
w2n Yz<=w2n tab/\w2n tab+88<=dimword 64/\exists nodes,
Yan s tab 40 nodes/\aligned 3 nodes=true/\YU tab 88 nodes((cap+1)*32) /\
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap).
Lemma YlBM {F} (s t:state 64 F)tab heap cap stride k:
mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yjs cap stride ->
YjC cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->
evaluate(Yuq,s)=(None,t) ->source_work YI Yuq s=Some k ->forall rate,96<=rate ->k+rate*room t<=473+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp B Lim E W rate R12;unfold Yuq in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
cbn[extra.OPT_MMAP eval]in E,W;rewrite T in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
destruct(YaN YI(Yh guestFn_htab_grow)entry)as(j&J);rewrite J in W;injection W as<-.
destruct B as(Hi&End&ns&Slot&A&Sep&Place).
pose proof(YlBL entry z tab heap ns cap stride _ j M ltac:(reflexivity)Hp Lim Hi End(conj Dc C) (conj Ds S)Slot A Sep Place Fit Big R J rate R12)as Bound.
destruct(negb _)in E;[discriminate E|injection E as<-].
change(2+(j+0)+rate*room z<=473+rate*room entry);lia.
Qed.

Lemma YlBN {F} (s t:state 64 F)tab heap cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yjs cap stride ->
YjC cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->
eval s YzS=Some(ValWord(n2w 1)) ->
let p:=Seq(If YzS Yuq panLang.Skip)YabW in
evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YI p s=Some k ->forall rate,96<=rate ->k+rate*room t<=496+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp Low Lim G p E W rate Rate.
destruct(YaaS _ _ _ _ _ _(fun a b v R=>Yio(If YzS Yuq panLang.Skip)eq_refl a b _ R)E W)
as(u&j&h&Guard&J&End&H& ->).
pose proof(YQ _ _ _ _ Guard M)as Mu.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YhK(If YzS Yuq panLang.Skip)s u _ ltac:(vm_compute;reflexivity)M Hs Guard eq_refl))as Hu.
pose proof(proj1(YhK YabW u t _ ltac:(vm_compute;reflexivity)Mu Hu End eq_refl))as Lt.
pose proof(N.mul_le_mono_l _ _ rate Lt)as Lr.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite G in Guard.
rewrite Ybb in J;cbn[work_layer]in J;rewrite G in J.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard,J.
rewrite<-Ybb in J;destruct(YaN YI Yuq s)as(a&A);rewrite A in J;injection J as<-.
pose proof(YlBM _ _ _ heap cap stride _ M T Dc C Ds S Fit Big Hp Low Lim Guard A rate Rate)as Cost.
pose proof(Ye6 _ Yy5 _ _(eq_refl:YdJ Yvz YabW=Some 15)u _ _ _ Mu End ltac:(discriminate)H)as Last.
change(1+(7+a+h)+rate*room t<=496+rate*room s);lia.
Qed.
Theorem YlBO {F} (s t:state 64 F)tab free next heap cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->
(forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->
memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w) ->
cap<dimword 64 ->Yjs cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_node)s=Some k ->YjC cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->
forall rate,96<=rate ->k+rate*room t<=512+rate*room s.
Proof.
intros M T Fields Small Fits E W Big Hp Low Lim rate Rate.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK(Yh guestFn_htab_new_node)s t _ ltac:(vm_compute;reflexivity)M Hs E eq_refl)))as Drop.
destruct(Fields _ _(or_introl eq_refl))as(Df&Fv).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
destruct(Fields _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&Cv).
destruct(Fields _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&Sv).
rewrite YabY in E,W.
destruct(YNk _ _ _ _ _ _ _ _ E W)as(f&last&a&Read&Body&A&Loc1& ->).
rewrite(Ydg _ _ _ _ T Df Fv)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(F1:Ya one(strlit "f")free)by apply YaS.
destruct(bool_decide(free=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst free.
assert(G:eval one YHK=Some(ValWord(n2w 0)))by(cbn[YHK eval];rewrite F1;reflexivity).
destruct(YabZ _ _ _ _ _ _ _ G Body A)as(b&Rest&B& ->).
destruct(YNk _ _ _ _ _ _ _ _ Rest B)as(v&u&c&Read&End&C&Loc2& ->).
change(eval one(Yez 64)=Some v)in Read;rewrite(Ydg _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(N2:Ya two(strlit "next")next)by apply YaS.
assert(Test:eval two YzS=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YzS;cbn[eval];rewrite(Ydg two tab 80 _ T2 Dc Cv),N2;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
destruct(cap<?w2n next).
+pose proof(YlBN two u tab heap cap stride ret c M T2 Dc Cv Ds Sv Fits Big Hp Low Lim Test End C rate Rate).
rewrite Loc1,Loc2;change(5+(6+(5+c))+rate*room u<=512+rate*room two);lia.
+destruct(YabZ _ _ _ _ _ _ _ Test End C)as(d&Fin&D& ->).
pose proof(Ye6 _ Yy5 _ _(eq_refl:YdJ Yvz YabW=Some 15)two _ _ _ M Fin ltac:(discriminate)D).
change(5+(6+(5+(9+d)))+rate*room t<=512+rate*room s);lia.
- assert(G:eval one YHK=Some(ValWord(n2w 1)))by
(cbn[YHK eval];rewrite F1;cbn[ValWord word_cmp];rewrite Z;reflexivity).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
rewrite Ybb in A;cbn[work_layer]in A;rewrite(evaluate_eqn(If _ _ _))in A;cbn[evaluate_body]in A;rewrite G in A.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body,A.
destruct(evaluate(YabV,one))as[[r|]u]eqn:R;[injection Body as -> ->|exact(False_ind _(Yaba one u R))].
rewrite<-Ybb in A;destruct(YaN YI YabV one)as(j&J);rewrite J in A;injection A as<-.
pose proof(Ye6 _ Yy5 _ _(eq_refl:YdJ Yvz YabV=Some 21)one _ _ _ M R ltac:(discriminate)J).
change(5+(1+(4+j))+rate*room t<=512+rate*room s);lia.
Qed.
End QdV3.

Module QdV4.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG QdUZ Qfp Qgk Qc7 QdUa QdV3 Q59 QaDs Qa6.
Lemma YlBP {F} (s t:state 64 F)tab free next cap stride q ret k n heap rate:
YjC cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->96<=rate ->floor_ok q=true ->
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->cap<dimword 64 ->Yjs cap stride ->
(forall(entry z:state 64 F)idx,mapped entry ->Ya entry(strlit "t")tab ->memory entry=memory s ->memaddrs entry=memaddrs s ->globals entry=globals s ->
evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return idx),z) ->
let cont:=set_var(strlit "n")idx(set_locals(locals s)z)in
forall u h,evaluate(q,cont)=(Some(panSem.Return ret),u) ->source_work YI q cont=Some h ->h<=n) ->
let p:=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]q in
evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YI p s=Some k ->
k+rate*room t<=2+512+n+rate*room s.
Proof.
intros Big Hp Low Lim C Fl M T Head Fit Sizes Post p E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.

pose proof(YlBO entry z tab free next heap cap stride val j M ltac:(reflexivity)Head Fit Sizes Call J Big Hp Low Lim rate C)as Price.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YhK(Yh guestFn_htab_new_node)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz.
pose proof(YQ _ entry _ _ Call M)as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK q cont u _ Fl Mz Hz Tail eq_refl)))as Drop.
change(rate*room u<=rate*room z)in Drop.
pose proof(Post entry z val M ltac:(reflexivity)eq_refl eq_refl eq_refl Call u h Tail H).
rewrite End;change(2+(j+h)+rate*room u<=2+512+n+rate*room entry);lia.
Qed.
Theorem YlBQ {F} (s t:state 64 F)tab heap next cap stride size ret k:
let free:word 64:=n2w 0 in
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->
Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 0)%w ->Yj s tab 0=panSem.Word(n2w size) ->
cap<dimword 64 ->size+32<dimword 64 ->Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_leaf)s=Some k ->forall rate,96<=rate ->
k+rate*room t<=643+96*Ytd size+rate*room s.
Proof.
intros free Map T Header Hp Low Lim D Len Small Size Fits Large E W.
intros rate C;rewrite Y26 in E,W.
replace(643+96*Ytd size)with(2+512+(129+96*Ytd size))by lia.
eapply(YlBP s t tab free next cap stride Y1e ret k _ heap rate Large Hp Low Lim C ltac:(vm_compute;reflexivity)Map T Header Small Fits);[|exact E|exact W].
intros entry z idx M Te Mem Dom Gl Run;cbv zeta;intros u h End Cost.
assert(Hd:Ydf entry tab free next cap stride).
{ intros off w O;unfold Yj;rewrite Dom,Mem;exact(Header off w O). }
assert(Hp':Yo entry heap)by(unfold Yo;rewrite Gl;exact Hp).
destruct Low as(Hi&Rt&_).
assert(Equal:Yj z tab 0=Yj entry tab 0).
{ apply(Yf6t entry z tab heap cap stride next idx(proj1 M)Te Hd Hp' Lim Hi Rt Small Fits Large Run).
- rewrite(proj1 WORD_ADD_0);exact Hi.
- intros off O Eq;unfold YF1 in O;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),Dom;exact D).
assert(Lc:Yj cont tab 0=panSem.Word(n2w size))by(change(Yj z tab 0=panSem.Word(n2w size));rewrite Equal;unfold Yj;rewrite Mem;exact Len).
exact(YaZD cont tab size(YQ _ _ _ _ Run M)Tc Dc Lc Size _ _ _ End ltac:(discriminate)Cost).
Qed.
Theorem YlBR {F} (s t:state 64 F)tab free next cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->cap<dimword 64 ->Yjs cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_internal)s=Some k ->
forall heap rate,YjC cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->96<=rate ->
k+rate*room t<=557+rate*room s.
Proof.
intros M T Fields Fit Sizes E W heap rate Big Hp Low Lim C.
eapply(YlBP s t tab free next cap stride Yabb ret k 43 heap rate Big Hp Low Lim C ltac:(vm_compute;reflexivity)M T Fields Fit Sizes);[|exact E|exact W].
intros entry z idx Map _ _ _ _ Call;cbv zeta;intros u h End Work.
pose proof(YQ _ _ _ _ Call Map)as Mz.
lazymatch type of End with evaluate(_,?st)=_=>exact(Ye6 Yvz Yy5 _ _ Yabc st _ _ _ Mz End ltac:(discriminate)Work)end.
Qed.
End QdV4.

Module QdV5.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW.

Import QdUa Qw4 Qfp Qgk QdV3 QdV4 QRq QayL.
Theorem YlBS {F} (s t:state 64 F)tab free next cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->Ydf s tab free next cap stride ->
cap<dimword 64 ->Yjs cap stride ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
source_work YI Yoq s=Some k ->forall heap rate,YjC cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->96<=rate ->
k+rate*room t<=653+rate*room s.
Proof.
intros M T Head Fit Sizes E W heap rate Big Hp Low Lim C.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")
[Var Local(strlit "t");Var Local(strlit "d")]Yut)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;destruct(FLOOKUP(locals s) (strlit "d"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YlBR st z tab free next cap stride val j M eq_refl Head Fit Sizes Call J heap rate Big Hp Low Lim C)as ACost;
pose proof(YQ _ st _ _ Call M)as Map end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ye6 Yvz Yy5 Yut 93 Yabe st _ _ _ Map Tail ltac:(discriminate)H)as Relink end.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(proj2(YhK(Yh guestFn_htab_new_internal)st z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK Yut st u _ ltac:(vm_compute;reflexivity)Map Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
change(j+rate*room z<=557+rate*room s)in ACost.
rewrite End;change(3+(j+h)+rate*room u<=653+rate*room s);lia.
Qed.
Theorem YlBT {F} (s t:state 64 F)tab heap next cap stride size ret k keys nodes ord pos value:
mapped s ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)next cap stride ->
Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 0)%w ->Yj s tab 0=panSem.Word(n2w size) ->
cap<dimword 64 ->size+32<dimword 64 ->Yjs cap stride ->YjC cap stride ->
w2n next<=cap ->w2n pos<cap ->YmI s tab keys nodes ord pos size stride cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
source_work YI Yjy s=Some k ->forall rate,96<=rate ->
k+rate*room t<=1300+96*Ytd size+rate*room s.
Proof.
intros M T Head Hp Low Lim D Cell Small Size Fit Large Bound Ps Lay V E W rate C.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")
[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
pose proof A as Args;pose proof L as Lookup.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A.
destruct(FLOOKUP(locals s) (strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YlBQ entry z tab heap next cap stride size val j M eq_refl Head Hp Low Lim D Cell Small Size Fit Large Call J rate C)as Leaf.
destruct(YeWS entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Bound Ps Lay Call)as(_&_&_&Gz&After&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
destruct(YhK(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl)as(Down&lo&stop&Post&_&Max).
rewrite(YDg z stop Post Max),(YDg entry heap Hp Lim)in Down.
assert(Low2:scratch_room cont tab stop cap).
{ destruct Low as(Hi&R&ns&Slot&A1&Sep&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ns&_).
assert(ns=nodes)by(destruct Slot as(_&X);destruct Ns as(_&Y);rewrite Y in X;congruence).
subst ns;destruct Layout as(_&_&_&_&_&_&_&_&_&Vn&_).
split;[exact Hi|split;[exact R|exists nodes;split;[exact Vn|split;[exact A1|split;[exact Sep|]]]]].
destruct Place;[left;assumption|right;lia]. }
pose proof(YlBS cont u tab(n2w 0) (next+n2w 1)%w cap stride ret h
(YQ _ entry _ _ Call M)Tc After Small Fit Tail H stop rate Large Post Low2 Max C)as Internal.
change(h+rate*room u<=653+rate*room z)in Internal.
rewrite End;change(4+(j+h)+rate*room u<=1300+96*Ytd size+rate*room entry);lia.
Qed.
End QdV5.

Module QdV6.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9 Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qwd QuW Qa35 Qdj Quy QeX QdM Qad QaH Qaw QaG QaP QYL Qlw QoT Qae Qak QgM Qn8 QY Qa0B Qbf Qoe Qac Qa37 QdUb QdUZ QdUa Qgk QwI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdUc QdV3 QdV5 QRq Qzh QAw.
Theorem scratch_setup_credit {F} (s t:state 64 F)tail nodes root ret k:
mapped s ->eval s(YwV 40)=Some(ValWord nodes) ->eval s(YwV 56)=Some(ValWord root) ->
evaluate(YEM tail,s)=(Some(panSem.Return ret),t) ->
source_work YI(YEM tail)s=Some k ->
exists(u fin:state 64 F)h,mapped u/\ Yl u=Yl s/\
FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\
FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YI tail u=Some h/\ room t=room fin/\ k<=13+YkRB+h.
Proof.
intros M Nodes Root E W.
destruct(YNk _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A&R1& ->).
change(eval s(YwV 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(YNk _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B&R2& ->).
destruct(YNk _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C&R3& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YwV 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YwV 56)=eval s(YwV 56))by(unfold YwV;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabP s nodes root)in*.
destruct(YaaS _ _ _ _ _ _(@YacQ F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(YkRC entry None u j M Loop ltac:(discriminate)J)as Cost.
pose proof(proj1(Y8D(strlit "t")Yr2 eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(Y8D(strlit "value")Yr2 eq_refl entry u _ Loop)I)as Val.
unfold YacM in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabP in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YQ _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+YkRB+h);lia.
Qed.
Definition scratch_insert_fee size:=option_map(fun p=>8+p+(13+YkRB)+(1300+96*Ytd size)) (Yab5 size).
Theorem scratch_new_key_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->
Yan s tab 56 root ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->
scratch_room s tab heap cap ->w2n heap<=w2n Yz ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->
YmI s tab keys nodes order pos size stride cap ->
scratch_insert_fee size=Some price ->
evaluate(YacR,s)=(Some(panSem.Return ret),t) ->
source_work YI YacR s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Wbit(Dr&R)Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_insert_fee in Quote;destruct(Yab5 size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(13+YkRB)+(1300+96*Ytd size))=Some price)in Quote.
assert(P:price=8+p+(13+YkRB)+(1300+96*Ytd size))by congruence.
destruct(Yl7x _ _ _ _ _ _ _ M K Wbit Price E W)as
(cont&z&d&j&Same&D&Bound&Map&Setup&J&R1&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(scratch_setup_credit st z Yjy nodes root ret j Map
(Ydg st tab 40 nodes Ts Dn N) (Ydg st tab 56 root Ts Dr R)Setup J)
as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&R2&Prefix).
change(Yl u=Yl s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydf u tab(n2w 0)idx cap stride)by(unfold Ydf,Yj in*;rewrite Mem,Dom;exact Head).
assert(Lu:YmI u tab keys nodes order pos size stride cap)by
(unfold YmI,Yan,Yj in*;rewrite Mem,Dom;exact Layout).
destruct(Yf7g cap stride Cap Wide)as(Fit&Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,Yan,Yj in*;rewrite Mem,Dom;exact Low).
pose proof Lu as(_&_&_&_&Sz&_& (D0&Len) &_).
pose proof(YlBT u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu
ltac:(unfold Yo;rewrite Globals;exact Hp)Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia)Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate)as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End QdV6.

Module QdV7.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qbf Qwd QuW Qa35 Qdj Quy QeX QdM Qad QaH Qaw QaG QaP Qac QYL Qlw QoT Qae Qak QgM Qn8 QY Qa37 Qa2x Qoe QwI Qa0B QbS Qmk Qg1 Qc7 QLY QdUa QdUc Qgk Qfp QdUd QdV6 QdV3 QRq.
Definition scratch_compare_fee size:=
match scratch_insert_fee size with Some rest=>YacX size rest|None=>None end.
Theorem scratch_occupied_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->
Yan s tab 56 root ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->
scratch_room s tab heap cap ->w2n heap<=w2n Yz ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->
YmI s tab keys nodes order pos size stride cap ->
scratch_compare_fee size=Some price ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
source_work YI Yq1 s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_compare_fee in Quote;destruct(scratch_insert_fee size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
eapply(YlA1 s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
refine(scratch_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QdV7.

Module QdV8.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qbf Qwd QuW Qa35 Qdj QdM Qad QaH Qaw QaG QaP Qac QYL QoT Qae Qak QgM Qn8 QY Qa37 Qa2x Qoe Qa0B QbS Qmk Qg1 Qc7 QLY Qec QiG Quy Qlw QeX Qnv QdUa QdUZ QdUd Qgk Qfp QwI QdUf QdV3 QdV4 QdV7 QRq QAw QHD.
Lemma scratch_publish_credit {F} (s t:state 64 F)tab heap idx size stride cap ret k rate:
96<=rate ->
mapped s ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->
scratch_room s tab heap cap ->w2n heap<=w2n Yz ->Yan s tab 0(n2w size) ->
cap<dimword 64 ->size+32<dimword 64 ->Yjs cap stride ->YjC cap stride ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->source_work YI YrC s=Some k ->
k+rate*room t<=655+96*Ytd size+rate*room s.
Proof.
intros Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&Last& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YlBQ entry z tab heap idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J rate Rate)as Bound.
pose proof(YQ _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ye6 Yvz Yy5 _ _ YaaI st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YhK(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YhK q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*Ytd size+rate*room entry);lia.
Qed.
Definition scratch_set_fee size:=
option_map(fun comparison=>18+167189148973+
N.max(5+(655+96*Ytd size)) (6+comparison))
(scratch_compare_fee size).
Theorem scratch_set_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yan s tab 56 root ->
Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->
scratch_room s tab heap cap ->w2n heap<=w2n Yz ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->
YmI s tab keys nodes order pos size stride cap ->
scratch_set_fee size=Some price ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_set_fee in Quote;destruct(scratch_compare_fee size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+167189148973+N.max(5+(655+96*Ytd size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+167189148973+N.max(5+(655+96*Ytd size)) (6+cmp))by congruence.
pose proof Layout as(_&_&_&Width&_&_&Len&_).
pose proof(Yf7g cap stride Cap Wide)as Fits.
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YNk _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YNk _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=167189148973).
{ exact(@YaJy F(Yh guestFn_htab_find_leaf) (2+YA9)167189148973(f_equal(fun p=>fst(fst p))checked_access_prices)YaYK entry _ z j M Call ltac:(discriminate)Cost). }
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(YNk _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1&R4& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YQ _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydf st0 tab(n2w 0)idx cap stride)by(unfold Ydf,Yj in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yo st0 heap)by(unfold Yo;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yan s tab off w ->Yan st0 tab off w)by(unfold Yan,Yj;intros;rewrite Mem,Dom;assumption).
assert(Lu:YmI st0 tab keys nodes order pos size stride cap)by(unfold YmI,Yan,Yj in*;rewrite Dom,Mem;exact Layout).
assert(Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,Yan,Yj in*;rewrite Mem,Dom;exact Low).
pose proof(YlA5 st0 last ret h1(655+96*Ytd size)cmp rate
(fun u n=>scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits))
(fun u n Run Work=>scratch_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp Map Ts Vs Len0(proj2(proj2 Small)) (Slots _ _ Root)Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdV8.

Module QdV9.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qbf Qwd QuW Qa35 Qdj QdM Qad QaH Qaw QaG QaP Qac QYL QoT Qae Qak QgM Qn8 QY Qa37 Qa2x Qoe Qa0B QbS Qmk Qg1 Qc7 QLY Qec QiG Quy Qlw QeX Qnv QdUa QdUZ QdUd Qgk Qfp QwI QdUf QdV3 QdV4 QdV7 QRq QAw QHD QdV8 QaS.
Definition scratch_fee:N:=346042673026.
Lemma scratch_sizes size:size=20 \/size=52 ->exists p,scratch_set_fee size=Some p/\p<=scratch_fee.
Proof. intros[->| ->];(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]). Qed.
Theorem deletion_set_credit {F}(s t:state 64 F)tab keys nodes ord cap size stride value ret k rate:
YmQ s tab keys nodes ord cap size stride ->

mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k ->
k+rate*room t<=scratch_fee+rate*room s.
Proof.
intros(ks&ns&os&pos&next&root&tag&c& (_&Head&Lay&Slot) &_&_&Shape&Next&_&Min&Cap&Wide&_&Sizes&Al&Hi& (heap&Hp&_&Lim) &Place)M T V Rate E W.
assert(Pos:w2n pos<c)by(clear -Shape Min Next;destruct Shape as[(_&_&Z)|(_&N)];lia).
assert(Lo:scratch_room s tab heap c).
{ pose proof Lay as((End&_&_&Apart&_) &_&_&_&_&_&_&_&_&Ns&_).
split;[exact Hi|split;[exact End|exists ns;split;[exact Ns|split;[exact Al|split;[exact Apart|]]]]].
destruct Place as[(_&_&_&_&P)|(_&_&B&hp&Ptr&L&_)].
- left;exact P.
- rewrite Hp in Ptr;injection Ptr as<-;right;lia. }
destruct(scratch_sizes _ Sizes)as(p&P&Bound).
pose proof(scratch_set_credit s t tab heap next size stride ks ns os pos c root value ret k p M T V Slot Head Hp Lo Lim Min Next Pos Cap Wide Lay P E W rate Rate)as Cost.
exact(N.le_trans _ _ _ Cost(proj1(N.add_le_mono_r _ _ _)Bound)).
Qed.
End QdV9.

Module QdVA.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QAw QdV9 Qku.
Definition scratch_setters {F} root(start:state 64 F):=forall u,
reached root start YGX u ->exists tab ks ns os c size stride,
code start=Yi/\Ya start(strlit "dst")tab/\YmQ u tab ks ns os c size stride/\ root=Yh guestFn_htab_union_into.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YGX s ->mapped s ->96<=rate ->
evaluate(YGX,s)=(None,t) ->
source_work YI YGX s=Some k ->
k+rate*room t<=346042673036+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YbkO(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkC _ _ _ _ Run))]. }
destruct(P s At)as(tab&ks&ns&os&c&size&stride&Code&Dst&Ready& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YbkT start en tab Code Dst(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(caller&key&val&_&T&K&V&_).
destruct(YaN YI(Yh guestFn_htab_set)en)as(j&J).
pose proof(deletion_set_credit en z tab ks ns os c size stride(Word val)rv j rate Ready M T V Rate Exec J)as Cost.
unfold scratch_fee in Cost.
unfold YGX in Work;rewrite Ybb in Work;cbn[work_layer]in Work;unfold Yih in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkC _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(6+(j+0)+rate*room z<=346042673036+rate*room en);lia.
Qed.
End QdVA.

Module QdVB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdVA QbS QwI.

Lemma select_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start item_if s ->mapped s ->96<=rate ->
evaluate(item_if,s)=(None,t) ->source_work YI item_if s=Some k ->
k+rate*room t<=346042673041+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YGX Skip s w G))as At.
destruct(negb _).
- rewrite<-Ybb in W.
destruct(YaN YI YGX s)as(j&J);rewrite J in W;injection W as<-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=346042673041+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=346042673041+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YKH s ->mapped s ->96<=rate ->
evaluate(YKH,s)=(None,t) ->source_work YI YKH s=Some k ->
k+rate*room t<=346042673046+rate*room s.
Proof.
intros P A M Rate E W;rewrite YbkZ in A,E,W.
destruct(Ya4 _ _ _ _ E)as(u&L&R).
rewrite Ybb in W;cbn[work_layer]in W;rewrite L,<- !Ybb in W.
destruct(YaN YI item_if s)as(j&J).
destruct(YaN YI YbkX u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(Ye6 Yvz Yy5 YbkX 4 eq_refl u _ _ h(YQ _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8S YbkX eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=346042673046+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YBC s ->mapped s ->has_heap s ->96<=rate ->
evaluate(YBC,s)=(None,t) ->source_work YI YBC s=Some k ->
k+rate*room t<=346042673102+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YbkY in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YKH,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YKH,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaN YI(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaN YI YKH cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YKH cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YQ _ _ _ _ B M)Rate Q H).
pose proof(Ye6 Yvz Yy5(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YhK(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=346042673102+rate*room s);lia.
Qed.
End QdVB.

Module QdVC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdVA QbS QwI Qdl QcK QdVB QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YBC.
Theorem scan_credit {F} root(start s:state 64 F)count rate:
scratch_setters root start ->reached root start union_scan s ->mapped s ->has_heap s ->96<=rate ->
Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->
Yfx rate s union_scan(union_step+4+346042673106*YF6 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YBC).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\
exists i,Ya st index_key i/\ fuel=Ye5 count-Ye5 i).
refine(paid_early_exit rate root start scan_guard body Inv 346042673102 union_step _ _ _(YF6 count)s A M H _).
- apply YzW;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye6 F _ YLt _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(Yio body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye5 i<Ye5 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yio body Falls _ _ _ B)|].
pose proof(YhS index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQ7 i 1(Ye5 count)Lt ltac:(rewrite N.add_0_r;unfold Ye5;apply N.mod_lt;discriminate))as Step.
exists(Ye5 count-Ye5(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybk bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdVC.

Module QdVD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdVA QbS QwI Qdl QcK QdVB QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Import QdVC QxH Qa0Y Qae.
Definition union_allowance n:=union_step+14+346042673106*n+96*(1+w2n Yz).
Theorem union_credit_work {F}(s:state 64 F)src count n:
mapped s ->has_heap s ->scratch_setters YyF s ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YyF(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+346042673106*n+96*(1+w2n Yz)).
replace(union_allowance n)with(declaration_work YyF(1+(work+2)))
by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+346042673106*n+96*(1+w2n Yz));unfold work;lia).
apply(YVP YyF s(1+(work+2)));intros cap A.
pose proof(YsZ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGU union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye6 F _ YLt(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YyF s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yfx 96 entry union_scan(union_step+4+346042673106*YF6 count)).
{ apply(scan_credit YyF s entry count 96 P At M H ltac:(lia));
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(Ykhj count n Le Small).
destruct H as(low&Floor);pose proof(YkgN low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import QVD QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN Qaw8 Qaw9 QaI QAS QOI QlO Qax Qmy QaMa Qd3T Qap Qih Qck QFJ QdT.

Import QdUs.
End QdVD.

Module Q1U.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdVA QbS QwI Qdl QcK QdVB QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Import QdVC QxH Qa0Y Qae Qab Qac Qaa QAw QdVD Qku Q21 Qq1.
Lemma live_setters {F}(s:state 64 F)tab ks ns os c size stride:
mapped s ->Ya s(strlit "dst")tab ->YmQ s tab ks ns os c size stride ->
scratch_setters YyF s.
Proof.
intros M Dst Ready u At.
exists tab,ks,ns,os,c,size,stride;split;[exact(proj1 M)|split;[exact Dst|split;[|reflexivity]]].
change(YmQ(Yl u)tab ks ns os c size stride).
refine(YbkM s(fun a=>YmQ a tab ks ns os c size stride) (proj1 M)_ YGX u Ready At eq_refl).
intros entry finish v R Run H.
destruct(YbkT s entry tab(proj1 M)Dst R)as(caller&key&val&_&T&K&V&_).
exact(proj1(Yf7i entry finish tab ks ns os key c size stride(Word val)v H(path_mapped _ _ _ _ M R)T K V Run)).
Qed.
Definition scratch_union_price:=union_allowance Yklb.
Theorem scratch_union_work {F}(s:state 64 F)tab ks ns os c size stride src count:
mapped s ->Ya s(strlit "dst")tab ->YmQ s tab ks ns os c size stride ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=Yklb ->
Qc9.YbL s YyF scratch_union_price.
Proof.
intros M Dst Ready Src Cell Small.
refine(union_credit_work s src count Yklb M _(live_setters s tab ks ns os c size stride M Dst Ready)Src Cell Small eq_refl).
destruct Ready as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&hpinfo&_).
destruct hpinfo as(hp&H&Bounds);exists 0,hp;split;[exact H|lia].
Qed.
End Q1U.

Module Q3C.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm QCP QdST QdUz QdV1 Q1U QbT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem scratch_inside_rounds:Yw3 YV(Yh guestFn_htab_union_into)scratch_union_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(YbZ _ _ _(YaA _ _ YlBK(YaA _ _ Yhr(YaA _ _ YklV(YaA _ _ Yc3 YfK))))).
intros input ctxt s0 k(Price&D&Open&Facts&Meter&_) (result&last&Top&_&Ztime)s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock k s0)M Bs(YgY _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YUx start(0+1))
by(intros q Late R;exact(YIB input ctxt s0 k(0+1)D(YiT _ _ Setters)
(proj1(Yn1 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YUx start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(YjRh input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(YjRY input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Yklm start).
{ intros head pre Hd Px On Late Op.
pose proof(YaE _ _ _ _(QcO.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykln start).
{ intros head pre Hd Px On Late Dn;exact(YjRf input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(Yklq s en(YP _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).

pose proof(Yn _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qcx.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(YaE _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(Yklo input ctxt s0 k fin u en D Heads1 Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src&count&Src&Cell&Small).
destruct(finish_destination input ctxt s0 k fin u en D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late Vu Ven)as(dst&keys&nodes&ord&cap&size&stride&Dst&Ready).
exact(scratch_union_work en dst keys nodes ord cap size stride src count Men Dst Ready Src Cell Small r t j Run Good Work).
Qed.
End Q3C.

Module Q3v.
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

Import Qpb QtV QxZ Qfp QsZ QQp.


Import Qvx Qll QdUV QD1 Q2l Q1U.
Definition scratch_given:=List.app Yie[(strlit "htab_union_into",scratch_union_price)].

 
Definition scratch_mc_tail m:=YdJ(YaX m)YwM.
Definition scratch_merge_tail_flat:N:=Eval vm_compute in match scratch_mc_tail(Ydo scratch_given)with Some n=>n|None=>0 end.
Definition scratch_mc_body m:=region_quote(Yl7F scratch_merge_tail_flat) (fun _ _=>None) (YaX m)YXC.
Definition scratch_merge_flat:N:=Eval vm_compute in match scratch_mc_body(Ydo scratch_given)with Some n=>n|None=>0 end.
Lemma scratch_merge_checked:let m:=Ydo scratch_given in
andb(Qq1.YfN(scratch_mc_tail m)scratch_merge_tail_flat)
(Qq1.YfN(scratch_mc_body m)scratch_merge_flat)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque region_quote YaX Ydo normal_quote_using YwM.

Theorem scratch_merge_reached {F} root(start:state 64 F):
List.Forall(YbV root start)scratch_given ->
(forall s,reached root start Yl7E s ->Qc9.YbL s YrR Yl7A) ->
Yb2 root start YXC scratch_merge_flat.
Proof.
intros G Log.
pose proof(YLV _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)scratch_merge_checked)as[H1 H2].
pose proof(Qq1.Ygh _ _ H1)as Tail;unfold scratch_mc_tail in Tail.
pose proof(Qq1.Ygh _ _ H2)as Quote;unfold scratch_mc_body in Quote.
refine(Y5W(Yl7F scratch_merge_tail_flat) (fun _ _=>None)_
(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)
Env _ _ _ _ Quote).
- apply YUJ;rewrite Yl7G;intros q a[E|[]];injection E as<- <-.
intros s r t k At M.
refine(Yl7d YrR YwM Yl7A scratch_merge_tail_flat s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YNN root start _ _ Env YwM scratch_merge_tail_flat(YSR _)_ u rr tt jj _ _).
+change(YdJ(YaX(Ydo scratch_given))YwM=Some scratch_merge_tail_flat);exact Tail.
+exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+exact(YQ _ _ _ _ L M).
- unfold YXC;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
Qed.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH.
Definition new_given:=(strlit "incorporate_child_on_success",scratch_merge_flat)::Yie.
Definition YlBU:N:=Eval vm_compute in match exit_cost(Ydo new_given)with Some n=>n|None=>0 end.
Print scratch_merge_flat.
Print YlBU.


Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
End Q3v.

Module QdVE.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9 Qeg QIH QtG Qa4 QaZ Qdl Qa34 QA6 QgP Qwd QuW Qa35 Qdj QdM Qad QaH Qaw QaG QaP QYL QoT Qae Qak QgM Qn8 QY Qbf Qac QdUb Qa37 Qa2x Qoe Qa0B QbS Qmk Qg1 Qc7.

Import QLY Qec QiG Quy Qlw QeX Qnv QdUa QdUZ Qgk Qfp QwI QdUe QdUc QdUd QdUf Qmy Qas Qa5 QdUg QcN QdUh Qdz QsT QaI.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN QgM QY QQ Qat QaE QpD Qc9 QgP Qn8 Qa2z Qa2y QHD QcV QbS QcN Qa30.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma small_deletion n:Yky n ->
forall root:word 64,root<>n2w 0 ->
exists fee,YaZy(YNw root(n*8))n=Some fee/\fee<=60720.
Proof.
intros W root NZ;unfold YNw,YaYh;destruct(bool_decide(root=n2w 0))eqn:C;[apply bool_decide_spec in C;contradiction|].
destruct W as[[->|[->|[->| ->]]]| ->];vm_compute;eexists;split;first[reflexivity|discriminate].
Qed.
Lemma YlBV n:Yky n ->exists fee,YaZy 24 n=Some fee/\fee<=60720.
Proof. intros[[->|[->|[->| ->]]]| ->];vm_compute;eexists;split;first[reflexivity|discriminate]. Qed.
Theorem YlBW {F}(s:state 64 F)hp r:
YK7 s hp r ->Qc9.YbL s(Yh guestFn_htab_del)60720.
Proof.
intros Ready out t k E Good W.
pose proof Ready as(M&T&Hp&Lim&Base&Width&S8&Data).
destruct Data as(Half&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Before&Shape).
pose proof Lay as(_&_&_&_&_&Len&_&_&Nodes&_).
assert(Fit:Yau r+32<dimword 64)by(destruct Width as[[->|[->|[->| ->]]]| ->];vm_compute;reflexivity).
destruct Shape as[(_&Empty&_)|(_&root&tag& (Index&_))].
- destruct(YlBV _ Width)as(fee&Q&Le);refine(N.le_trans _ _ _ _ Le).
refine(YaZz s(Yx r)_ 24 fee out t k _ _ T _ Fit _ Q E Good W).
+unfold YaZp;rewrite(proj1 M);vm_compute;reflexivity.
+unfold YaZv;rewrite(proj1 M);vm_compute;reflexivity.
+exact(Ydg _ _ _ _ T(proj1 Len)(proj2 Len)).
+intros ls entry Te;exact(YaZI entry _ Te Empty).
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
assert(NZ:root<>n2w 0)by(intro Eq;specialize(Before root Top);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(small_deletion _ Width root NZ)as(fee&Q&Le);refine(N.le_trans _ _ _ _ Le).
refine(Yaa0 s _ _(array_nodes(table_arrays_at r))root live tag fee out t k M T Fit _(fun _=>conj Tree Top)Q E Good W).
intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];[exact Len|exact Nodes|exact Root].
Qed.
End QdVE.

Module QdVF.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.
Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ Qa3 QeS QdUj QMO QIV QkU QdUZ.


Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YlBX {F} root(start:state 64 F)rate p fee:=forall s t k,
reached root start p s ->mapped s ->evaluate(p,s)=(None,t) ->
source_work YI p s=Some k ->k+rate*room t<=fee+rate*room s.
Lemma bind_credit {F} root(start:state 64 F)rate name sh e q fee:
YlBX root start rate q fee ->
YlBX root start rate(Dec name sh e q) (1+operand_steps e+fee).
Proof.
intros B s t k A M E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:H;[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-Ybb in W.
destruct(YaN YI q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as -> <-;injection W as<-.
assert(C:reached root start q entry)by(eapply reached_child;[exact A|eapply QJ.dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]).
pose proof(B entry u j C M R J)as L;change(room entry)with(room s)in L;change(1+operand_steps e+j+rate*room u<=1+operand_steps e+fee+rate*room s);lia.
Qed.
End QdVF.

Module QdVG.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QY Qxd Qds Qbw Qac Qay QaV QaZW Qbo QKg QaN Qdb QaB QaY QrM QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QaCw Qah QrR QbBQ Qab QbE.



Import QN QT Qc2 QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import QdMb QdVF QdUn QdUj Qfp Qgk QIV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YlBY fee:=31+N.max 60728 fee.
End QdVG.

Module QdVH.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QY Qxd Qds Qbw Qac Qay QaV QaZW Qbo QKg QaN Qdb QaB QaY QrM QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QaCw Qah QrR QbBQ Qab QbE.



Import QN QT Qc2 QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import QdMb QdVF QdUn QdUj Qfp Qgk QIV QdVG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YlBZ fee n:=restore_pass+7+YlBY fee*n+12*2952790017.
End QdVH.

Module QWu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.
Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ Qa3 QeS QdUj QMO QIV QkU QdUZ QdVE QdVH QdVG Qyo Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.




Definition YLU:=YlBZ 60723 524288.


Eval vm_compute in YLU.
End QWu.

Module QdVI.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Local Definition round_names:list funname:=Eval vm_compute in grow_preparation 30(source_callees YV).
Local Definition in_round(f:funname):bool:=existsb(fun g=>bool_decide(f=g))round_names.
Local Definition restore_body_mark(p:prog 64):=match p with
|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition YlBa(f:funname):bool:=in_round f&&negb(bool_decide(f=strlit "state_restore")).
Example round_restore_routes:
forallb(Ywg[strlit "finish_child";strlit "frame_epilogue"]restore_body_mark YlBa)(functions guestAst)=true/\
excludes_site restore_body_mark YlBa YV=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YlBb {F}(s en:state 64 F):code s=Yi ->reached YV s(Yh guestFn_state_restore)en ->
exists b u,(b=Qcx.finish_body \/b=Yh guestFn_frame_epilogue) /\ reached YV s b u/\reached b u(Yh guestFn_state_restore)en.
Proof.
intros C At;destruct round_restore_routes as(R1&R2).
destruct(YtY _ _ _ R1 YV s _ en C R2 At eq_refl)as(f&c&x&args&b&ls&rt&Nm&Ac&Here&Enter&In).
exists b,(set_locals ls(dec_clock x));split.
- unfold named in Nm;cbn[existsb]in Nm;rewrite Bool.orb_false_r in Nm;apply Bool.orb_true_iff in Nm.
pose proof Enter as(vs&_&Look&_).
destruct Nm as[H|H];apply bool_decide_spec in H;subst f.
+left;assert(Fn:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcx.finish_body,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(YP _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
+right;assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],((Yh guestFn_frame_epilogue),One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(YP _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
- split;[|exact In];eapply reached_child;[exact Ac|].
destruct c;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Enter.
Qed.
End QdVI.

Module QdVJ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMO QkU QaD Qa0 Qac.

Import QIV Qc7 Qat QaE Qfp Qgk QeS.
Lemma YlBc {F} name sh e p(s t:state 64 F)k:
evaluate(Dec name sh e p,s)=(None,t) ->source_work YI(Dec name sh e p)s=Some k ->
exists v u j,eval s e=Some v/\ evaluate(p,set_var name v s)=(None,u) /\ t=YcQ s u name/\ source_work YI p(set_var name v s)=Some j/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-Ybb in W.
destruct(YaN YI p entry)as(j&J);rewrite J in W.
destruct(evaluate(p,entry))as[r u]eqn:R;injection E as -> <-;injection W as<-.
exists v,u,j;auto 8.
Qed.
Theorem YlBd {F}(s t:state 64 F)log n k:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
source_work YI journal_body s=Some k ->
let i:=(n-n2w 1)%w in let slot:=YgQ log i in
exists en fin j,source_work YI YeJr en=Some j/\ k=19+j/\ w2n i+1=w2n n/\Ya en(strlit "r")slot/\
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yj s slot 8)) /\
memory en=memory s/\code en=code s/\Yl en=Yl(set_global journal_key(ValWord i)s) /\globals en=globals s|+(journal_key,ValWord i) /\
reached journal_body s YeJr en/\evaluate(YeJr,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros J N Pos Run Work;cbn zeta;rewrite YeJu in Run,Work.
destruct(Ya4 _ _ _ _ Run)as(mid&Dec&Tail).
rewrite Ybb in Work;cbn[work_layer]in Work;rewrite Dec,<-Ybb in Work.
destruct(YaN YI YeJt mid)as(j0&J0);rewrite J0 in Work;injection Work as<-.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-|discriminate Dec].
set(i:=(n-n2w 1)%w)in*;set(u:=set_global journal_key(ValWord i)s)in*.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlBc _ _ _ _ _ _ _ Tail J0)as(r&after&j1&Er&Tr& -> &J1& ->);rewrite(Yd4I u log i Ju Nu)in Er;injection Er as<-.
set(slot:=YgQ log i)in*;set(a:=set_var(strlit "r")(ValWord slot)u)in*.
destruct(YlBc _ _ _ _ _ _ _ Tr J1)as(tab&endtab&j2&Et&Tt& -> &J2& ->).
assert(R:Ya a(strlit "r")slot)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as<-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in*.
destruct(YlBc _ _ _ _ _ _ _ Tt J2)as(key&fin&j&Ek&Tk& -> &J3& ->).
assert(Rb:Ya b(strlit "r")slot)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(YeJo b slot 8 key Rb Ek)in Tk,J3.
exists(set_var(strlit "key")(Val(Yj b slot 8))b),fin,j.
split;[exact J3|split;[change(1+(4+(6+(3+(5+j))))=19+j);lia|]].
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold Yj;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite YeJu;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(Yd4I u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite<-(YeJo b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End QdVJ.

Module QdVK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.
Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ Qa3 QeS QdUj QMO QIV QkU QdUZ Qyo QdVE QYQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YlBe {F}(s t:state 64 F)hp row k rate:
YK7 s hp row ->12<=rate ->
evaluate(YeJn,s)=(None,t) ->
source_work YI YeJn s=Some k ->
k+rate*room t<=60728+rate*room s.
Proof.
intros Ready0 Rate Run Work;pose proof Ready0 as(M&Ts&Ptr&L&R).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YeJm(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkC _ _ _ _ Run))]. }

destruct(YZ7 _ _ _ Look)as(tab&key&val& -> &T&K&V).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YaN YI(Yh guestFn_htab_set)en)as(j&J).
assert(Ready:YK7 en hp row).
{ split;[exact M|split;[|exact(conj Ptr(conj L(YCO s en hp row eq_refl R)))]].
unfold YeJm in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite Ts in Args.
destruct(eval s(Var Local(strlit "key")))in Args;[|discriminate Args].
destruct(eval s(YeJk 24))in Args;[|discriminate Args].
injection Args as Eq _ _;rewrite Eq;exact T. }
pose proof(YlAG en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(YlAH _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold YeJn in Work;rewrite Ybb in Work;cbn[work_layer]in Work;unfold Yih in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkC _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(7+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.

Lemma YlBf {F}(s:state 64 F)hp row:YK7 s hp row ->
Qc9.YbL s YeJq 60723.
Proof.
intros(M&Ts&Ptr&L&R).
apply(YaXD s(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]60720).
intros vs b ls rt Args Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ts in Args.
destruct(FLOOKUP(locals s)(strlit "key"))in Args;[|discriminate Args];injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
apply YlBW with(hp:=hp)(r:=row);split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact L|eapply YCO;[|exact R];reflexivity]]]].
Qed.
Lemma YlBg {F}(s t:state 64 F)hp row k rate:
YK7 s hp row ->12<=rate ->
evaluate(YeJr,s)=(None,t) ->source_work YI YeJr s=Some k ->
k+rate*room t<=8+60728+rate*room s.
Proof.
intros Ready Rate E W;pose proof(proj1 Ready)as M;unfold YeJr in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s YeJl)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _);rewrite<-Ybb in W.
- destruct(YaN YI YeJn s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YlBe s t hp row j rate Ready Rate E J).
change(7+j+rate*room t<=8+60728+rate*room s);lia.
- destruct(YaN YI YeJq s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YlBf s hp row Ready _ _ _ E ltac:(discriminate)J).
assert(Same:room t=room s).
{ unfold room,Ysq;rewrite(YbG(strlit "heap_ptr")_(Ybx _ 10)YeJq ltac:(vm_compute;reflexivity)s t _(proj1 M)E);reflexivity. }
rewrite Same;change(7+j+rate*room s<=8+60728+rate*room s);lia.
Qed.
End QdVK.

Module QdVL.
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
Import QaA Qgd Qb4H Qqp Qb8D QVS Qar QY QU QAZ Qxs Qth QkU Qd5 QQ Qb4C Qac Qb8U QCo Qb8X Qb8Y Qb8c QJO QaR QN Qas Qad Qct QT QzR QiH Qkk QlP Qaq Qa3 Qib Qb6 Qb8F Qb8d QaC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QdVJ QdVK Qfp Qgk QeS Qmy QaE Qat.
Theorem YlBh {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv k:
let builder:=BuilderKeyBuffer buf in
mapped w ->
Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->source_work YI journal_body(dec_clock w)=Some k ->
k+12*room u<=60755+12*room w.
Proof.
intros builder Mw LiveW Guard Nz B Work.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(YapJ w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YlBd(dec_clock w)u log count k Jl Count ltac:(lia)B Work)as(en&fin&j&J& -> &_&_&T&K&_&_&FrEn&Gl&_&Run&FrU).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YQP(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YCA w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yx q));unfold sourceBase in Low;lia. }
pose proof(Yf3P w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.

destruct Target as(h0&row&P&Addr&Row&_).
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(h0=h)by(unfold Yo in He,P;rewrite He in P;now injection P);subst h0.
assert(Ready:YK7 en h row)by(exact(conj Men(conj(eq_trans T(f_equal(fun a=>Some(ValWord a))(eq_sym Addr)))(conj P(conj Lim(proj1 Row)))))).
pose proof(YlBg en fin h row j 12 Ready(N.le_refl _)Run J)as Paid.
assert(Same:room en=room w)by(unfold room,Ysq;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(End:room u=room fin)by(unfold room;rewrite(f_equal(@globals _ _)FrU:globals u=globals fin);reflexivity).
rewrite End,<-Same;lia.
Qed.
End QdVL.

Module QdVM.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE Qa4 QJ Qgk Qfp.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Theorem YlBi {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:Yb7 C root start body terminal ->
(forall s n v r t k,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->reached root start body(dec_clock s) ->mapped s ->has_heap s ->
evaluate(body,dec_clock s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->
source_work YI body(dec_clock s)=Some k ->k+C*room t<=price+C*room s) ->
(forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->
forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->
Yfx C s(While g body) (terminal+YI(While g body)+(YI(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaN YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[owed resumes]in X;
try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back s n v _ u j I G Nz(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H B ltac:(auto)J)as Stay;

destruct next as(m&smaller&next);
destruct(YaN YI(While g body)u)as[h Hw];
destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);
rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End QdVM.

Module QdVN.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QY Qxd Qds Qbw Qac Qay QaV QaZW Qbo QKg QaN Qdb QaB QaY QrM QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QaCw Qah QrR QbBQ Qab QbE.



Import QN QT Qc2 QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import QdMb QdVF QdUn QdUj Qfp Qgk QIV Qar QdVL QdVH QdVG QWu QdVM Qjh Qxs QeS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YlBj {F}(s:state 64 F):=forall x,witer journal_guard journal_body s x ->
exists bs pl rows n bo arr tx log buf address msg fence first prior,
Yrl x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior.
Theorem live_loop {F} (s:state 64 F):
YlBj s ->mapped s ->has_heap s ->
Yfx 12 s YFB(restore_pass+4+YlBY 60723*YDI s).
Proof.
intros P M Hp.
refine(YlBi 12 YFB s journal_guard journal_body(fun st n=>n=YDI st/\ witer journal_guard journal_body s st)
60755 restore_pass _ _ _(YDI s)s(reached_root _ _)M Hp(conj eq_refl(wi0 _ _ _))).
- apply YzW;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye6 F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x m v r t k(_&Wi)G Nz R Map Heap E[->| ->]W.
+destruct(P x Wi)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&prior&Lv).
exact(YlBh x t bs pl rows n bo arr tx log buf address msg fence first prior v k Map Lv G Nz E W).
+exfalso;exact(Yio journal_body eq_refl(dec_clock x)t _ E).
- intros st n v res u _ Map(-> &Wi)Guard Nz Pos Run Nt.
assert(Positive:0<YDI st).
{ destruct(YapJ st v Guard Nz)as(snap&len&S&L&Less);unfold YDI,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(Yio journal_body eq_refl(dec_clock st)u _ Run).
+exists(YDI u);split;[exact(YapK(dec_clock st)u v Map Guard Nz Run)|split;[reflexivity|eapply wi1;[exact Wi|exact Guard|exact Nz|lia|exact Run|auto]]].
Qed.
Theorem live_work {F}(s:state 64 F):
YlBj s ->mapped s ->has_heap s ->
YDI s<=524288 ->
Qc9.YbL s(Yh guestFn_state_restore)YLU.
Proof.
intros P M Hp Bound r t k E Good W.
pose proof(live_loop s P M Hp)as B.
assert(H:room s<=2952790017)by(destruct Hp as(low&h&A&_&Z);rewrite(YDg s h A Z);change(w2n Yz)with 2952790016;lia).
pose proof(N.mul_le_mono_l _ _(YlBY 60723)Bound)as L;unfold YLU,YlBZ.
change(evaluate(Seq YFB(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YFB(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W;destruct(evaluate(YFB,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(proj1(B _ _ _ Loop Good J));change(1+j<=restore_pass+7+YlBY 60723*524288+12*2952790017);lia.
- rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(proj1(B _ _ _ Loop ltac:(discriminate)J));change(1+(j+2)<=restore_pass+7+YlBY 60723*524288+12*2952790017);lia.
Qed.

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
Import QaA Qgd Qar QT QdC QSD Qxw Qb4D QaC Qds QkU QQ Qb8e QN QaQ Qct Qqp Qb6 Qb4H Qac Qad Qjh.
Open Scope N_scope.
Theorem payment_undo_work {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yaw en ->YbM bs tx log bo arr floor ->
YrL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
Qc9.YbL en(Yh guestFn_state_restore)YLU.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv).
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }

refine(live_work en _ M _(remaining_capacity en rn N Cap)).
- intros w Wi;exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,prior.
exact(YetO en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi).
- destruct Rt as(hp&old&fresh&warm&Ptr&_&Lim&_).
exists 0,hp;exact(conj Ptr(conj(N.le_0_l _)Lim)).
Qed.
End QdVN.

Module QdVO.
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
Import SourceSemantics Parameters.
Import asm.
Import QaA Qgd Qbfv QbWX Qbfw Qbfx Q3a Qbrf Qbrg Q5J Q7a Qb6 Qqp Qar QY QT QU QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QkU QQ Qbn QJ Qac Qag QcZg Q7b QcZL QcZd Qb8g Q5n QcQk QcQo QeN Qjh QN Qba Qgn Qct.
Import Parameters.
Import SourceSemantics.
Import QdVN QWu QdCe Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma live_entry_credit {F}(x y:state 64 F):
mapped x ->YjlS x ->Yl y=Yl x ->
YbL y(Yh guestFn_state_restore)YLU.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live)Eq.
refine(payment_undo_work y bs pl rows n bo arr tx log buf address msg fence first floor _
(Yce x y Eq Links)Geo
(Y79 x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Eq Live)).
change(mapped(Yl y));now rewrite Eq.
Qed.
Lemma parked_entry_credit(x y:T)frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
YQN x frames bs pl rows n bo arr tx log buf msg fence first ->
Yl y=Yl x ->YbL y(Yh guestFn_state_restore)YLU.
Proof.
intros M Links Geo((address&Live) &_)Eq;refine(live_entry_credit x y M _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QdVO.

Module QdVP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOe QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 QSR Qa0 QwB Qk8 Qac.

Import QQ5 Q29 QyU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QBF QdT.
Definition YlBk {F}(e u:state 64 F):=
Yl u=Yl e \/exists en z exn,Yl en=Yl e/\
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")exn),z) /\Yl u=Yl z.
Lemma YlBl {F}(e u:state 64 F)q args:
code e=Yi ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "state_restore")args ->
YlBk e u.
Proof.
intros C R Here.
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
clear P R.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(w&Test&Pa&Ra)];[notsite Here|].
destruct(negb _)in Pa,Ra.
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
adv Pa Ra Here.
destruct(tif _ _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|(ww&T&Pb&Rb)];[notsite Here|].
destruct(negb _)in Pb,Rb.
2:{ destruct(lreach_first _ _ _ _ Rb)as[(_& ->)|(? & ? &Bad&_)];[left;reflexivity|inversion Bad]. }
adv Pb Rb Here.
destruct(lreach_first _ _ _ _ Rb)as[(-> &_)|(p&x&Edge&Rx)];[notsite Here|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ Rx)as[(-> &_)|(p' &x' &Edge' &Rx')];[notsite Here|].
inversion Edge';subst.
- destruct(lreach_first _ _ _ _ Rx')as[(_& ->)|(? & ? &Bad&_)];[|inversion Bad].
right.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(Exception _ _),_) |- _=>
destruct En as(vals&_&Look&_);cbn[code set_var set_locals]in Look;
rewrite C in Look;lookup_merge_table_body Look(Yh guestFn_create_finish);
do 3 eexists;split;[|split;[exact Run|reflexivity]];reflexivity end.
- exfalso;pose proof(YfB _ _ _ _ _ _ Rx' Here)as I;vm_compute in I;exact I.
Qed.
End QdVP.

Module QdVQ.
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
Import SourceSemantics Parameters.
Import asm.
Import QaA Qgd Qbfv QbWX Qbfw Qbfx Q3a Qbrf Qbrg Q5J Q7a Qb6 Qqp Qar QY QT QU QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QkU QQ Qbn QJ Qac Qag QcZg Q7b QcZL QcZd Qb8g Q5n QcQk QcQo QeN Qjh QN Qba Qgn Qct.
Import Parameters.
Import SourceSemantics.
Import QdVN QWu QdCe Qc9.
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
Import QIF QbWW Qbfu QA9 Q3a QpV QvS Qb6 Qqp Qar QY QT QU QN5 Q7V QBF QUw QSD Qb4D QZ Qap QaF Qpe QaC QkU QQ Qac Qjh QN Qad Qam Qay Qao QdVO QdVP Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma caught_any {F}(s en z h:state 64 F)child err:
mapped s ->YF s child ->Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
Yl h=Yl z ->
YMH s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Pre;exact M).
assert(Ae:YF en child)by(change(YF(Yl en)child);rewrite Pre;exact A).

destruct(Ygli en child z err Me Ae Run)as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals _ _)End)(eq_trans G(f_equal(@globals _ _)Pre)))
(conj(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D(f_equal(@memaddrs _ _)Pre)))
(conj(eq_trans(f_equal(@be _ _)End)(eq_trans B(f_equal(@be _ _)Pre)))_))).
intros a H;rewrite(f_equal(@memory _ _)End:memory h=memory z),<-(f_equal(@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.

Lemma caught_any_credit(s en z h y:T)child frames err bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YH child ->YF s child ->
Yaw s ->YbM bs tx log bo arr floor ->
Ycp s bs tx msg fence first frames ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
Yl h=Yl z ->
YQN s frames bs pl rows n bo arr tx log buf msg fence first ->
Yl y=Yl h ->YbL y(Yh guestFn_state_restore)YLU.
Proof.
intros M Fr Act Links Bounds Reserve Pre Run Caught Park Eq.
destruct Reserve as(owns&Rt&Seg);destruct Park as((address&Live) &Sep).
pose proof(caught_any s en z h child err M Act Pre Run Caught)as Fee.
destruct(YiJG s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }

destruct(YiJN s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fr Fee Bounds Live)as(L&MoveSep).
refine(live_entry_credit h y Mh _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj(Lh Links)(conj Bounds L)).
Qed.
Theorem finish_undo_site(s u y:T)q args child frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YH child ->YF s child ->
Yaw s ->YbM bs tx log bo arr floor ->
Ycp s bs tx msg fence first frames ->
YQN s frames bs pl rows n bo arr tx log buf msg fence first ->
lreach(Yh guestFn_finish_child)s q u ->YN q(strlit "state_restore")args ->
Yl y=Yl u ->YbL y(Yh guestFn_state_restore)YLU.
Proof.
intros M Fr Act Links Geo Seg Park Path Here Eq.
destruct(YlBl s u q args(proj1 M)Path Here)as[Direct|(en&z&exn&Pre&Run&Caught)].
- exact(parked_entry_credit s y frames bs pl rows n bo arr tx log buf msg fence first floor M Links Geo Park(eq_trans Eq Direct)).
- exact(caught_any_credit s en z u y child frames exn bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Pre Run Caught Park Eq).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkh Qcw QT Qda Qcv Qax Qiq QbN QiY Qbl QkS QcT QQ Qdv Qaw QfM QdG Qaf QJ QN Qmr QNf QG QjX Qae.

Open Scope N_scope.

Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import panProps.

Import Qcc6 Qcc5 QcZS.
Local Opaque evaluate Yi guestAst.


Import HostMemory.
Import QadN.
Import Lia.
Import QdBt Qcc7 Qb8g Qxw QcI QdBu Qaa.


Import QdCe Qckr Qckt Qcku Qcks Qck Qax QrP QhH Qap QdC Qao QJ Qac QQ.
Local Abbreviation RS:=(state 64 HostMemory.HostMemory).
Local Definition restore_body_mark(p:prog 64):=match p with
|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(YqF restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaG(YhU restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Import QbU QQO QJR Qckt.
Local Example restore_lexical_scope:
List.forallb(YaG Yitu(Ydr Yik8))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_restores(s:T)child frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YH child ->YF s child ->
Yaw s ->YbM bs tx log bo arr floor ->
Ycp s bs tx msg fence first frames ->
YQN s frames bs pl rows n bo arr tx log buf msg fence first ->
Yb2(Yh guestFn_finish_child)s(Yh guestFn_state_restore)YLU.
Proof.
intros M Fr Act Links Geo Seg Park x r t k Path Mx.
destruct(Yf8 _ _ _ unique_restore_decl restore_parents(Yh guestFn_finish_child)s x _(proj1 M)
ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)
as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yitu p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct finish_lexical_scope as(_&C&B).
pose proof(YMG _ _ _ _ _ _ restore_lexical_scope C B(proj1 M)At Mark)as Lex.
exact(finish_undo_site s u(set_locals ls(dec_clock u))p args child frames bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Links Geo Seg Park Lex Here eq_refl r t k).
Qed.
End QdVQ.

Module QdVR.
Import Qgd Qap Qcaf Qcag QcZg Q7b QcZe QcZ6 Qie Qia QcK6 Qkt Qmq Qbe Qa4 QwT Qiv Qh0 Qa2 QjB QU QcZ QaO QwY Qcg Qar Qdg QbB Qjf QUF Qqp QcZu Qbfx Qd1.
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
Import Qb6 QY QdC Qcx QZ QaF QcO QQ QaL Qcm Qab Qcu QJ QaV Qac QcZS Q6Q QkO QcK4 QlZ QcJ QiI Qkm Qaa QN Qaz Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import Qd3W Qd3X Qd3V QbY Qba QfN QcZ6 QT QJ QdVQ QWu.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.



Theorem history_undo_budget start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)) ->
forall x a ep en z result child rec parent prev rest,
QbB.driver_prefix head x ->Yao Yar x=true ->lower+1<=clock x ->
live_history L head x ->L x ->Yl a=Yl x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
YjQl x ->YaK x child rec((parent,prev)::rest) ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
reached driver head Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(result,z) ->lower<=clock z ->
Yb2(Yh guestFn_finish_child)en(Yh guestFn_state_restore)YLU.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest
Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(Yce x a Same(proj2(proj1 Lx)))
(Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same(Storage child rec _ Current))Epi)
as(EpLinks&Protected&_).
pose proof(Yce ep en Entry EpLinks)as Links.
pose proof(Yoy x a en(Ymx x a Same)
(Yoy a ep en Protected(Ymx ep en Entry)))as High.
destruct(YYj start x ep en Bank Test Entry High)
as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
pose proof Current as(A&B&Spill);pose proof Chain as(C&D&Spill0).
rewrite C in A;injection A as<-;rewrite D in B;injection B as<-.
pose proof(Yls x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(Yidt start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor
Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).

destruct Ready as(_&ev&r&p&pr&k&m& (Ev&R&_) & (P0&P8&_) &_&_&_&_&_&_&_&Seg&_).
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
rewrite(proj1 Link)in P0;injection P0 as<-;rewrite(proj1(proj2 Link))in P8;injection P8 as<-.
exact(finish_restores en kid((parent,prev)::nil)bs pl rows n bo arr tx log buf msg fence first floor Me Fc Act Links Geo Seg Park).
Qed.
End Driver.
End QdVR.

Module QdVS.
Import QT QJ QWu QdVR Qgd Qap Qcaf Qcag QcZg Q7b QcZe QcZ6 Qie Qia QcK6 Qkt Qmq Qbe Qa4 QwT Qiv Qh0 Qa2 QjB QU QcZ QaO QwY Qcg Qar Qdg QbB Qjf QUF Qqp QcZu Qbfx Qd1.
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
Import Qb6 QY QdC Qcx QZ QaF QcO QQ QaL Qcm Qab Qcu QJ QaV Qac QcZS Q6Q QkO QcK4 QlZ QcJ QiI Qkm Qaa QN Qaz Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import Qd3Y Qd3W Qd3X QbY Qba QfN QcZ6 Qd3Z Qd0v Qd0u QdD QrS QcP4 Qb0t Qbe Qa4 Qix QbH QaX QBk Qd3V Qai Qdg QbB Qov QbC QG Qcf Qcc8 Qcc7 QV6 Qwy.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=
exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,
YjLf bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\
Ykb head(cut+1)(YjLe bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Import QaY QaU.
Definition undo_driver_heads(start:T)lower:=forall head x,
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->lower+1<=clock x ->YbR start x ->
YjQl x/\
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(r,z) ->lower<=clock z ->Yb2 Qcx.finish_body en(Yh guestFn_state_restore)YLU).

Definition undo_driver_dispatch_at(x:T)lower:=(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(r,z) ->lower<=clock z ->Yb2 Qcx.finish_body en(Yh guestFn_state_restore)YLU).

Theorem undo_driver_active_site input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->
forall head x,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->cut+1<=clock x ->YjQl x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut) ->
undo_driver_dispatch_at x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(YdO _ _ _ _ _ Route)as Path.
pose proof(Y5S _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)
as(bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&owns&Pack&Fuel).
destruct(Ycu _ _ _ U0 P0)as(U&P).
destruct(YjLi bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)
D U P Seeds Pack Fuel)as(Keep&Heads&_).
destruct(Keep x Pre On Tick)as(Hist&Live).
destruct(Heads x Hist On Tick)as(Active&Storage).
pose proof Pack as((Site&Origin&M) & (_&Nib&Sponge&Low&Floor&PL&Bound&Geo&Room) &_&Cover&_).
assert(HeapWords:forall enS,reached driver head Qcx.finish_body enS ->Ybt enS log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcx.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcx.finish_body enS ->Ybt enS log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
Yqx).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXp input ctxt s0 k cut Qcx.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcx.finish_body enS ->Ybt enS log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygm start Qcx.finish_body enS).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YHj input ctxt s0 k cut Qcx.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin
(Yn _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yck head x Pre)as Loop.
destruct(YeQ x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YjQp _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a&f&_&Same&Epi&Test&End).
assert(Eq:Yl en=Yl f)by(transitivity(Yl(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(history_undo_budget bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest
Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq
(Yn _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.

Theorem undo_driver_from_active input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->
(forall head x,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->cut+1<=clock x ->YbR start x ->
YjQl x/\(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut)) ->
undo_driver_heads start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved&Data).
split;[exact Saved|].
exact(undo_driver_active_site input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.

Import Qgd Qap Qcaf Qcag QcZg Q7b QcZe QcZ6 Qie Qia QcK6 Qkt Qmq Qbe Qa4 QwT Qiv Qh0 Qa2 QjB QU QcZ QaO QwY Qcg Qar Qdg QbB Qjf QUF Qqp QcZu Qbfx Qd1.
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
Import Qb6 QY QdC Qcx QZ QaF QcO QQ QaL Qcm Qab Qcu QJ QaV Qac QcZS Q6Q QkO QcK4 QlZ QcJ QiI Qkm Qaa QN Qaz Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import Qd3Y Qd3W Qd3X QbY Qba QfN QcZ6 Qd3Z Qd0v Qd0u QdD QrS QcP4 Qb0t Qbe Qa4 Qix QbH QaX QBk Qd3V Qai Qdg QbB Qov QbC QG Qcf Qcc8 Qcc7 QV6 Qwy.

Import Qd3a Qm8 Qny QlB Qzp Qyt Qlq QxM QwU Qln Qcy QkG QaM.

Import Qd3h Qbaz Qbv5 QfA.

Import Qd3i.
Theorem undo_driver_from_saved input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjRq start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.

apply(undo_driver_from_active input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply YjRp;exact(Saved head x At Pre On Time Bank)|].
exact(YjRo input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QdVS.

Module QdVT.
Import QT QJ QWu QdVR QdVS.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u Qd3v.
Open Scope N_scope.
Theorem undo_driver_from_dispatch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjT3 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(undo_driver_from_saved input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YjSE input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(YjSF input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open&Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D):mapped start)
(Yn _ _ _ _ _ _ At(Yck head x Pre)))as Mx.
destruct(YaN YI YV(dec_clock x))as(j&W).
destruct(YnJ(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc&u&b&n&Pc&Byte&Call&_&End&_)].
- exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 QZ Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QY QbY QgA Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import QcPS QUl Q6r BBCopy Qlx Qus.
Import QaF Qd3z.
Open Scope N_scope.
Theorem undo_driver_after_reads input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTH start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_from_dispatch input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YjTD input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(Yn _ _ _ _ _ _ H(QcO.Yck head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YeQ x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YaN YI YV(dec_clock x))as(j&W).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YlR _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaE _ _ _ _(QcO.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(YjRn input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(YjTE b))as[Plain|Other].
- destruct(YjTF input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(Y7H input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base&n& (G0&ev0&rec0&E&_&Al&_) &Cap).
assert(Pay:Y7O x).
{ split;[exists n;split;[exact G0|unfold Yayu;lia]|].
intros child A;unfold YF in A,E;rewrite E in A;injection A as<-;exact Al. }
destruct(YHZ _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiFp x site Pay eq_refl Ready)as(Copy&Store&_).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64
(YyG start site cut M(Yae _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as((hp&old&fresh&warm&_&_&Max&B&T&F&Msg&EndHeap&Ptr&_) &_).
change(w2n Yz)with scratchStart in Max.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(YjTG input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY QgA Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QZ QaF QcPS QUl Q6r BBCopy Qlx Qus QY QbM QbRo QQT QbEv QbBe.
Import Qd40.
Open Scope N_scope.
Theorem undo_driver_after_memory input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTM start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_reads input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(YjTL site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_&_&Buf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(YjTJ input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY QgA Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QZ QaF QcPS QUl Q6r BBCopy Qlx Qus QY QbM QbRo QQT QbEv QbBe.
Import Qd40 QbS2 Qbfm Qet Qzg QcA Qd5 Q5t Qff Qbw Qd41.
Open Scope N_scope.
Theorem undo_driver_after_log input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
saved_log_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_memory input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& ((_&Full) &_) &_).
destruct(Full ev rec tail C)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yad site ev)by exact Bf.
destruct(YuG site ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybp site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydy site ev)as Al.
destruct(YgEW start site u root stack ev rec tail l(w2n b)_ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank&_).
apply(YEZ x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YglG start site u root stack ev rec tail l(w2n b)_ _ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YzZ ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v Qjq QbF QbZ QnO QkF Qb4 QaX Qd3l Qd3k Qd3j QbI Qh7 Qa6 QaL QbB Qdg Qd3n Qaa QcO Qbe Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY Qi8 Qd3u Qc4 QnH Qd3y Qcm QaM Qxc Qyt QTS Qs6 Qjf Qie QrS Qar Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QaF QcPS QUl Q6r BBCopy Qlx Qus QbRo QQT QbEv QbBe.
Import Qd40 QbS2 Qbfm Qzg QcA Qd5 Q5t Qff Qbw Qd41 QdC QXd Qeo Qbg QbY4 Qxf QbMw QbHk QbHn QbHm QY QT QU QeZ Qd3 QZ QFs QaU Qoo QcJp Qa8 QCY QaE Qac QWR QhT Qiu QGL Qa2 Qat QkM Qaz Qby Qgy QS8 QcJr QkP QbXq Qc7H Qc7G Qkv QgA Qfb Qb3 Qet QGW QAT QGa QaJ Qap QbM Qaj QwN QEe QaC QgF QQ QbP Qbm QsJ Qab QJ Qgr Qag QUG QcVN QeN Qkm QaI QN Qaq QG Qae Qd42.
Open Scope N_scope.
Theorem undo_driver_after_transient input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTR start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_log input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as(Rt&_&Before&After&_&_&_&J&Cap).
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YjTQ input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first
D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QbY QgA Qi8 Qd3u QnH Qd3y Qcm QaM Qxc QTS Qs6 Qjf Qie QrS QaI Qar Qap Qcf.
Import Qd3z Qi4 Qbcx Qbg4 QTL Qi7 QiR QoC QZ QaF QcPS QUl Q6r BBCopy Qlx Qus QY QbM QbRo QQT QbEv QbBe.
Import Qd40 QbS2 Qbfm Qet Qzg QcA Qd5 Q5t Qff Qbw Qd42 Qd43 Qd44 Q7Y Quo Qef Qyt Qc4 Qd45.
Open Scope N_scope.
Theorem undo_driver_after_self input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
saved_self_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_transient input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H(QcO.Yck head x Pre)))as Mx.
destruct(YaN YI YV(dec_clock x))as(j&Work).
destruct(YjTV(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaE _ _ _ _(QcO.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(YjTU input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open
(Y7H input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)
as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Ix&Target).
pose proof(Yfo x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(YfT bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YiAp input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words&_).
apply(YEZ x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(YjTT input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(YzZ ev rec i Fe Gap Choice))
(YJz site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN QJ QG QaJ Qai Qan Qa8 QbP QqH Qfv QdH Qbcx Qd3 QMM QgF QQ Qaj Qab QGL QUG QjA QaV Qaa Qag QbSC Qbcy QVE QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qxc Qb4 Qak Qac Qd3l Qj8 Qd3y Qav BBCopy QaF Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd45 QbY QlZ Qet QwN QeN Qb6 Qkm QbM Qkz QcVT QZ Qbb4 Qfb.
Import Qd46.
Open Scope N_scope.
Theorem undo_driver_after_accounts input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTY start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_self input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycp site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yev(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yh7 site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(YiUt input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YzZ ev rec i Fe Gap Choice)as(Unt&Hand).
exact(YjTX input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr
D Acc Site U P ltac:(lia)Floor Order Nest(YcD site ev rec Ex)
(conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear)
(YJz site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
Qed.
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
Import QN QJ QG QaJ Qai Qan Qa8 QbP QqH Qfv QdH Qbcx Qd3 QMM QgF QQ Qaj Qab QGL QUG QjA QaV Qaa Qag QbSC Qbcy QVE QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qxc Qb4 Qak Qac Qd3l Qj8 Qd3y Qav BBCopy QaF Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd45 QbY QlZ Qet QwN QeN Qb6 Qkm QbM Qkz QcVT QZ Qbb4 Qfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QjA QbSI QbSJ QbXq QPb QgA Qfb Qet Qan QaJ QZ QfN QaF QbM Qaj QgF QqH QOl QcNd QcNe QdH QQ Qa8 QbP Qbm Qfv QsJ Qab Qai QJ Qac Qag QcVV QcNX QcVS QeN QN QGL QG Qd8.
Import Qd46 QcVW Qd47 Qbfk Qd48.
Open Scope N_scope.
Theorem undo_driver_after_extcopy input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTe start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_accounts input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycp site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yev(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yh7 site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YiUv input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YzZ ev rec i Fe Gap Choice)as(Unt&Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_&Top&_).
rewrite Yq in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YjTd input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr
(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand
(YJz site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN Qbm Qah QaJ Qa9 Qkm QKx QJ QT Qac Qa2 Qao Qkb QcKM QG Qb3 Qap QdH Qai Qvr QbM BBCopy Qav Qj8 QY QQ Qaj Qkv QwN Qab QcKG Qby Qaz QEe Qc8 QcKF Qbcx QZ Qbb4 Qfb QUG Qag Qsu Qaa Qff QDf QbgO QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qxc Qb4 Qak Qd3l Qd3y QaF Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd48 QbP QbY QlZ Qet Qia QcKx QNW.
Import Qd49.
Open Scope N_scope.
Theorem undo_driver_after_sload input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTg start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_extcopy input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(Yi2j input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site(proj2 L) (proj1 StorageSite))as(Head&_).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qa9 Qkm QKx Qa2 Qao Qkb QcKM QG Qb3 QdH Qai Qvr QbM BBCopy Qaj Qkv QwN Qab QcKG Qby Qaz QEe Qc8 QcKF Qbcx Qbb4 QUG Qag Qsu Qaa Qff QDf QbgO QaL QbB Qa4 Qd3i QkG Qxc Qd3l Qd3y Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd48 QlZ Qet Qia QcKx QNW.
Import Qd49 Q1q Qe4 Qjo QfY QAu Qd3u QtZ Qd3x Qmw QMM Qok Qb6 Qbaz Qbb0 Qd3 QgA Qh7 Qj8 Qfb QfN QbY QaF QaO QbP Qcu Qcg Qoy QmS Q89 Qi5 Qi8 QoN Qc4 QJ Qbe Qav Qbb3 QbR9 Qdg QbRo QQT QnH Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0 QaX QnV Qd4A.
Open Scope N_scope.
Theorem undo_driver_after_short input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
YjTj start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_sload input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaN YI YV(dec_clock x))as(j&Work).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(YjT2 input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YjTi(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(YeJ site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No
(YBg(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(Yxq _ W)as(J&Ji&_).
exfalso;exact(Yi0d b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev&rec&tail&root&stack&Live0&Nest&Spill&_).
pose proof(proj1 Live0)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:Ydw site u ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfg5 site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YF site ev)in Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg43 site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(YzZ ev rec i Fr Gap I)as(A&C).
exact(proj2(Yfg7 site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
Qed.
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
Import Qah Qa9 Qkm QKx Qa2 Qao Qkb QcKM QG Qb3 QdH Qai Qvr QbM BBCopy Qaj Qkv QwN Qab QcKG Qby Qaz QEe Qc8 QcKF Qbcx Qbb4 QUG Qag Qsu Qaa Qff QDf QbgO QaL QbB Qa4 Qd3i QkG Qxc Qd3l Qd3y Qlx Qd40 Qd3n QdD Qm8 Qny QlB QfA Qd48 QlZ Qet Qia QcKx QNW.
Import Qd49 Q1q Qe4 Qjo QfY QAu Qd3u QtZ Qd3x Qmw QMM Qok Qb6 Qbaz Qbb0 Qd3 QgA Qh7 Qj8 Qfb QfN QbY QaF QaO QbP Qcu Qcg Qoy QmS Q89 Qi5 Qi8 QoN Qc4 QJ Qbe Qav Qbb3 QbR9 Qdg QbRo QQT QnH Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0 QaX QnV Qd4A Qd4B QuP Qru Qd42 QjT Qd4C Qd4D.
Open Scope N_scope.
Theorem undo_driver_after_store input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
dispatch_ready 85(YwT cut)start cut ->YjTt start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(undo_driver_after_short input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(Yxq _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yia start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YjTq input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak
D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem undo_driver_from_launches input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
dispatch_ready 85(YwT cut)start cut ->dispatch_ready 255 Yvt start cut ->YjTv start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(undo_driver_after_store input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold YjTK in W;cbn[List.In]in W|-*;intuition lia. }
destruct(Yxq _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YjTs input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia)
(Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words&Slots).
exact(YEZ x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qa9 QKx Qa2 Qao Qkb QcKM Qb3 QdH Qvr QbM BBCopy Qkv QwN QcKG Qby Qaz QEe Qc8 QcKF Qbcx Qbb4 QUG Qag Qsu Qff QDf QbgO Qxc Qd3l Qd3y Qlx Qd40 Qd48 QlZ Qet Qia QcKx QNW.
Import Qd49 Q1q Qe4 Qjo QfY QAu QtZ Qd3x Qmw QMM Qok Qb6 Qbaz Qbb0 Qd3 QgA Qh7 Qj8 Qfb QfN QbY QaF QbP Qcu Qcg Qoy QmS Q89 Qi5 Qi8 QoN Qc4 Qav Qbb3 QbR9 QbRo QQT QnH Qbc QzH QT Qaw QU QZ Qay Qap QaD Qdt QaG QaK Qbf QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qwj QcK Qdh QbL Qx4 Qa0 QnV Qd4A Qd4B QuP Qru Qd42 Qd4D QcRn Qsv Qs2 Qbv5 Qd3m Qba QaO QIg QcZ Qj1 Qkm QjT QaR QN QG QJ QaL QbB Qa4 Qbe QaX Qd3i QkG Qdg Qb4 Qak QaJ Qac Qd3n Qai QdD Qm8 Qny QlB QfA Qd3o Qab Qaa QcO QQ Qaj QaE Qat Qd3u.
Import lemmas.
Import Qd3v QN Qbm Qjq QQ QbF QbZ QnO QkF Qd3 Qb4 QaX QaJ Qac Qd3l QaE Qat QaU Qd3k Qd3j Qag QbI QeZ Qh7 QZ Qa6 QJ QG QaL QbB Qdg Qd3n Qaj Qaa QcO Qab Qbe QbP Qbn Qd3w Qj8 Qbb2 QyY Qcz Qap Qav Qae Qfb Qb3 Qau QaO QwY Qd3x Qbb4 Qbb9 Qbg6 Qbg8 Qbcw Qbcv QiF QbaE QKI QSk QSN QtZ QwH QY QbY QgA Qi8 Qd3u Qc4 QnH Qd4E.
Open Scope N_scope.
Theorem undo_driver_from_publications input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start(cut+1) ->Yqy start(cut+1) ->Yp0 start(cut+1) ->
Ygi start cut ->Ygi start(cut+1) ->
dispatch_ready 85(YwT cut)start cut ->dispatch_ready 255 Yvt start cut ->YZk start cut ->YjTy start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(undo_driver_from_launches input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&_).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first
(fun z=>exists owns,Y7 z bs tx msg fence first owns/\Yi4 head msg owns)
H(fun _ A=>A))as(_&_&_&Route&_).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(YjTx start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result
(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdVT.

Module QdVU.
Import QT QJ QWu QdVR.

Import Qd4k QTD QoI QUY Qd4l Qm8 Qd4q Qd4G QcUk Qd4F QcU9 Qd4j QUH Qd4u Qln Qd4r Qd4p Q2D.

Import Qd52 Qd53 Qd54 Qd5m Q2L QWh QTa QxV QVh Qsv Qe4 QrQ QPH QPW QBK Qd5n Qjj Qd5s Qd3p Qzp QcP5 QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qe7 Qk0 QeC QfA QkN Qb5 QuT QvQ QjC QM0 Qt4 Qvr QhA QaM QcO QAi Q0n QeA QjT Qcn QLW Q6R Q4O Qd4x Qd4w QkR QWh Q53 QcoI Qm8 Qkx Qczd Qcnw QJt Qd4v QH0 QYW QcoJ Qd4y QMk QcuC QjS Qai QjJ Qer Qew QdK Qik QJ QdD QwL Qis Qcf Qcy Qaa QN QZr QwO Q1r QBQ QjM Qxl QG QkG Qru Qwo QTl Qnh QuP Qil Qjk Q7j Qd5s QlU QCV Qlr QoF QnX Qff Qju QmU Qt5 Qga Qcm QUN Qny QJl Qd5t Qd5u Qd5v Qd5w Qd5x Qd6e Qd6g Qd6h Qd6i Qd6f Qd6j Qd6k QtJ QrQ Qd4E QvD QdVS QdVT.
Open Scope N_scope.
Lemma undo_driver_at_later_cut input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
YmW start(lower+1) ->YVa start lower ->
YqB start(lower+1) ->YBk start(lower+1) ->
YAv start(lower+1) ->YiBb start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start U P Hist(Warm&Roll&_)Light Paid Cr Memory.
intro In.
destruct(Ycu _ _ _ U P)as(Up&Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_&_&Meter) &Sites) &_&NextRoll&_).
destruct(Sites In)as((Seeds&_) &_&_&Heads&_).
pose proof Light as(_&_&Destroy&_&_&Writes&Core).
pose proof(YiGQ input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(YiRs input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(undo_driver_from_publications input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy
(YiYj input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch)
(YjZB input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.

Lemma meter_history_undo_driver input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
meter_steps start ->Yo8 start ->
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start Steps(T&Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core&Se&_) &Sender&Create&Self&Transient&Storage&_&Logs&Destruct&Writes).
pose proof(YjZd start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(Ycu _ _ _ U P)as(Up&Pp).
assert(Paid:YBk start(lower+1)).
{ exact(YjZD input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(undo_driver_at_later_cut input ctxt s0 k lower D U P HistL(proj2(Full lower U P))
(conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.



Import QTD QUY QUH.

Import Qm8 Qjj QlU QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QJ QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QvD QIc QlU Qaa QN QWB QWL QWV QWU QdDx QdE3 QdE4 QdCO QdE6 QdCb QwU Qln QdE0 QdCf QdCg QdDz Qd3l Qd3R QdBu Qd6t Qd3S QdCQ QH0 QdAP Qa4 QaX Qbe QaL QbB QdE8 QdEL Qd6f Qe4 QjM QAk QdIv QdL5 QeM QeO QiJ Qfm QCP Qau Qcf Qde Qcn.
Theorem covered_undo_driver_heads:covered_starts(fun _ _ s0 k=>1<=k ->undo_driver_heads(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YkOD input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)
as(Sites&Steps&Later&Arrays&Merge).
assert(Metered:QvD.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core&Sender&Create&Self&Transient&Storage&Paid&Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(Ycu _ _ _ U P)as(U1&P1).
apply(YjHe input ctxt s0 k(lower+1+1)D U1 P1).
refine(YjtB input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_&_&_&_&_&_&Pay&_).
exact Pay.
}
pose proof(YjZg input ctxt s0 k D Metered)as History.

destruct(Yc3 input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Sites0&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock k s0)M Bs(YgY _(proj1 M)Sites0))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
exact(meter_history_undo_driver input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QdVU.

Module QdVV.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qd3b Qd3f Qb9x Q9f Qll Qck Qax Qci QaT QjD QaP QaK Q9K Qab QaG Qag QaO Qaq Qaf Qap QQ QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel Qa2 QDz QdZ Qpt QY Qao QT QU QbQy QAA QaF Qac QJ Qb6 QmE QMf.

Import QOe QjB Qm0 Qpe QpO Qak QN Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qxc Qpj QlB Qix QdND QdNE Q21 Qf0 Qcy QbP QkG QfN Qzg Qdg Qet QcO Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB Qai QbC QaX QbY Qcm.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 

Import QdNH QdV0 QdUx Qd3t QfN Qd3Z QbT QAw.

Import QdV1 QdVS QWu.
Theorem finish_undo input ctxt s0 k(fin:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start 1 ->undo_driver_heads start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->
YD QG.entry_call start(0+1) ->YC QG.entry_call start(0+1) ->
Yklm start ->Ykln start ->
reached QG.entry_call start Qcx.finish_body fin ->2<=clock fin ->Yb2 Qcx.finish_body fin(Yh guestFn_state_restore)YLU.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdEQ start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(Yn _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(YeQ pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YV(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(YaE _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yz<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(YiEZ input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ye0J _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ye04 _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YnR head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj1L input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YXZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yz)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcD _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YXZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yz)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg8u pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaK pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcx.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya6 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact Ready.
Qed.
End QdVV.

Module QdVW.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm QCP QdST QdUz QdV1 Q1U QbT QdVU QWu QdVV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_finish:Yw3 Qcx.finish_body(Yh guestFn_state_restore)YLU.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(YbZ _ _ _(YaA _ _ covered_undo_driver_heads(YaA _ _ Yhr(YaA _ _ YklV(YaA _ _ Yc3 YfK))))).
intros input ctxt s0 k(Price&D&Open&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock k s0)M Bs(YgY _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YUx start(0+1))
by(intros q Late R;exact(YIB input ctxt s0 k(0+1)D(YiT _ _ Setters)
(proj1(Yn1 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YUx start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(YjRh input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(YjRY input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Yklm start).
{ intros head pre Hd Px On Late Op.
pose proof(YaE _ _ _ _(QcO.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykln start).
{ intros head pre Hd Px On Late Dn;exact(YjRf input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(evaluate(Qcx.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(YaE _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).

exact(finish_undo input ctxt s0 k fin D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late).
Qed.
End QdVW.

Module QdVX.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm QCP QdST QdUz QdV1 Q1U QbT QdVU QWu QdVV Qd3e QdE4 QlQ QkG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YlBm(start:state 64 HostMemory.HostMemory):=forall head pre child,
reached QG.entry_call start driver head ->QbB.driver_prefix head pre ->Yao Yar pre=true ->
2<=clock pre ->YF(dec_clock pre)child ->~YYu(dec_clock pre) ->
Y3b(dec_clock pre)child.
Theorem YlBn:covered_starts(fun _ _ s0 k=>YlBm(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ YklV(YaA _ _ Yc3 YfK)))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)head pre child At Pre On Time Ev Need.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock k s0)M Bs(YgY _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YUx start(0+1))
by(intros q Late R;exact(YIB input ctxt s0 k(0+1)D(YiT _ _ Setters)
(proj1(Yn1 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).

pose proof(YaE _ _ _ _(QcO.Yck head pre Pre))as Bd.
change(clock pre<=clock head)in Bd.
destruct(classic(YnR head))as[Done|Live].
- destruct(YjRf input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 At Done Pre On ltac:(lia))as(Root& ->).
change(2<=clock head)in Time.
set(cut:=clock head-2).
assert(Bound:cut<=clock start)by(unfold cut;pose proof(YaE _ _ _ _ At);lia).
assert(Higher:YD QG.entry_call start(cut+1) /\YC QG.entry_call start(cut+1)).
{ split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y). }
exact(proj2(Yjwo input ctxt s0 k cut D Meter Bound(proj1 Higher)(proj2 Higher))head child At ltac:(unfold cut;lia)Done Root Ev Need).
- destruct(YjRe start head pre 2(Open head At ltac:(lia)Live)Pre On Time)
as(_&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&frames&floor&J&Bounds&St&_).
exact(YjRL _ bs pl rows n bo arr tx log buf msg fence first frames floor child J Bounds St Ev).
Qed.
End QdVX.

Module QdVY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7.

Import Qix QQI QhE QAR Qd1 Qdh Qb4.

Import Qao Qax QaY Qdn QQe Qcx QdO QpG QbC.
Definition YlBo:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_first].
Example epi_route:unique_route YlBo(invokes_name(strlit "frame_epilogue"))YV Qd1.epilogue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlBp {F}(iter site:state 64 F):
code iter=Yi ->follows_route YlBo YV iter Qd1.epilogue_call site ->
Yl site=Yl iter.
Proof.

intros Code(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&_& ->).
assert(S1:s1=Ya5 iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Eq:site=mid)by(inversion E5;reflexivity).
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_|- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as<-;discriminate Eq end. }
destruct(YaN YI YfU(Ya5 iter))as(j&W).
destruct(YahL _ _ j Step W)as[(_&Same&_)|(pc&u&n&_&Call&N&Last&_)].
- rewrite Eq;exact Same.
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 iter)pc)u n Code Call N);unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcQ,Ya;cbn[set_var set_locals locals res_var];repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QdVY.

Module QdVZ.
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
Import SourceSemantics Parameters.
Import asm.
Import QaA Qgd Qbfv QbWX Qbfw Qbfx Q3a Qbrf Qbrg Q5J Q7a Qb6 Qqp Qar QY QT QU QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QkU QQ Qbn QJ Qac Qag QcZg Q7b QcZL QcZd Qb8g Q5n QcQk QcQo QeN Qjh QN Qba Qgn Qct.
Import Parameters.
Import SourceSemantics.
Import QdVN QWu QdCe Qc9.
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
Import QIF QbWW Qbfu QA9 Q3a QpV QvS Qb6 Qqp Qar QY QT QU QN5 Q7V QBF QUw QSD Qb4D QZ Qap QaF Qpe QaC QkU QQ Qac Qjh QN Qad Qam Qay Qao QdVO QdVP Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkh Qcw QT Qda Qcv Qax Qiq QbN QiY Qbl QkS QcT QQ Qdv Qaw QfM QdG Qaf QJ QN Qmr QNf QG QjX Qae.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Import SourceSemantics Parameters.
Import panProps.
Import Qcc6 Qcc5 QcZS.
Import HostMemory.
Import QadN.
Import Lia.
Import QdBt Qcc7 Qb8g Qxw QcI QdBu Qaa QdCe Qckr Qcku Qcks Qck Qax QrP QhH Qap QdC Qao QJ Qac QQ QbU QQO QJR Qckt QaF Qak Qayc QdVX QdVY QlB QbB Qbe QdMb QdVH QkU QlQ QaL Qa4 QWu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma unmodified_credit(s:T)w:mapped s ->Ya s(strlit "snap")w ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
YbL s(Yh guestFn_state_restore)YLU.
Proof.
intros M Snap J r t k E N W.
pose proof(restore_work s t r k M E N W)as L.
assert(Zero:YDI s=0).
{ unfold YDI,Ya in*;rewrite J,Snap;cbn[ValWord];lia. }
rewrite Zero,N.mul_0_r in L;eapply N.le_trans;[exact L|unfold YLU,YlBZ;lia].
Qed.
Lemma choose_epilogue(start head pre en y:T)flag w:
YlBm start ->reached QG.entry_call start driver head ->
QbB.driver_prefix head pre ->Yao Yar pre=true ->2<=clock pre ->
mapped en ->Yl en=Yl(dec_clock pre) ->Yl y=Yl en ->
eval en(Yba(strlit "ev")160)=Some(ValWord flag) ->flag<>n2w 0 ->
eval en Yea5=Some(ValWord w) ->Ya y(strlit "snap")w ->
YbL y(Yh guestFn_state_restore)YLU.
Proof.
intros Dirty At Prefix On Late M Eq Entry Flag NZ Snap Hw.
assert(My:mapped y)by(change(mapped(Yl y));rewrite Entry;exact M).
destruct(classic(FLOOKUP(globals y)journal_key=Some(ValWord w)))as[Same|Diff].
{ exact(unmodified_credit y w My Hw Same). }
change(eval(Yl en)(Yba(strlit "ev")160)=Some(ValWord flag))in Flag.
change(eval(Yl en)Yea5=Some(ValWord w))in Snap.
rewrite Eq in Flag,Snap.
assert(Child:exists child,YF(dec_clock pre)child).
{ unfold YF. change(eval pre(Yba(strlit "ev")160)=Some(ValWord flag))in Flag.
unfold Yba,Yfn in Flag;cbn[eval extra.OPT_MMAP]in Flag.
change(globals(dec_clock pre))with(globals pre).
destruct(FLOOKUP(globals pre)(strlit "ev"))as[[[child]| |]|];try(exists child;reflexivity);try discriminate Flag.
}
destruct Child as(child&Ev).
assert(Need:~YYu(dec_clock pre)).
{ intros[No|(v&SnapshotRead&J)].
- change(eval(Yl(dec_clock pre))(Yba(strlit "ev")160)=Some(ValWord(n2w 0)))in No;rewrite Flag in No;injection No as H;exact(NZ H).
- change(eval(Yl(dec_clock pre))Yea5=Some(ValWord v))in SnapshotRead.
rewrite Snap in SnapshotRead;injection SnapshotRead as<-;apply Diff;rewrite(f_equal(@globals _ _)(eq_trans Entry Eq):globals y=globals(dec_clock pre));exact J. }
destruct(Dirty head pre child At Prefix On Late Ev Need)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live&_).
refine(live_entry_credit(dec_clock pre)y _ _(eq_trans Entry Eq)).
- change(mapped(Yl(dec_clock pre)));rewrite<-Eq;exact M.
- exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QdVZ.

Module QdVa.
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
Import SourceSemantics Parameters.
Import asm.
Import QaA Qgd Qbfv QbWX Qbfw Qbfx Q3a Qbrf Qbrg Q5J Q7a Qb6 Qqp Qar QY QT QU QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QkU QQ Qbn QJ Qac Qag QcZg Q7b QcZL QcZd Qb8g Q5n QcQk QcQo QeN Qjh QN Qba Qgn Qct.
Import Parameters.
Import SourceSemantics.
Import QdVN QWu QdCe Qc9.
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
Import QIF QbWW Qbfu QA9 Q3a QpV QvS Qb6 Qqp Qar QY QT QU QN5 Q7V QBF QUw QSD Qb4D QZ Qap QaF Qpe QaC QkU QQ Qac Qjh QN Qad Qam Qay Qao QdVO QdVP Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkh Qcw QT Qda Qcv Qax Qiq QbN QiY Qbl QkS QcT QQ Qdv Qaw QfM QdG Qaf QJ QN Qmr QNf QG QjX Qae.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Import SourceSemantics Parameters.
Import panProps.
Import Qcc6 Qcc5 QcZS.
Import HostMemory.
Import QadN.
Import Lia.
Import QdBt Qcc7 Qb8g Qxw QcI QdBu Qaa QdCe Qckr Qcku Qcks Qck Qax QrP QhH Qap QdC Qao QJ Qac QQ QbU QQO QJR Qckt QaF Qak Qayc QdVX QdVY QlB QbB Qbe QdMb QdVH QkU QlQ QaL Qa4 QWu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QjD QdVZ.
Local Definition restore_body_mark(p:prog 64):=match p with
|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(YqF restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaG(YhU restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Import QbU QQO QJR Qckt.
Local Definition epi_members:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_frame_epilogue)).
Local Example epi_scope:
List.forallb(YaG Yitu(Ydr epi_members))(functions guestAst)=true/\
List.forallb(YaG(fun _=>false)(Ydr epi_members))(functions guestAst)=true/\
excludes_site(fun _=>false)(Ydr epi_members)(Yh guestFn_frame_epilogue)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem epilogue_restores(start head pre en:T):
YlBm start ->reached QG.entry_call start driver head ->
QbB.driver_prefix head pre ->Yao Yar pre=true ->2<=clock pre ->
mapped en ->Yl en=Yl(dec_clock pre) ->
Yb2(Yh guestFn_frame_epilogue)en(Yh guestFn_state_restore)YLU.
Proof.
intros Dirty Begin Prefix On Late M Eq x r t k Path Mx.
destruct(Yf8 _ _ _ unique_restore_decl restore_parents(Yh guestFn_frame_epilogue)en x _(proj1 M)
ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)
as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yitu p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct epi_scope as(A&C&B).
pose proof(YMG _ _ _ _ _ _ A C B(proj1 M)At Mark)as Lex.
destruct(Yea8 en u p _ args Lex Here)as(-> &_& -> &flag&Ev&Nz).
destruct(Yea9 en _ ls rt(proj1 M)Call)as(w&Snap&_&Hw&Entry).
exact(choose_epilogue start head pre en _ flag w Dirty Begin Prefix On Late M Eq Entry Ev Nz Snap Hw r t k).
Qed.
End QdVa.

Module QdVb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qd1 QdVY.
Definition YlBq(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual _ _) (Call _ f _)_)_=>bool_decide(f=strlit "state_restore")|_=>false end.
Example concrete_epi_calls:YBf YlBq Ymj(YbRl(strlit "frame_epilogue")) /\
excludes_site(YhU YlBq Ymj)(fun _=>true)QG.entry_call=true/\YTH(strlit "frame_epilogue")=[Qd1.epilogue_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YlBr {F}(start fin:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn_frame_epilogue)fin ->
exists head pre site,reached QG.entry_call start driver head/\driver_prefix head pre/\Yao Yar pre=true/\
follows_route YlBo YV(dec_clock pre)Qd1.epilogue_call site/\child_run Qd1.epilogue_call site(Yh guestFn_frame_epilogue)fin/\Yl fin=Yl site.
Proof.
intros C At;destruct concrete_epi_calls as((D&P) &Initial&Only).
destruct(Yf8 _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p&site&Visit&Edge& [Bad|(fn&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRl in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "frame_epilogue")p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc5(invokes_name(strlit "frame_epilogue"))QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(YTH(strlit "frame_epilogue")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(YeF _ _ _ _ start site epi_route C Visit)as(iter&Hit&Follow).
destruct(YAQ start iter C Hit)as(head&pre&Begin&Prefix&On& ->).
exists head,pre,site;auto 9.
Qed.
End QdVb.

Module Q3D.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaM QdVI QdVW QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Import Qd3b Qb9x Qll Qci QaP QaK Q9K QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm QCP QdST QdUz QdV1 Q1U QbT QdVU QWu QdVV Qd3e QdE4 QlQ QkG QdVZ QdVa QdVX QdVb QdVY QbC Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_epi:Yw3(Yh guestFn_frame_epilogue) (Yh guestFn_state_restore)YLU.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(YbZ _ _ _(YaA _ _ YlBn Yc3)).
intros input ctxt s0 k(Dirty&Facts) (result&last&Top&_&Ztime)en Here.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
set(start:=set_clock k s0)in*.
pose proof(proj1 M:code start=Yi)as C.
destruct(YlBr start en C Here)as(head&pre&site&Begin&Prefix&On&Follow&Edge&Eq).
pose proof(YdO _ _ _ _ _ Follow)as V.
assert(Ci:code(dec_clock pre)=Yi).
{ pose proof(YP _ _ C _ _ Begin)as Ch.
exact(YP _ _ Ch _ _(QcO.Yck head pre Prefix)). }
pose proof(YlBp _ _ Ci Follow)as Frame.
destruct(evaluate(Yh guestFn_frame_epilogue,en))as[rr zz]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ Here Top E)as End.
pose proof(YaE _ _ _ _ V)as Hi.
pose proof(YAD _ _ _ _ Edge)as Hi2.
assert(Late:2<=clock pre)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in Hi;lia).
exact(epilogue_restores start head pre en Dirty Begin Prefix On Late(path_mapped _ _ _ _ M Here) (eq_trans Eq Frame)).
Qed.
Theorem undo_inside_rounds:Yw3 YV(Yh guestFn_state_restore)YLU.
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _ undo_inside_finish undo_inside_epi))).
intros input ctxt s0 k(Facts&F&E)s At en r t j Inside.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YlBb s en(YP _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(b&u& [-> | -> ] &Hit&Call).
- exact(F u(Yn _ _ _ _ _ _ At Hit)en r t j Call).
- exact(E u(Yn _ _ _ _ _ _ At Hit)en r t j Call).
Qed.
End Q3D.

Module Q3E.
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

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp Qvx Qll QdUV QD1 Q2l Q1U.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH Q3v QWu.
Open Scope N_scope.
Definition restore_given:=List.app new_given[(strlit "state_restore",YLU)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Ydo restore_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfN(exit_cost(Ydo restore_given))revert_exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)restore_given ->
Yb7 round_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok round_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.
End Q3E.

Module QdVc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.
Import Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qa6h Qa6q Qa6r QU QXu QhI QkL QNi QdMD.
Local Opaque evaluate Yi source_work.
 
Definition few_pairs:renv:=[(strlit "n_pairs",(0,Yb3v))].
Definition few_check_price:N:=705731245180577.
Lemma few_computed:match body_price fast_table YkcP 6000 Yb41 few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Yds F(YaX m) ->List.Forall(row_fine F)T ->
match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->YbL s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque fast_table YkcP body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=Yb3v ->YbL s Yb41 few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(YeO x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known fast_table YkcP 6000 Yb41 few_pairs few_check_price s YkcO YkcR few_computed M K).
Qed.
Definition few_wrapper_price:N:=YXR+YI YAy+few_check_price+Yb5B.
Theorem few_wrapper_work {F} root(start s:state 64 F):
reached root start YnT s ->mapped s ->
Yb5C s ->
YbL s YnT few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YI YAy+(few_check_price+Yb5B)).
assert(Suffix:forall u,caller_path Yb4F YAy u YnT s ->mapped u ->YbL u YAy suffix).
{ intros u Path Mu.
pose proof(YR6 _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(YbL u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3y YR9)
(YI YAy+(few_check_price+Yb5B))).
apply(Yb59 _ _ _ _ _ few_check_price Yb5B _ Mu).
- intros body ls rt Entry.
destruct(Yb40 _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@Ye6 F _ YaX6 _ _ post_price). }
pose proof(Yb3d _ _ _ _ YXR suffix s r t k checker_cut
(@Ye6 F _ YaX6 _ _ prefix_price)
ltac:(unfold suffix,Yb5B;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start YnT s ->mapped s ->frame_values s ->YbL s YnT few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(Yb5H s M V)). Qed.
End QdVc.

Module QdVd.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Local Transparent Yi guestAst.
Lemma shift_decl:YlI(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One.
Proof. look_up. Qed.
Lemma big_decl:YlI(strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_divmnu)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition down_state(E:env)x c top(l:env) (_:world) (a:N):Prop:=exists i,i<=512/\l=upd x(ValWord(n2w i))E/\a+c*i<=top.
Definition down_with(E:env)x y c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=513/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*i<=top.
Definition up_state(E:env)x m c top(l:env) (_:world) (a:N):Prop:=exists i,i<=m/\l=upd x(ValWord(n2w i))E/\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower(n2w 0) (n2w i:word 64)then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower(n2w i:word 64) (n2w m)then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply Yvp in G;cbn[word_cmp]in G;rewrite YqR,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with(E:env)x y m c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=m/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*(m-i)<=top.
Definition trial_state(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32/\l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down(q x y:word 64):(if word_cmp Lower x(q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply Yvp in G;destruct(N.eq_dec(w2n q)0)as[Z|];[|lia].
assert(q=n2w 0)as ->by(apply word_eq_w2n;exact Z);cbn[word_cmp]in G.
replace(n2w 0*y)%w with(n2w 0:word 64)in G by(rewrite<-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite YqR in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;lia.
Qed.
Lemma one_less(q:word 64):0<w2n q ->w2n(q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac parts:=match goal with H:YkQD ?v|- _=>destruct H as(? & ? & -> & ?)end.
Ltac open_tracked:=match goal with|- tracked _ _ _ _ _ _ _=>refine(conj _(conj _ _));cbv beta;[try exact I| |]end.
Definition big_round:N:=257698200000.  
Section Size.
Variable width:N.
Hypothesis bound_width:width<=512.
Definition big_price:N:=(width+1)*big_round+250000.
Ltac fin Hx:=try(apply Hx;unfold after,big_price,big_round in*;lia).
Ltac fields:=progress(repeat match goal with|-context[EL ?i(?x::?l)]=>let v:=eval lazy in(EL i(x::l))in change(EL i(x::l))with v end);cbv iota beta.
Section Steps.
Variables(T:specs) (d:nat).
Definition kept p e w a kx kb kn kr:Prop:=vc T(goes T d)p e w a kx kb kn kr.
Lemma kept_goes p e w a kx kb kn kr:match p with While _ _=>False|_=>True end ->kept p e w a kx kb kn kr ->goes T(Datatypes.S d)p e w a kx kb kn kr.
Proof. intros N0 H;destruct p;try contradiction N0;exact H. Qed.
Lemma kept_seq p q e w a kx kb kn kr:kept p e w(after a(pcost(Seq p q)))kx kb(fun l w a=>kept q l w a kx kb kn kr)kr ->kept(Seq p q)e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_dec x sh t q e w a kx kb kn kr:kx(after a(pcost(Dec x sh t q))) ->
ev e w t(fun v=>kept q((x,v)::e)w(after a(pcost(Dec x sh t q)))kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) ->kept(Dec x sh t q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_if t p q e w a kx kb kn kr:kx(after a(pcost(If t p q))) ->
ev e w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept p e w(after a(pcost(If t p q)))kx kb kn kr) /\(c=n2w 0 ->kept q e w(after a(pcost(If t p q)))kx kb kn kr))) ->kept(If t p q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_open p e w a kx kb kn kr:vc T(goes T d)p e w a kx kb kn kr ->kept p e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_turn t q I l w a(kx:N ->Prop) (kn:env ->world ->N ->Prop)kr:kx(after a(pcost(While t q))) ->
ev l w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept q l w(after a(pcost(While t q)))kx kn I kr) /\(c=n2w 0 ->kn l w(after a(pcost(While t q)))))) ->turn T(goes T d)t q I l w a kx kn kr.
Proof. exact(fun A B=>conj A B). Qed.
End Steps.
Global Opaque kept.
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,big_round in*;lia|reduce;split;intro G].
Ltac one_step:=lazymatch goal with
| |- goes _ _(While _ _)_ _ _ _ _ _ _=>fail
| |- goes _ _ _ _ _ _ _ _ _ _=>apply kept_goes;[exact I|]
| |- kept _ _(While _ _)_ _ _ _ _ _ _=>apply kept_open;cbn[vc]
| |- kept _ _ ?p _ _ _ _ _ _ _=>first[apply kept_seq|apply kept_dec|apply kept_if|apply kept_open];reduce end.
Ltac downs:=match goal with|-context[(n2w ?i-n2w 1)%w]=>rewrite(YkQG i)by(unfold wrap;lia)end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with|- _/\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w(m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Definition big_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _)]=>0<w2n n/\w2n n<=w2n m/\w2n m<=width|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked three_words 4000(fun _ _ v _=>YkQD v));(strlit "nlz32",Ygo 200)].
Lemma fixed_low F f n m ps body sh:YlI f ps body sh ->YamQ f=Some m ->m<=n ->@spec_ok F f(Ygo n).
Proof.
intros D P Le;refine(Yy1 F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@YamR F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply YkQI|apply specs_cons;[|apply specs_nil]]. apply(fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
Lemma plus_one i:(n2w i+n2w 1:word 64)%w=n2w(i+1).
Proof. apply word_add_n2w. Qed.
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]end.
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Theorem big_spec F:@spec_ok F(strlit "bn_divmnu") (tracked big_args big_price(fun _ _ _ _=>True)).
Proof.
apply(body_ok F big_table 40 _ _ _ _ _(big_table_ok F)big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(q&v1& -> &S1);destruct(next_word _ _ S1)as(r&v2& -> &S2);destruct(next_word _ _ S2)as(u&v3& -> &S3);
destruct(next_word _ _ S3)as(m&v4& -> &S4);destruct(next_word _ _ S4)as(v&v5& -> &S5);destruct(next_word _ _ S5)as(n&v6& -> &S6);
destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as(N1&NM&Mx).
assert(Hr':forall v w' k,k<=big_price ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,big_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
- lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_state l(strlit "i")100 60000))end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u1 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_state l(strlit "i")100 120000))end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear i Le a Pay;intros l u2 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_with l(strlit "j") (strlit "i")big_round((width+1)*big_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=(width+1)*big_round+130000)by(unfold big_round in*;lia).
assert(Hx':forall k,k<=a+big_round ->kx k)by(intros;apply Hx;unfold big_price,big_round in*;lia).
lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(trial_state l(a+257698043000)))end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;
first[change(w2n(n2w 4294967295:word 64))with 4294967295;lia|match goal with H:w2n ?x<2^32|-context[w2n ?x]=>change(2^32)with 4294967296 in H;lia end].
all:intros l u4 b(qh&rh&g&Small& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try match goal with
|L:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L)as Q1;
do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change(2^32)with 4294967296 in*;cbv iota in*;lia
| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in*;lia]end.
 
all:assert(Cost':b<=a+257698043000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "i") (strlit "k")n 100(a+257698100000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+257698100000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "i") (strlit "k")n 100(a+257698160000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(up_state l(strlit "j")513 60((width+1)*big_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(up_state l(strlit "i")n 100((width+1)*big_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
Qed.

End Size.
End QdVd.

Module QdVe.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QbS QcV Qa5U QkL QdM5 Qpw QdMF QdMG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKN YaX length_state.

Import QdVd.
Section Narrow.
Variable width:N.
Hypothesis small_width:width<=512.
Definition YlBs:state2:=take trial_text(YKN,[]) (Row 600 "digits_len" [top;(0,width)]).
Definition YlBt:=22*width+7.
Hypothesis table_len:snd YlBs=[(strlit "digits_len",([top;(0,width)],(YlBt,(0,width))))].
Lemma YlBu F:good F YlBs.
Proof. unfold YlBs;apply take_good;[apply trial_text_ok|apply Ykcj]. Qed.
Definition mod_table:specs:=[(strlit "digits_len",row_spec[top;(0,width)]YlBt(0,width));(strlit "memcpy",Ygo copy_price);(strlit "memzero",Ygo clear_price);
(strlit "bn_divmnu",tracked(big_args width) (big_price width) (fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec;exact small_width|apply specs_nil]]]].
- pose proof(proj2(YlBu F))as R;rewrite table_len in R;exact(Ykch F _ _ _ _(List.Forall_inv R)).
- refine(Yy1 F _ _ _ _ _ copy_decl _);exact(@YarT F _ _ _ _ _ copy_decl(f_equal fst leaves_checked)).
- refine(Yy1 F _ _ _ _ _ Ykcn _);exact(@YarT F _ _ _ _ _ Ykcn(f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=(big_price width)+copy_price+clear_price+YlBt+1000.
Definition mod_args:list rng:=[top;(0,width);top;(1,512);top;top;top;top].
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x(r:list(panSem.v 64)):List.Forall2 ranged(a::A) (panSem.Val(Word x)::r) ->inside a(w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as[|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F(strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _(mod_table_ok F)Ykcm eq_refl).
intros vs w kx kr Sh(A&Hx&Hr);unfold mod_args in A.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(u&v1& -> &S1);destruct(next_word _ _ S1)as(m&v2& -> &S2);destruct(next_word _ _ S2)as(v&v3& -> &S3);
destruct(next_word _ _ S3)as(n&v4& -> &S4);destruct(next_word _ _ S4)as(r&v5& -> &S5);destruct(next_word _ _ S5)as(q&v6& -> &S6);
destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A)as[_ A1];destruct(next_range _ _ _ _ A1)as[M1 A2];destruct(next_range _ _ _ _ A2)as[_ A3];destruct(next_range _ _ _ _ A3)as[N1 _];clear A A1 A2 A3).
(apply Ykco in M1;[|lia];apply Ykco in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k)by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn[Yh body].
Ltac guards:=match goal with|- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn[fst snd];lia|constructor]]end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in*;lia|apply Hr;unfold after,mod_price in*;lia].
Ltac value:=match goal with|- shape_of ?v=One ->_=>destruct v as[[?]|?|? ?];intro;[|discriminate|discriminate]
|H:ranged(0,width) (panSem.Val(Word _)) |- _=>apply Ykco in H;[|lia]end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
 
match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0|- big_args _ _ _=>apply YAu in L;cbn[word_cmp]in L;rewrite YqR in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(Ykci F _ _ _ _(bn_mod_spec F)). Qed.

End Narrow.
Print mod_row_fine.
Eval vm_compute in snd(YlBs 16).
End QdVe.

Module QdVf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QbS QcV Qa5U QkL QdM5 Qpw QdMF QdMG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKN YaX length_state.

Import QdMH QdVe.
Definition limits:=[4;8;16;32;64;128;256].
Definition lengths:=List.map(fun d=>snd(YlBs d))limits.
Example length_table:lengths=List.map(fun d=>[(strlit "digits_len",([top;(0,d)],(YlBt d,(0,d))))])limits.
Proof. vm_compute;reflexivity. Qed.
Definition YlBv(d:N):list step:=[
Row 600 "digits_len" [top;(0,d/2)];
Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,d*2);top]].
Definition YlBw:list step:=List.app QdMH.sharp_plan(List.flat_map YlBv(List.rev limits)).
Definition YlBx:=List.app(List.map QdVe.mod_row limits)[QdMH.mod_row].
Definition slim:state2:=List.fold_left(take trial_text)YlBw(YKN,YlBx).

Lemma YlBy F:List.Forall(row_fine F)YlBx.
Proof.
unfold YlBx,limits;cbn[List.map List.app].
constructor;[refine(mod_row_fine 4 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 0%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 8 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 1%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 16 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 2%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 32 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 3%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 64 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 4%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 128 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 5%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 256 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 6%nat xs[])length_table)|].
constructor;[exact(QdMH.mod_row_fine F)|constructor].
Qed.
Lemma YlBz F:good F slim.
Proof.
unfold slim;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5U.YarT F)|apply YlBy].
Qed.
End QdVf.

Module QdVg.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG QQW QuZ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition widths:list rng:=[(0,8);(9,16);(17,32);(33,64);(65,128);(129,256);(257,512);(513,18446744073709551615)].
Lemma YlC0 {F}(en:state 64 F)x l:knows en l ->exists a,List.In a widths/\knows en((x,a)::l).
Proof.
intro K;destruct(Yl7h en x widths eq_refl)as(a&I&R);exists a;split;[exact I|].
intros y b u;cbn[rassoc];destruct(YgZ y x)eqn:E.
- intros B U;apply(R y b u);[cbn[rassoc];rewrite E;exact B|exact U].
- exact(K y b u).
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(YIp T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
 
Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint tier fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
|Dec x _ e q=>plus(Some(YI p)) (tier fuel(setr x(range l e)l)q)
|Seq a b=>plus(Some 1) (plus(flat_at l a) (tier fuel(behind a l)b))
|DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YI p)) (plus(call_part f args l)
(if YgZ x(strlit "mlen")then most_of(fun i=>grow C T X fuel((x,i)::rdrop x l)q)widths else match args with[e]=>if andb(YgZ f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else tier fuel(rdrop x l)q
|_=>tier fuel(rdrop x l)q end))else None
|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YDb root start f args out.
Hypothesis Xs:YJ2 root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(Ykkn p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(Ykko a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(YeO x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem YlC1 fuel:forall p l n(s:state 64 F),tier fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yfx C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yfx C s q m).
{ intros q m Qm Rq;destruct(Y2T T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YIf C s q m Ok M H B). }
destruct p;cbn[tier]in Q;try exact(Fl _ _ Q Re).
- apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YQ _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yfx C s(DecCall y sh f args ?q)_=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qc9.YbL(set_locals ls(dec_clock s))body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;
exact(proj1(Y1H root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];
assert(Pl:tier fuel(rdrop y l)q=Some b ->Yfx C s(DecCall y sh f args q) (YI(DecCall y sh f args q)+(a+b)));
[intro Qp;apply Ykkk;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with(if YgZ ?y _ then _ else _)=_=>destruct(YgZ y(strlit "mlen"))eqn:Sp end.
{ apply Ykkk;[exact M|exact H|exact Cal|exact Fo|].
intros en Step Me He Oth.
match type of Oth with forall z,z<>?y ->_=>destruct(YlC0 en y _(other_locals l y s en K Oth))as(i&I&R)end.
destruct(YNA _ _ _ _ Qb I)as(c&Qc&Le).
intros r t k E Nt W.
destruct(grow_ok C T X root start Ts Xs fuel _ _ _ en Qc(reached_child _ _ _ _ _ _ Re Step)Me He R r t k E Nt W)as[B A].
split;[lia|exact A]. }
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with YgZ ?f _=_=>destruct(YeO f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply(at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less(fst(flat(range l e)))s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(Y2T T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YIf C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QdVg.

Module QdVh.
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

Import QQW QAG QdVc QdM8 Qpw QdM5 Qa6i Qa6r QdVf QdVg.
 
Definition lean_rate:N:=16000000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YDb root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YJ2 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Ydo Yie)sharp_rows.
Definition curves:rows_fun:=known YHA YJc.
Definition digits:rows_fun:=least base_rows(known(fst slim) (snd slim)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YlC1 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n) ->YdY lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdY lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydu:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydu:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfN(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfN(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfN(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YfN(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YfN(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YfN(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YfN(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfN(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490317.


Lemma new_computed:YfN(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylj root start Yie Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YHA YJc YUa YVO)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F slim).
{ exact(YlBz F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(YdY lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygh _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygh _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygh _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Ygh _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Ygh _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Ygh _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Ygh _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygh _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdY lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb7 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start YnT s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb7 lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Ygh _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdVh.

Module QWi.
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
Import Qbc QzH Qaw QZ Qay Qap QaD Qdt Qak QaG QaK QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY QeX QmG Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QnV Qjo Qaa QbL Qbf QAM QnY QaE Qqo Qc7 Qnn Qbm QDS Qiu QnH Qc4 QaJ Qgw Qa4 QfU Qu5 QbW Qat QN QT QU QQ QbS QcV QaX QJ QAQ Qvl QbK QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QJu Qrp Qc2 QB5 QsL QeM QeO Qlh.
Open Scope N_scope.

Import QdMK QNI QyV QdML QdMb Qx4 QD1 QQ Qq1 Qgk Qfp QLC Qpb QmM QkL QaJ Qwj QaX Qc4 Qac.
Open Scope N_scope.
Import QuZ.
Definition YhX n:Ydu:=(strlit "run_precompile",([top],n)).
Definition YlC2 C m R:=YiW C(known m sharp_rows)Yg4 200 Ykkr R.
Definition Yl9 R C P skip rs:option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdp then
let m:=Ydo P in option_map(N.add 139) (YFs C m(YlC2 C m R)rs)else None.
Local Opaque evaluate source_work Yi Yuj sharp_rows Yg4 walk Ydo Ykkp known.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem YlC3 R C P skip rs n:List.Forall(YbV root start)P ->List.Forall(YdY C root start)R ->Yl9 R C P skip rs=Some n ->
forall s t k,reached root start YV s ->mapped s ->has_heap s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->
has_heap t/\room t<=room s/\
(k+C*room t<=n+C*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YEe s t b j/\k<=139+j) \/YbS s t k).
Proof.
intros G Valid Q s t k At M Heap Run W;unfold Yl9 in Q.
destruct(YhK _ s t None Ykkv M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
destruct(List.forallb _ Ykdp)eqn:All;[|discriminate Q];cbv zeta in Q.
destruct(YFs _ _ _ rs)as[m|]eqn:Most;[|discriminate Q];assert(En:n=139+m)by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>0 end)Q));clear Q;subst n.
destruct(classic(YbS s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(YnJ s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybm(Ya5 s)pc)in*;set(entry:=Ya0 at_call(w2w b))in*.
destruct(Yhj at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\resumes r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YQ _ _ _ _ E(M:mapped entry)).
pose proof(YZa YI 3 _ _ YahP(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YhK _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Ykkw Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykdq b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
destruct(YNA _ _ _ a Most Ia)as(x&X&L).
pose proof(YlR root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(YiO root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YeO y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,Ya0 in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Ykdy a _ Ha). }
unfold YTr in X.
destruct(walk_ok C _ Yg4 _ root start(Ylj _ _ P G) (YmB _ _) (Ysb root start C _ _ 200 Ykkr(Ylj _ _ P G) (YmB _ _)R Valid)200%nat dispatcher _ x entry X There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J)as[Paid Hz].
specialize(Low(Hz Rs));unfold owed in Paid;rewrite Rs in Paid;change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ C Low);lia.
Qed.
End Round.
End QWi.

Module QdVi.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Open Scope N_scope.
Import Qpb.

Local Opaque evaluate Yi source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma at_grow s key sh f args q a b:mapped s ->has_heap s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->Qc9.YbL(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+1<=room s) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yfx C en q b) ->
Yfx C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C))).
Proof.
intros M H P Ok Less Q r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YhK _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);clear -X X2 Lt;assert(C*room z+C<=C*room s)by nia;lia|exact Y2].
Qed.
End Rules.
Definition alloc_name:mlstring:=strlit "alloc".
Lemma alloc_decl:FLOOKUP Yi alloc_name=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_less {F} (s:state 64 F)e n body ls rt v z:mapped s ->has_heap s ->eval s e=Some(ValWord n) ->1<=w2n n ->
QJ.entry_call s alloc_name[e]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+1<=room s.
Proof.
intros M H Ev Pos(vs&Args&L&Ck)E;cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine((fun Q=>_)(QdSH.alloc_takes _ z n v(M:mapped(set_locals _(dec_clock s)))H _ E)).
- destruct Q as[Q _];match type of Q with _<=room ?x=>change(room x)with(room s)in Q end;lia.
- unfold Ya;cbn;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(YIp T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
 
Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint grow fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
|Dec x _ e q=>plus(Some(YI p)) (grow fuel(setr x(range l e)l)q)
|Seq a b=>plus(Some 1) (plus(flat_at l a) (grow fuel(behind a l)b))
|DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YI p)) (plus(call_part f args l)
(match args with[e]=>if andb(YgZ f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C) (flat_at(rdrop x l)q)else grow fuel(rdrop x l)q
|_=>grow fuel(rdrop x l)q end))else None
|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YDb root start f args out.
Hypothesis Xs:YJ2 root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(Ykkn p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(Ykko a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(YeO x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem grow_ok fuel:forall p l n(s:state 64 F),grow fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yfx C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yfx C s q m).
{ intros q m Qm Rq;destruct(Y2T T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YIf C s q m Ok M H B). }
destruct p;cbn[grow]in Q;try exact(Fl _ _ Q Re).
- apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YQ _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YiR in Q as(x0&y0& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yfx C s(DecCall y sh f args ?q)_=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qc9.YbL(set_locals ls(dec_clock s))body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;
exact(proj1(Y1H root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];
assert(Pl:grow fuel(rdrop y l)q=Some b ->Yfx C s(DecCall y sh f args q) (YI(DecCall y sh f args q)+(a+b)));
[intro Qp;apply Ykkk;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with YgZ ?f _=_=>destruct(YeO f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply at_grow;[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(Y2T T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YIf C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QdVi.

Module QY5.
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

Import QQW QdVi QdVc QdM8 Qpw QdM5 Qa6i Qa6r.

 
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YDb root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YJ2 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Ydo Yie)sharp_rows.
Definition curves:rows_fun:=known YHA YJc.
Definition digits:rows_fun:=least base_rows(known(fst QdMH.sharp_state) (snd QdMH.sharp_state)).
Local Abbreviation grown T p:=(grow round_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yfx round_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok round_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yfx round_rate s p n) ->YdY round_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdY round_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydu:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydu:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfN(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_sha:YfN(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_ripemd:YfN(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_p256:YfN(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g1:YfN(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g2:YfN(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_pairs:YfN(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_modexp:YfN(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_cast_no_check(eq_refl true). Qed.
 
Definition pre_new:N:=735866798490318.


Lemma new_computed:YfN(walk round_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_cast_no_check(eq_refl true). Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque grow walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylj root start Yie Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YHA YJc YUa YVO)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F QdMH.sharp_state).
{ unfold QdMH.sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarT F)|constructor;[exact(QdMH.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(YdY round_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygh _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygh _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygh _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Ygh _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Ygh _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Ygh _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Ygh _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygh _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdY round_rate root start)R ->walk round_rate base_rows no_loops R 200[]run_body=Some n ->Yb7 round_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok round_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start YnT s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb7 round_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Ygh _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf round_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QY5.

Module QDj.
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

Import QQW.


Import QWi.
Definition YlC4 n:=Yl9[YhX n]round_rate Yie[84;85;240;245]YNG.

Import QY5 Qyj QeM QeO.
Local Opaque Yi.
Lemma pre_entry {F} root(start:state 64 F)n:
Yb7 round_rate root start run_body n ->
YdY round_rate root start(YhX n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QK9.run_decl)). subst body.
exact(P s R M H).
Qed.


Local Opaque Yl9 Ydo walk.





Definition YlC5:N:=10941966071885925.


Lemma funded_check:YfN(YlC4 pre_new)YlC5=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition all_pairs:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YV s ->
pairs_funded YV s).
End QDj.

Module QdVj.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
 
 
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark YnT=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s YnT e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yop pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yld name,s)=(None,t) ->False.
Proof.
unfold Yld;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yld name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yld name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yld in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YXi _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YgA _ _ _ _ _ _ L Here Free).
- unfold YaVc in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YXi _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YgA _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVd=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match YnT with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached YnT s YnT e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfb _ _ _ _ C Edge)as Cu.
destruct YnT eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNK s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNK s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVd route_free _ _ _ _ L Here)as ->.
assert(b=YnT)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdVj.

Module QdVk.
Import QVt QcXB Qux Qdr QJk.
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
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT QAc Qbw Qao QdQ4 Qzy Qb4 QaX Qdh Qba Qgn QaP Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Import Base Classical.
Import Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx QY QaF QU Qac QdQ4 QdQ5 QaJ Qdh QaX Qb4 QdQP.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
 
Lemma YlC6 {F}(a b:prog 64)(s:state 64 F):fst(evaluate(Seq a b,s))=None ->fst(evaluate(a,s))=None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u];[exact E|reflexivity].
Qed.
Theorem YlC7 {F} f k(h x t:state 64 F)c args b ls rt:evaluate(YV,h)=(None,t) ->round_check f k=true ->code h=Yi ->
reached YV h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
exists pc,let s:=Ybm(Ya5 h)pc in
reached YV h YA s/\fst(evaluate(YA,s))=None/\eval h stop_test=Some(ValWord(n2w 0)) /\
eval s Yaq=Some(ValWord(n2w k)) /\reached YA s b(set_locals ls(dec_clock x)) /\
Yl(set_locals ls(dec_clock x))=Yl s.
Proof.
intros Run Check C R Here En;unfold round_check in Check;apply andb_true_iff in Check as[Check Nd];apply andb_true_iff in Check as[Check Han];apply andb_true_iff in Check as[Check Fin];apply andb_true_iff in Check as[T Gate].
pose proof(call_marked _ _ _ Here)as Q.
assert(Dead:forall p,(match p with panLang.Assign _ _ _=>true|_=>false end)=true ->excludes_site(invokes f)no_dispatch p=true)by(intros[];try discriminate;reflexivity).
destruct(down_dec(invokes f)_ _ _ _ h c x eq_refl Q R)as(v0&V0&R0&F0&P0).
injection V0 as<-.
pose proof(down_left(invokes f)_ T _ _ _ c x R0 C eq_refl Q Fin)as R1.
pose proof(reached_child _ _ _ _ _ _ P0(seq_left_run _ _ _))as P1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q R1)as(w1&G1&I1&F1&P2).
destruct(bool_decide(w1=n2w 0))eqn:Z1;cbn[negb]in I1,F1,P2;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I1);[exact C|reflexivity]].
apply bool_decide_spec in Z1;subst w1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I1)as(w2&_&I2&F2&P3).
destruct(bool_decide(w2=n2w 0))eqn:Z2;cbn[negb]in I2,F2,P3;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I2);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I2)as(pc&Pc&I3&F3&P4).
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I3)as(w3&_&I4&F4&P5).
destruct(bool_decide(w3=n2w 0))eqn:Z3;cbn[negb]in I4,F4,P5;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I4);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I4)as(er&Er&I5&F5&P6).
injection Er as<-.
exists pc;cbv zeta.
change(reached YA(Ybm(Ya5 h)pc)c x)in I5.
set(s:=Ybm(Ya5 h)pc)in*.
assert(Cs:code s=Yi)by exact C.
pose proof(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2(Yn _ _ _ _ _ _ P3(Yn _ _ _ _ _ _ P4(Yn _ _ _ _ _ _ P5 P6)))))as Site.
assert(Whole:fst(evaluate(YA,s))=None).
{ change(fst(evaluate(YA,s)))with(fst(evaluate(YA,Ybm(Ya5 h)pc)));refine(eq_trans(eq_sym F5)_);refine(eq_trans(eq_sym F4)_);refine(eq_trans(eq_sym F3)_);refine(eq_trans(eq_sym F2)_);refine(eq_trans(eq_sym F1)_).
refine(YlC6 _ _ _ _);refine(eq_trans(eq_sym F0)_).
exact(f_equal fst Run). }
split;[exact Site|split;[exact Whole|split;[exact G1|]]].
assert(Nm:invokes f YA=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0&l0&r0&E0&Hit&P7).
pose proof(Qci.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yaq)as[val|]eqn:Fetch;[|discriminate Args];injection Args as<-.
destruct(byte_word _ _ _ Fetch)as(w& ->).
assert(Op:Ya(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk&Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(Yn _ _ _ _ _ _ P7(YbK _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
Lemma YlC8 {F}(s:state 64 F)ev n:YF s ev ->Yft s n ->spendable s ev<n.
Proof.
intros Active(child&rec&chain&E&C&Spill& ->);unfold YF in Active;rewrite Active in E;injection E as<-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail& ->);unfold spendable;change(Ybi s ev 64+Ybi s ev 192<Ybi s ev 64+Ybi s ev 192+1+Yhd s ev rec+Ygz s tail);lia.
Qed.
End QdVk.

Module QdVl.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt QhT Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QCa QJu QB6 QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QCO QUR QXk QZW QSw Qrp Qq1.






Import Qga QeO QiJ QZk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Theorem YlC9:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall head x,reached QG.entry_call start(Yh guestFn_run_frames)head ->QbB.driver_prefix head x ->Yao Yar x=true ->2<=clock x ->YlJ x).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head x Hd Pre On Late.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(_&Checked&_).
pose proof(YkjP input ctxt s0 k D Meter Checked)as Prem.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
exact(proj1(Above head Hd x Pre On ltac:(lia))).
Qed.
End QdVl.

Module QdVm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qbsa Qup QkQ Qqa QY QT Qk4 QO1 QU QZ Q2R Qs3 QMT QaN QcI MessageFields Qaw Qq7 Qbn QoU Qj3 QJ Qac Qa7 QN Qkl Qbi QeJ QnE.
Import QPp Q2q.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

 
Lemma YlCA {F}(s:state 64 F)vs ls rt n:
Ya s(strlit "in_size")n ->
extra.OPT_MMAP(eval s)Yaow=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock s))(strlit "data_n")n.
Proof.
intros Arg Args Look.
cbn[Yaow List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
End QdVm.

Module QdVn.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdVj QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example Yksx:forallb(YaG run_site below)(functions guestAst)=true/\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Yksx as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydk _(@YbQ F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YNK)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YjW entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YjW entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YjW entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdVn.

Module QdVo.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdVj QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
Import QdVn QR1 QbfM QbfN Qvq Q1g QX7 Qef.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YjW entry ->late_run lower YjW entry ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yyq entry child cr msg ->
reached YjW entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YjW,entry)))).
{ destruct(evaluate(YjW,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YZM input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgM en child(cr+n2w 103)%w).
{ apply(Ytv entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->YgM x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Ytv en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YWB input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfTH input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfE z YjW entry/\reached YjW entry prologue p/\Yl p=Yl entry/\
scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yd7(w2n cr)(globals entry) /\YgM entry child(cr+n2w 103)%w/\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfE z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfE z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YjW)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yqb op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YGi op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybp op m 120)Open)as Length.
destruct(Yawj op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybp op m 120)Length(Ybp op m 40)(Ybp op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybp op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Ytv x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YfE z ->late_run lower YfE z ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok YfE z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb6 z p bs tx msg fence first).
{ exact(YeL z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydp cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKo cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yel p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yy _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgK p entry);[intros Ow;apply Yg7;exact(eq_sym Ep)|exact(YgK z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdVo.

Module QdVp.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVm Qbsb Qbsa Qa59 QHM QD7 QdVj QdVn QdVo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qs3.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybn s c x ->YN c(strlit "start_child")a ->
exists v,reached Ybn s message_site v/\lreach message_site v c x/\YAS call_keys s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlP _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YUt(snd YxF))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoz _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxF)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlP _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEG=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybk key YEG Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->
lreach message_site v c x ->YN c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qs3.child_msg_site,Ybn in L;rewrite Yaox in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YP7 en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YhAW v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YlCA v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(YhAV en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaou en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfE(Yju e) ->pairs_ok YfE(Yju e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yw4 _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap2 e K))in Run;injection Run as<-.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybn g YfE z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfE z) ->
pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbK _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yju e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yju e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yju e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YLF;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbI;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF0 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNN;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn g ->late_run lower Ybn g ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ydp cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgK g z _ _ _ _ _ sender Pass Sender)(YgK g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdVp.

Module QdVq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QaeD QaeB Qae9 QbdH.
 
Lemma YlCB cur d fee:
YTj((cur+d)/32)=YTj(cur/32)+fee ->cur mod 32=0 ->d mod 32=0 ->3*d<=32*fee.
Proof.
intros Price A B.
pose proof(N.div_mod cur 32 ltac:(discriminate))as C;rewrite A in C.
pose proof(N.div_mod d 32 ltac:(discriminate))as D;rewrite B in D.
set(w:=cur/32)in*;set(v:=d/32)in*.
replace((cur+d)/32)with(w+v)in Price by(rewrite C,D;replace(32*w+0+(32*v+0))with((w+v)*32)by lia;now rewrite N.div_mul by discriminate).
unfold YTj in Price.
pose proof(N.div_le_mono(w*w)((w+v)*(w+v))512 ltac:(discriminate)ltac:(nia)).
lia.
Qed.
Theorem YlCC {F}(s t:state 64 F)ev cur fee delta gas:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n fee<=gas ->gas<=200000000 ->3*w2n delta<=32*w2n fee.
Proof.
intros M Fr Ev Len Roof Al Run Paid Budget.
assert(Fin:fee<>YjY)by(intro E;subst fee;change(w2n YjY)with 18446744073709551615 in Paid;lia).
destruct(YdJA _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=YjY))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Ygk 32)=Some saved)in Read;rewrite(YeI m ev 32 cur Em(Ycf m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbH entry v _ _ _ _(Ydx entry _ ev 32 Em)W First)))as Cell.
destruct(Ybj _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YdJA _ _ _ _ _ _ _(YQ _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybj _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=YjY))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply YtR in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>YjY)by(intro Eq;assert(T:bool_decide(g=YjY)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>YjY)by(intro Eq;assert(T:bool_decide(f=YjY)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px&Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py&Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
rewrite Add in Py;rewrite Dsum,Fsum.
apply(YlCB(w2n cur)(w2n x+w2n y)(w2n f+w2n g));[rewrite N.add_assoc,Py,Px;lia|exact Al|].
rewrite<-Dsum;exact Axy.
Qed.
End QdVq.

Module QdVr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbdP QnL QY QT Qajb Qabv Qap QaF QhL QbdE QaN QQ QaMh QeY Qaw QbdI Qae9 Qae8 Qadt QJ Qac Qag QoS QN QeJ.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YRE.
Import QoS Qadt QbDn QbdG Qa53 QbdJ QbdX QaP QdVq QaN.
 
Theorem YlCD {F} cc(s t:state 64 F)ev gas cur key tail rv:
mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=30000002 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate((YgfR cc key tail),s)=(Some(panSem.Return rv),t) ->
exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(Yi6 i j k l) /\w2n(Yhy i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YgfR cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yg9);(strlit "n1",Yg9);(strlit "s2",Yg9);(strlit "n2",Yg9)],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(a1&b1&c1&d1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(i1&j1&k1&l1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdHD entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydey entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd8D st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yy u=Yy s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygf2 cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin&Paid).

assert(Afford:w2n f<=30000002)by lia.
pose proof(YlCC entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YfVW entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover&_).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
Theorem YlCE {F} (s t:state 64 F)ev gas cur key tail rv:
mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=30000002 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Ygei key tail,s)=(Some(panSem.Return rv),t) ->
exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(Yi6 i j k l) /\w2n(Yhy i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygei key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yg9);(strlit "n1",Yg9);(strlit "s2",Yg9);(strlit "n2",Yg9)],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(a1&b1&c1&d1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(i1&j1&k1&l1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdHD entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydey entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd8D st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yy u=Yy s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygee u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin&Paid).

assert(Afford:w2n f<=30000002)by lia.
pose proof(YlCC entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YfVW entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover&_).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
 
Fixpoint swap(mark:prog 64->bool)(r p:prog 64):prog 64:=if mark p then r else match p with
|Dec k sh e b=>Dec k sh e(swap mark r b)
|Seq a b=>Seq a(swap mark r b)
|DecCall k sh f a q=>DecCall k sh f a(swap mark r q)
|_=>p end.
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Local Ltac decided:=match goal with|- context[bool_decide ?P]=>let H:=fresh in
assert(H:bool_decide P=true)by(apply bool_decide_spec;first[reflexivity|assumption|congruence]);rewrite H;clear H end.
Lemma YlCF {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
exists z,evaluate(swap mark stop p,s)=(Some(panSem.Return(ValWord(n2w 0))),z).
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _(z&R)|a b s mid E A _(z&R)|k sh f args q s pc ls rt v mid E En Run Sv Sr _(z&R)].
- destruct target;cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;subst sh;decided;change(set_locals(locals s|+ (k,v))s)with(set_var k v s);rewrite R;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact R.
- cbn[swap];rewrite E;destruct En as(vs&Args&Look&Tick);eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,Run;repeat decided;cbn[andb];first[rewrite R;reflexivity|change(set_locals(locals s|+ (k,v))mid)with(set_var k v(set_locals(locals s)mid));rewrite R;reflexivity|match goal with|- ?G=>fail 1 G end].
Qed.
Lemma YlCG {F} mark keys target(u:state 64 F)p s:caller_path mark target u p s ->
forall t,prefix_target mark keys p=Some t ->t=target/\YAS keys s u.
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _ IH|a b s mid E A _ IH|k sh f args q s pc ls rt v mid E En Run Sv Sr _ IH];intros t Q.
- destruct target;cbn[prefix_target]in Q;rewrite E in Q;injection Q as<-;split;try reflexivity;intros key _;reflexivity.
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> &Slots);split;[reflexivity|intros key I;rewrite(Slots key I);exact(unshadowed keys k s s v K key I)].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(_&&_)%bool eqn:C;[|discriminate Q];apply andb_true_iff in C as(_&Fr).
destruct(IH _ Q)as(-> &Slots);split;[reflexivity|intros key I;rewrite(Slots key I)].
apply forallb_forall with(x:=key)in Fr;[exact(Ybk _ _ Fr _ _ _ A Logic.I)|exact I].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> &Slots);split;[reflexivity|intros key I;rewrite(Slots key I);eapply unshadowed;eassumption].
Qed.
End QdVr.

Module QdVs.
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
Import QbsD Qbs9 QbsL Qbr8 QbsN Qbs6 QbsO QY QT QU QgA Qb3 Qff Qap Qf5 Qtb Q9A Qa1 QaN QQ Qbm Qab QbdM QoU QJ Qk5 Qa55 Qaa QN QG Qba Qgn QNd Qkl QRd.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbsP.
 
Theorem YlCH(start a h site:S)op ev rec gas:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->
YH ev ->w2n rec+104<=w2n ev ->
(forall x,caller_path Ytk(request_site(YNQ body))x body h ->
YlT a ev rec x/\spendable x ev+2<=spendable a ev) ->
caller_path Yg6(Y38 body)site body h ->eval site YG9=Some(ValWord gas) ->
spendable site ev+w2n gas+2<=spendable a ev.
Proof.
intros body Kind M At Fr Gap Before Path Field.

assert(Cut:prefix_target(fun p=>Yg6 p||Ytk p) []body=Some(request_site(YNQ body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Visit))as Mx.
destruct(YhA8 _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(Yn _ _ _ _ _ _ Visit Step)as Local.
pose proof(Yn _ _ _ _ _ _ At Local)as All.

pose proof(YHv a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(YhAB u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)
as(rest&More&R&Vr&Debit).
assert(Shape:YL0 body=Seq(discard "extend_memory"[Y1E])(Ygeq op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y0F _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(YhA5 start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(YhA6 op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybi,Yj;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End QdVs.

Module QdVt.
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

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QaD QlW Qsk QzX QjP QkQ Qqa Qkd Qau QCd QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QcOK Q8J QcLQ Qk6 QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QaJ QaX Qb4 QbY Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 Qjh Qel Qwn QyO QEu QU4 QHM QZ Qbz QhY Qkw Qam QhP Qd4 QkT QacM Qbw Qbg Qag QCY Qcg QqH QeF QbsC QyK Qe2 Qbr Qff QcA QeY QnL QoS Qadt QAh QOr Qbs6 QjV Qbs9 Qch QMa Qxf QbsD QbdY QbdX QbdJ Qa53 QaN QbM Qav Qba Qgn Qka QyW QId QdVq QdVr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YlCI {F}(s:state 64 F)args vs p ls rt:
List.nth_error args 9=Some(Var Local(strlit "isz")) ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists size,Ya s(strlit "isz")size/\FLOOKUP ls(strlit "in_size")=Some(ValWord size).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFQ in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v9 as[[size]| |];try discriminate ty9.
destruct(QdZ.mmap_nth _ _ _ _ _ Eval First)as(rv& [= <-] &Arg).
exists size;split;[exact Arg|reflexivity].
Qed.
Local Abbreviation generic_only:=(YnZ[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Lemma YlCJ k sh src b(e:S)q x i j m n:FLOOKUP(locals e)src=Some(Yi6 i j m n) ->code e=Yi ->lreach(DecCall k sh(strlit "sat_word")[Var Local src]b)e q x ->generic_only q=true ->
exists u,lreach b u q x/\FLOOKUP(locals u)k=Some(ValWord(Yhy i j m n)) /\Yy u=Yy e/\code u=Yi/\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Val Ce L Q;destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&_&Next)].
- vm_compute in Q;discriminate Q.
- destruct(YBi _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz&Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
assert(Out:val=ValWord(Yhy i j m n)).
{ pose proof En as(vs&Args&Look&_);rewrite Ce in Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Val in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yg9)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
refine(YdIr _ z i j m n val _ Run);reflexivity. }
eexists;split;[exact Next|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[now rewrite Out|contradiction]|]].
split;[unfold Yy;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Definition call_op op:=op=241 \/op=242 \/op=244 \/op=250.
Definition is_mark(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "is")|_=>false end.
Definition YlCK op:=((op=?241)||(op=?242))%bool.
Definition YlCL op:=if YlCK op then YbX else is_mark.
Definition YlCM op:=if YlCK op then paid_quote op else Ygei(YgJ op)(after_access(Yh(Yaz op))).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Definition size_tail op:=swap(YlCL op)stop(after_access(Yh(Yaz op))).
Definition YlCN f:=arithmetic_reader 5 f||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Definition YlCO:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "op_mcopy";strlit "op_call";strlit "op_callcode";strlit "op_delegatecall";strlit "op_staticcall"].
Definition YlCP f:=negb(in_list YlCO f).
Definition YlCQ op:bool:=
Yj3 Ypt(effect_function Yh9n 5)(before_mark Ygej(Yh(Yaz op)))
&&reached_prefix_check Ygej YlCP(arithmetic_read_only(arithmetic_reader 5))YlCN(Yh(Yaz op)).
Example quote_paths op:call_op op ->let body:=Yh(Yaz op)in
prefix_target(fun p=>YlCL op p||Ygej p)[]body=Some(YlCM op) /\YlCL op(YlCM op)=false/\
(match prefix_target(YlCL op)[strlit "in_size"](YlCM op)with Some _=>true|None=>false end)=true/\YlCQ op=true.
Proof. intros[->|[->|[->| ->]]];vm_compute;repeat split;reflexivity. Qed.

Definition YlCR(p:prog 64):list(exp 64):=match p with panLang.Call _ _ a=>a|DecCall _ _ _ a _=>a|_=>[]end.
Definition YlCS(p:prog 64):Prop:=p=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(YlCR p) \/
(p=DecCall(strlit "started")(dc_sh p)(strlit "generic_call")(YlCR p)(dc_q p) /\hasc(strlit "generic_call")(dc_q p)=false).
Definition YlCT(pay:prog 64):Prop:=
pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\
dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")[Var Local(strlit "in_size")](dc_q(dc_q pay)) /\
dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\
dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\
YlCS(dc_q(dc_q(dc_q(dc_q pay)))) /\
List.nth_error(YlCR(dc_q(dc_q(dc_q(dc_q pay)))))0=Some YG9/\List.nth_error(YlCR(dc_q(dc_q(dc_q(dc_q pay)))))9=Some(Var Local(strlit "isz")).
Lemma YlCU p(e:S)c x args:YlCS p ->lreach p e c x ->YN c(strlit "generic_call")args ->x=e/\args=YlCR p.
Proof.
intros[E|(E&N)]L Here.
- rewrite E in L;pose proof(fun H=>lone_call _ _ _ _ _ _ H L)as Lone;destruct(Lone Logic.I)as(-> & ->).
cbn[YN]in Here;split;[reflexivity|destruct Here as(_&Eq);first[exact Eq|exact(eq_sym Eq)]].
- rewrite E in L;destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
+cbn[YN]in Here;split;[reflexivity|destruct Here as(_&Eq);first[exact Eq|exact(eq_sym Eq)]].
+exfalso;exact(YgA _ _ _ _ _ _ Tail Here N).
Qed.
Lemma YlCV pay(v:S)c x args b ls rt i j m n:YlCT pay ->code v=Yi ->FLOOKUP(locals v)(strlit "in_size")=Some(Yi6 i j m n) ->
lreach pay v c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
exists gas,eval v YG9=Some(ValWord gas) /\eval x YG9=Some(ValWord gas) /\
Ya(set_locals ls(dec_clock x))(strlit "gas")gas/\Ya(set_locals ls(dec_clock x))(strlit "in_size")(Yhy i j m n).
Proof.
intros(E1&E2&E3&E4&E5&A0&A9)C Size L Here Entry.
pose proof(Yw4[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1&L1&M1&C1&Slots1).
assert(Size1:FLOOKUP(locals e1)(strlit "in_size")=Some(Yi6 i j m n))by(rewrite Slots1 by discriminate;exact Size).
rewrite E2 in L1;destruct(YlCJ _ _ _ _ _ _ _ _ _ _ _ Size1 C1 L1 Q)as(e2&L2&Isz&M2&C2&Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3&L3&M3&C3&Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4&L4&M4&C4&Slots4).
destruct(YlCU _ _ _ _ _ E5 L4 Here)as(-> & ->).
pose proof Entry as(vs&Eval&Look&_);rewrite C4 in Look.
destruct(Yh9Q _ _ _ _ _ _ A0 Eval Look)as(gas&Fwd&Gas).
destruct(YlCI _ _ _ _ _ _ A9 Eval Look)as(size&Isz4&Len).
unfold Ya in Isz4;rewrite Slots4,Slots3,Isz in Isz4 by discriminate;injection Isz4 as<-.
exists gas;split;[|split;[exact Fwd|split;[exact Gas|exact Len]]].
unfold YG9 in Fwd|- *;cbn[eval]in Fwd|- *;rewrite Slots4,Slots3,Slots2,Slots1 in Fwd by discriminate;exact Fwd.
Qed.
Definition YlCW op:=match prefix_target is_mark[](Yh(Yaz op))with Some p=>p|None=>panLang.Skip end.
Example size_cut_check:YlCT YuT/\YlCT cc_pay/\YlCT(YlCW 244) /\YlCT(YlCW 250).
Proof. vm_compute;repeat split;first[left;reflexivity|right;split;reflexivity|reflexivity]. Qed.
Example quiet_cut_check op:op=244 \/op=250 ->prefix_target is_mark[](Yh(Yaz op))=Some(YlCW op) /\
free(before_mark is_mark(Yh(Yaz op)))=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Lemma YlCX op(h:S)c x args:call_op op ->lreach(Yh(Yaz op))h c x ->YN c(strlit "generic_call")args ->
exists pay v tgt,caller_path(YlCL op)tgt v(Yh(Yaz op))h/\lreach pay v c x/\YlCT pay.
Proof.
intros Op L Here.
pose proof(Yw4[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Kind:(op=241 \/op=242) \/(op=244 \/op=250))by(unfold call_op in Op;tauto).
destruct Kind as[Paid|Quiet].
- destruct paid_cut as(T1&T2&F1&F2&S1&S2&A1&A2&R1&R2).
assert(Sh:exists tgt pay,prefix_target YbX[](Yh(Yaz op))=Some tgt/\free(before_mark YbX(Yh(Yaz op)))=true/\
tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true/\free(rest tgt)=true/\YlCT pay).
{ destruct Paid as[->| ->];[exists YRq,YuT|exists YRr,cc_pay];repeat(split;[assumption|]);apply size_cut_check. }
destruct Sh as(tgt&pay&T&F&E&A&R&Pay).
destruct(cut_state generic_only YbX(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)
as(v&pre&Lv&Path&Rv&Run&Same).
exists pay,v,tgt;split;[replace(YlCL op)with YbX by(destruct Paid as[->| ->];reflexivity);exact Path|split;[|exact Pay]].
rewrite E in Lv;destruct(YeD _ _ _ _ _ Lv)as[(-> &_)|[In|(z&_&In)]].
+contradiction Here.
+destruct(YFo _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
+exfalso;exact(free_out _ _ _ _ R In Q).
- destruct(quiet_cut_check op Quiet)as(T&F).
destruct(cut_state generic_only is_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)_ _ h c x T F Q L)
as(v&pre&Lv&Path&_).
exists(YlCW op),v,(YlCW op);split;[replace(YlCL op)with is_mark by(destruct Quiet as[->| ->];reflexivity);exact Path|split;[exact Lv|]].
destruct Quiet as[->| ->];apply size_cut_check.
Qed.
Example quote_closed:forallb(YaG Ygej YlCP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlCY op(h x:S)q ev rec:call_op op ->mapped h ->YH ev ->Ya3 h ev rec ->
reached(Yh(Yaz op))h q x ->Ygej q=true ->spendable x ev=spendable h ev.
Proof.
intros Op M Fr St At Mark.
destruct(quote_paths op Op)as(_&_&_&Chk);apply andb_true_iff in Chk as(_&Prefix).
refine(proj2(reached_prefix_sound Ygej YlCP(arithmetic_read_only(arithmetic_reader 5))YlCN(Yh(Yaz op))h
(fun s=>Ya3 s ev rec/\spendable s ev=spendable h ev)_ _ _ quote_closed _ Prefix h q x(proj1 M)(reached_root _ _)(conj St eq_refl)At Mark)).
- intros s t Same(S1&S2);split;[exact(YhZ s t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybi,Yj;now rewrite(f_equal fst Same:memory t=memory s).
- intros p Pure u r t Now(S1&S2)Run _.
pose proof(Ydk _(@YbQ _ 5)p Pure u t r(YP _ _(proj1 M)_ _ Now)Run)as Same.
split;[exact(YhZ u t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybi,Yj;now rewrite(f_equal fst Same:memory t=memory u).
- intros p f args Ok Called.
unfold YlCN in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|Pop]|Mask].
+intros u b ls rt r t Now(S1&S2)Enter Run Flow.
destruct(YBi _ _ _ _ _ _ _ _ Pure(YP _ _(proj1 M)_ _ Now)Enter Run)as(Mz&Gz).
assert(Same:Yy t=Yy u)by(unfold Yy;now rewrite Mz,Gz).
split;[exact(YhZ u t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybi,Yj;now rewrite Mz.
+refine(YfLl _ h ev rec _ M Fr p f args _ Called).
apply bool_decide_spec in Pop;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Mask;subst f;intros u b ls rt r t Now(S1&S2)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Now)as Mu.
pose proof Enter as(vs&_&Found&_);assert(Lg:=Found);rewrite(proj1 Mu)in Lg.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs b ls rt Lg(set_locals ls(dec_clock u))t ex(proj1 Mu)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Found)as ->.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
pose proof S1 as(Ev&Cur&Em&Pl).
destruct(YwW(set_locals ls(dec_clock u))t ev v(proj1 Mu)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(Gl&Mem).
change(globals t=globals u)in Gl.
assert(Low:forall i,i+8<=240 ->Yj t ev i=Yj u ev i).
{ intros i I;unfold Yj;apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite<-S2;unfold spendable,Ybi;rewrite !Low by lia;reflexivity].
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh;rewrite Gl;exact Em|]]].
destruct Pl as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top;rewrite !Low,Gl by lia;exact(conj B8(conj B16(conj B232 Rest))).
Qed.
 
Theorem YlCZ op(o h v:S)tgt ev rec:call_op op ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->
YlT o ev rec h ->spendable h ev<=30000002 ->caller_path(YlCL op)tgt v(Yh(Yaz op))h ->
exists i j m n,FLOOKUP(locals v)(strlit "in_size")=Some(Yi6 i j m n) /\w2n(Yhy i j m n)<=2^32.
Proof.
intros Op M Fr Gap View Gas Path.
destruct(quote_paths op Op)as(Cut&Off&Keep&Chk).
apply andb_true_iff in Chk as(ChkV&_).
destruct(YTR _ _ _ _ _ _ _ Path Cut Off)as(x&Early&After).
destruct(YfH _ _ _ _ _ Early)as(pre&Run&Same).
pose proof(Yh9q _ _ _ o ev rec _ ChkV M Fr Gap View Run Logic.I)as Vp.
assert(Mark:Ygej(YlCM op)=true)by(destruct Op as[->|[->|[->| ->]]];reflexivity).
pose proof(YlCY op h x _ ev rec Op M Fr(proj1(proj1(proj1(proj1 View))))(cut_path_reaches _ _ _ _ _ Early)Mark)as Dx0.
pose proof(YHv o pre x ev rec(eq_sym Same)Vp)as Vx.
assert(Dx:spendable x ev<=30000002)by lia.
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
destruct Vx as(((Stack&_) &Buf&Ar) & (cur&Len&Al)).
pose proof(proj1(proj1 Stack))as Ev.
pose proof(Ybp x ev 64)as Gx.
assert(Bound:w2n(Yaa(memory x)ev 64)<=30000002)by(unfold spendable,Ybi in Dx;rewrite Gx in Dx;cbn[theWord]in Dx;lia).
assert(Roof:w2n cur<=scratchEnd).
{ destruct Buf as(fp&Fp&Base&Cap&Below);destruct Ar as(hp&fp1&sp& (_&Fp1&_) & (_&_&_&Fs&Top&_)).
rewrite Fp in Fp1;injection Fp1 as<-.
rewrite Ybp in Len;injection Len as Len;rewrite Len in Cap;lia. }
destruct(YlCF _ _ _ _ _ After)as(z&Ret).
assert(Size:exists i j m n,FLOOKUP(locals x)(strlit "in_size")=Some(Yi6 i j m n) /\w2n(Yhy i j m n)<=2^32).
{ destruct Op as[->|[->|[->| ->]]].
- exact(YlCD false x z ev _ cur(YgJ 241)(size_tail 241)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YlCD true x z ev _ cur(YgJ 242)(size_tail 242)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YlCE x z ev _ cur(YgJ 244)(size_tail 244)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YlCE x z ev _ cur(YgJ 250)(size_tail 250)_ Mx Fr Ev Gx Bound Len Roof Al Ret). }
destruct Size as(i&j&m&n&Size&Fit).
destruct(prefix_target(YlCL op)[strlit "in_size"](YlCM op))as[t|]eqn:K;[|discriminate Keep].
destruct(YlCG _ _ _ _ _ _ After t K)as(_&Slots).
exists i,j,m,n;split;[rewrite(Slots(strlit "in_size")(or_introl eq_refl));exact Size|exact Fit].
Qed.
End QdVt.

Module QdVu.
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

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QaD QlW Qsk QzX QjP QkQ Qqa Qkd Qau QCd QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QcOK Q8J QcLQ Qk6 QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QaJ QaX Qb4 QbY Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 Qjh Qel Qwn QyO QEu QU4 QHM QZ Qbz QhY Qkw Qam QhP Qd4 QkT QacM Qbw Qbg Qag QCY Qcg QqH QeF QbsC QyK Qe2 Qbr Qff QcA QeY QnL QoS Qadt QAh QOr Qbs6 QjV Qbs9 Qch QMa Qxf QbsD QbdY QbdX QbdJ Qa53 QaN QbM Qav Qba Qgn Qka QyW QId QdVq QdVr.
Open Scope N_scope.
Import ListNotations.
Import QbsD Qxg Qrm QcId QcXT Qk5 QNd QcaB Qca9 QcaD QcaI Qbs6 QbsP Q2k QdVs QdVt.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=200000000.
Lemma start_view(s h:S)ev rec:Yl h=Yl s ->Yay s ev rec ->Yad s ev ->Y8 s ->Ydy s ev ->YlT s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YHv s s h ev rec(f_equal(@Yy _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yl h=Yl s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybi,Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->Y8 s ->Ydy s ev ->
spendable s ev<=30000002 ->YifO h(Yaz op)ev rec ->
(forall o node a0,YN node(strlit "get_account")a0 ->Y6w(YeA op)h o ev rec node(strlit "get_account")a0) ->
lreach(Yh(Yaz op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YlCX op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YlCZ op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YlCV pay v c x args b ls rt i j m n Shape(YP _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path YbX tgt v(Yh(Yaz op))h).
{ replace YbX with(YlCL op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(YifX s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(Yhy i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
mapped s ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->Y8 s ->Ydy s ev ->
spendable s ev<=30000002 ->YifF h(Yaz op)ev rec ->
lreach(Yh(Yaz op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YlCX op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YlCZ op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YlCV pay v c x args b ls rt i j m n Shape(YP _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path Yg6(Y38(Yh(Yaz op)))x(Yh(Yaz op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(Yl5F d)as(Cut&N1&Free&_).
destruct(cut_state(YnZ[strlit "generic_call"])Yg6 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yaz(quiet_op d)))_ h c x Cut Free
(Yw4[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(YgU _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(YgA _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Ytk(request_site(YNQ(Yh(Yaz op))))y(Yh(Yaz op))h ->YlT s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(YifJ s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(YlCH start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(Yhy i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QdVu.

Module QdVv.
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

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu Qbw QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QOr QaD QlW Qch Qsk QzX QjP Qka QkQ Qqa Qkd Qau QCd QaN QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QyK QcOK Q8J QcLQ Qk6 Qbr QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 QjV Qjh Qel Qbg Qwn QyW QyO QEu QU4.
Open Scope N_scope.
Import ListNotations.
Import Q5w QcaL QcaD QbsD Qxg Qff Qgn QId QdVj QdVu.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yh(Yaz op))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let builder:=BuilderKeyBuffer buf in
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YDS s tx ->
Ydy s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok Ybn g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YUT cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Yifa input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YiYg o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbX(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yer s h1 ev rec MG1 Ex)Before After
(Yen s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yl4f s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl5A input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl4i cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl5B input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.

assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YXM h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb9 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(YiS pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yer pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyp cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdVv.

Module QdVw.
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
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Import Qff Qgn QZx QdVj QdVp QdVv.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached YA s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(Yl4g s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnQ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdVw.

Module QdVx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qdh Qbl Qdv Qaw Qj4 QdG Qaf Qao QJ QbH QN.

Import extra.
Import Q9U Qacf QGw Qj3.
 
Open Scope N_scope.

Local Definition emit_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdv.callees Ykh).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_emit_away_from_transfer_branch:
forallb(YaG emit_site dispatch_name)(functions guestAst)=true/\
excludes_site emit_site dispatch_name Ykh=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)(Seq YuK Ykh)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match YuK with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
YuK=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.


Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
eval(YCK en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YCK en msg).
pose proof(Ybd s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YKW s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem YlCa {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
reached prologue en site caller ->YN site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:emit_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaT emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YWs en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Yba _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YCK en msg)in*.
destruct(Ya2 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as<-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaT emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT emit_site dispatch_name Closed Ykh at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
Lemma zero_test_entry {F}(s:state 64 F)body ls rt:
code s=Yi ->
QJ.entry_call(set_var(strlit "v")YI1 s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
body=Yh guestFn_u256_is_zero/\FLOOKUP ls(strlit "a")=Some YI1.
Proof.
intros C(vs&Args&Lookup&_).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YI1 s))[Var Local(strlit "v")]=Some[YI1]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _;split;reflexivity|discriminate Lookup].
Qed.

Lemma YlCb {F}(s caller:state 64 F)site:
code s=Yi ->eval s Yd9s=Some YI1 ->
reached guarded_transfer s site caller ->emit_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_emit_away_from_transfer_branch as(Closed&_).
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])Yd9s
(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s Yd9s=Some _|-_=>rewrite V in Eq;injection Eq as<- end.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(p&u&Edge&Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer YuK prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &_)end.
pose proof(YaT emit_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YI1 s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>
rewrite(Yd9t st Arg)in E;injection E as<- <- end.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(p' &u' &Branch&Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;
destruct(decide(strlit "z"=strlit "z"))in E;[injection E as<-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;
pose proof(YaT emit_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.

Theorem YlCc {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->Yiw en msg ->
reached prologue en site caller ->YN site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag&Field& [->|Value]).
{ exact(YlCa en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:emit_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaT emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YWs en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Yba _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YCK en msg)in*.
destruct(Ya2 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s Yd9s=Some YI1).
{ unfold Yd9s;cbn[eval];rewrite(Ybd s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+exact(YlCb s caller site Code V After Move).
+pose proof(YaT emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT emit_site dispatch_name Closed Ykh at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QdVx.

Module QdVy.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVx QdVp QdVm Qbsb Qbsa Qa59 QHM QD7 QdVj QdVn QdVo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->Yiw en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yhsu en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(YlCc en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->Yiw z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg1P p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yl7 g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdVy.

Module QdVz.
Import byte.
Import QjA QOL QOk Qiz QMb QDo QLy QhT QpP QdP Qbq Qbg QEh QDX QPG QKq QgZ QxE Qca Qa8 Qc8 QdW QzM Qs5 QN8 Qaq Qby QmE QOE QGf QPw QNc QMc QcZ QiU Qgp QoQ QiT Qkg Qxm QxW QQP Qbp QOM QPq QON QQ0 QI0 Qtz QbF QAU QPv QC1 QRz Qni QRA QRB QRw QRC QaW Quf QNa QOo Qbo QRO QRj QxJ QJk Qmi Qa3 Qmp Qao QaK QaG Qqy Qvu QB2.
Import QFa QSm Q2q Qqa Qk4 QO1 Q2R Qs3 QcI MessageFields.
Import Qaw Qa7 QeJ Qa6 QpC Qgl Qa1 QME Qya QQQ QBd QRy QPc QN7 QBY QeE Qke QQG QIG QEF QQA QSh QyR Qu4 Qm5 Qkb QA1 QC7 QbL QTP Qvk QTX QUe QTY QTZ QRW Qog Ql5 QaP QkQ Qup Qjh QtD QqM Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Q37 QbK Qiq QQ4 Qdo QfM QJ8 QQH QaN Qbr QbU QfI Qbu Qgs QaZ QuA Qbz QeY QNd QGw QhL QMT QnE Qux Qhh Qxg QNP QM1 Qka Qbh Qf5 Qrk QPN Qwn QDv QOO QmS Qkl Qbi QiE.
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
Import QuE QpV Qto Qfb QnZ QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ Qpu QjT Qzx Qwi Qgd QeI QdF QBH Qv8 QlD QrG QfT Qm7 QrH Qvd Qr3 QuN QrT Qfn QaA Qb8 QhB QdC QoH Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso QqW QuQ Qu8 Qtx Qj1 QkC QkK QhQ QtO Qsv Qq6 QrS QuV QrB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm Qkt Qae Qap QiP QfN Qu6 Qma Qj6 Qji Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt QU Qbm Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt QrQ Qe4 QtJ QoF QnX.
Import QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA.
Import QvY QvZ Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV QyO QTH QOr Qk5 QjE Qce QC2 QkE Qb3 QyW QjV QAl Qzq.

Import QHM QD7.
Open Scope N_scope.
Import ListNotations.
Import Q2k QdVj QdVy QdVu.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yer x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeV h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl5F b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Yv4 input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(YdK(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Yl7 g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFS(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeE input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdVz.
