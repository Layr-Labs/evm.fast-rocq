From Candidate Require Import ProofBatch0015 ProofBatch0016 ProofBatch0000 ProofBatch0001 ProofBatch0166 ProofBatch0182 ProofBatch0158 ProofBatch0167 ProofBatch0017 ProofBatch0007 ProofBatch0014 ProofBatch0004 ProofBatch0005 ProofBatch0120 ProofBatch0006 ProofBatch0010 ProofBatch0119 ProofBatch0154 ProofBatch0018 ProofBatch0002 ProofBatch0155 ProofBatch0164 ProofBatch0159 ProofBatch0043 ProofBatch0019 ProofBatch0034 ProofBatch0044 ProofBatch0169 ProofBatch0049 ProofBatch0024 ProofBatch0075 ProofBatch0013 ProofBatch0170 ProofBatch0171 ProofBatch0160 ProofBatch0053 ProofBatch0021 ProofBatch0046 ProofBatch0035 ProofBatch0023 ProofBatch0039 ProofBatch0038 ProofBatch0012 ProofBatch0032 ProofBatch0060 ProofBatch0061 ProofBatch0003 ProofBatch0028 ProofBatch0011 ProofBatch0040 ProofBatch0029 ProofBatch0025 ProofBatch0052 ProofBatch0070 ProofBatch0041 ProofBatch0047 ProofBatch0020 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0068 ProofBatch0008 ProofBatch0037 ProofBatch0051 ProofBatch0026 ProofBatch0162 ProofBatch0042 ProofBatch0063 ProofBatch0022 ProofBatch0045 ProofBatch0036 ProofBatch0009 ProofBatch0172 ProofBatch0050 ProofBatch0163 ProofBatch0076 ProofBatch0054 ProofBatch0165 ProofBatch0085 ProofBatch0090 ProofBatch0156 ProofBatch0157 ProofBatch0173 ProofBatch0181 ProofBatch0180.
From Galette Require Base Classical.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith panLang pan_simp pan_globals pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations Challenge NatE SubmissionModel Observations SourceOrder SourceFacts SourceAllocation Parameters.
From InitE.Guest Require HostMemory GasLimit Ast Basic.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendSimplify FrontendStructs FrontendGlobals.
From InitE.Baseline Require BaselineCertificate Submission.
From Stdlib Require ZArith Classical_Prop.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend.semantics Require targetProps targetSem.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.semantics Require ast.
Module Qem5.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QelK Qelr Qem1.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qem2 Qem3 Qa4E.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ymfy g h(s:crepSem.state 64 F)kind name es: (forall p m,clock m<clock s ->follows g h p m) ->follows(free_layer g) (grade_layer h) (crepLang.Call kind name es)s.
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
destruct kind as[[rts[[tag q]|]]|];cbn[erase grade_layer free_layer]in*;unfold call_parts;rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body]in*;rewrite Ymfu,A;unfold lookup_code;rewrite L',V;cbn beta iota in*;try rewrite K.
all:change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));rewrite crepSem.fcl_evaluate;change(set_locals(FEMPTY|++ZIP(ns,args))(dec_clock(stripped s k)))with(stripped x(k-1));rewrite B.
all:destruct a as[[ | |n|n|vs|eid|f]|];cbn[YBX]in*;try solve[injection Run as<- _;contradiction].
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
End Qem5.
Module Qem6.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qder QelK Qelr Qem1.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qem2 Qem3.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ymfz g h(s:crepSem.state 64 F)p:atomic p ->follows(free_layer g) (grade_layer h)p s.
Proof.
destruct p;cbn[atomic];intros At r t k E Good Nt Le;try contradiction;cbn[erase grade_layer free_layer];rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;rewrite ?Ymfu;try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;cbn[stripped crepSem.set_clock crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- <-;exists k;split;[exact Le|split;[reflexivity|apply N.le_refl]]];try solve[injection E as<- _;contradiction].
injection E as<- <-. exists(k-1). split;[change(clock(dec_clock s))with(clock s-1);lia|].
match goal with H:(clock s=?0)=false|-_=>apply N.eqb_neq in H end.
rewrite(proj2(N.eqb_neq k 0)ltac:(lia));split;[reflexivity|apply N.le_refl].
Qed.
End Transport.
End Qem6.
Module Qem7.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QelK Qelr Qem1.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qem2 Qem3 Qem4.
Local Open Scope fmap_scope.
Import Qem5 Qem6.
Section Transport.
Context {F:Type}.
Lemma Ymg0 g h cap: (forall p(s:crepSem.state 64 F),clock s<cap ->follows g h p s) ->forall p(s:crepSem.state 64 F),clock s<=cap ->follows(free_layer g) (grade_layer h)p s.
Proof.
intros IH p;induction p using crepProps.cprog_nested_ind;intros s Le;try solve[apply Ymfz;exact Logic.I];try solve[apply Ymfy;intros;apply IH;lia].
- apply Ymfw;intros;apply IHp;exact Le.
- apply Ymft;[now apply IHp1|]. intros m E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply Ymfv;[apply IHp1|apply IHp2];assumption.
- apply Ymfx.
+apply IHp;change(clock(dec_clock s))with(clock s-1);lia.
+intros;apply IH;lia.
Qed.
Lemma Ymg1 n p(s:crepSem.state 64 F):clock s<=N.of_nat n ->follows(free_grade n) (execution_grade n)p s.
Proof.
revert p s;induction n;intros p s L;cbn[execution_grade free_grade].
- apply(Ymg0 _ _ 0);[intros;lia|exact L].
- apply(Ymg0 _ _(N.of_nat(Datatypes.S n)));[intros;apply IHn;lia|exact L].
Qed.
Theorem Ymg2 p(s:crepSem.state 64 F)r t:crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s(clock s))=(r,stripped t l) /\ crep_steps(erase p) (stripped s(clock s))<=free_steps p s.
Proof.
intros E Good Nt;exact(Ymg1(N.to_nat(clock s))p s ltac:(lia)r t(clock s)E Good Nt(N.le_refl _)).
Qed.
End Transport.
End Qem7.
Module Qem8.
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
Import Qa4J.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qelt Qelu Qem2 QelN Qem7 Qels Qem1.
Definition Ymg3 input mem:=crepSem.set_code(alist_to_fmap Qelt.down)(YEZ input mem).
Definition proc64:= (funname*(list N*crepLang.prog 64))%type.
Definition Ymg4(f:crepLang.prog 64->crepLang.prog 64) (l:list proc64):=List.map(fun '(name,(ns,p))=>(name,(ns,f p)))l.
Definition YsY(f:crepLang.prog 64->crepLang.prog 64) (m:fmap funname(list N*crepLang.prog 64)):=FMAP_MAP2(fun '(_,(ns,p))=>(ns,f p))m.
Lemma Ymg5 f l:YsY f(alist_to_fmap l)=alist_to_fmap(Ymg4 f l).
Proof.
apply fmap_ext;intro name;unfold YsY,Ymg4;rewrite FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map];destruct(decide(g=name));[reflexivity|exact IH].
Qed.
Lemma Ymg6:Ymg4 erase(Ymg4 crep_arith.simp_prog Qelt.down)=Ymg4 crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl(Ymg4 crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque Qelt.down FrontendCrep.crep YEZ alist_to_fmap FMAP_MAP2.
Lemma Ymg7 {F} (s:crepSem.state 64 F)k c:YsY erase(YsY crep_arith.simp_prog c)=YsY crep_arith.simp_prog(crepSem.code s) ->stripped(YKb(crepSem.set_clock k(crepSem.set_code c s)))k=YKb(crepSem.set_clock k s).
Proof.
intros C;exact(f_equal(fun d=>crepSem.set_code d(crepSem.set_clock k s))C).
Qed.
Lemma Ymg8 input mem k:stripped(YKb(crepSem.set_clock k(Ymg3 input mem)))k=YKb(crepSem.set_clock k(YEZ input mem)).
Proof.
assert(C:YsY erase(YsY crep_arith.simp_prog(alist_to_fmap Qelt.down))=YsY crep_arith.simp_prog(crepSem.code(YEZ input mem))).
{ rewrite YalM,!Ymg5,Ymg6;reflexivity. }
unfold Ymg3. apply Ymg7. exact C.
Qed.
Theorem Ymg9 input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(Ymg3 input mem))=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->guest_entry_grade input mem k<=5*(k-crepSem.clock u).
Proof.
intros E ok Nt. set(s:=crepSem.set_clock k(Ymg3 input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YKb s)=(r,YKb u))in run.
pose proof(free_steps_bound fee5 5 _ rate5(crepLang.Call None(strlit "main") []) (YKb s)r(YKb u))as B.
assert(C:crepSem.code(YKb s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qelt.down)).
{ reflexivity. }
specialize(B C(N.le_0_l _)run ok Nt).
assert(Z:seg fee5 5(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee5(strlit "main")-5)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 Qelu.checked_table). }
rewrite Z,N.add_0_l in B. destruct(Ymg2 _ _ _ _ run ok Nt)as(l&_&_&Bound).
change(crepSem.clock(YKb s))with k in Bound;unfold s in Bound;rewrite Ymg8 in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
End Qem8.
Module Qem9.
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
Import Qdfp QelV Qem8.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import QmJ Qa4o QelU.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ymg3 input Y5Q))=(q,v) /\ q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4o QelU.
Lemma charged_inputs cap:covered_clock cap ->local_runs cap ->YlPu(6*SUC cap).
Proof.
intros P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ymg9 _ _ _ _ _ E O Nt)as grade.
destruct(loop_run_at_clock input Y5Q target_mem out events cap base Yam9 T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import GasLimit.
Import Submission.
Import QmJ.
End Qem9.
Module QemA.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Opaque evaluate.
Definition YmgA(x:varname):exp 64:=Op asm.Add[Var Local x;panLang.Const(n2w 1)].
Definition is_inc(x:varname)(e:exp 64):bool:=match e with|Op asm.Add[Var Local y;panLang.Const k]=>bool_decide(x=y) &&bool_decide(k=n2w 1) |_=>false end.
Lemma YmgB x e:is_inc x e=true ->e=YmgA x.
Proof.
unfold is_inc;destruct e;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite Bool.andb_true_iff;intros[A B];apply bool_decide_spec in A,B;unfold YmgA;congruence.
Qed.
Fixpoint walk(x:varname)(p:prog 64)(i:bool):option bool:=match p with|Dec y _ _ q=>if bool_decide(x=y)then None else walk x q i|Assign Local y e=>if bool_decide(x=y)then if i then None else if is_inc x e then Some true else None else Some i|Seq l r=>match walk x l i with Some h=>walk x r h|None=>None end|_=>None end.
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
destruct(is_inc x e)eqn:L;[apply YmgB in L;subst e|discriminate W].
injection W as<-. unfold at_bit in A. cbn[YmgA eval extra.OPT_MMAP]in E;rewrite A in E.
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
End QemA.
Module QemB.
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
Import Qap Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qelt QdOb.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YE p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import QemA.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOb.guest_allow f,QdOb.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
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
End QemB.
Module QemC.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelt QemB QbZ.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with|Seq x y=>front x+N.of_nat(settle x)+front y|If _ x y=>N.max(front x)(front y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with|Tick=>false|Seq x y|If _ x y=>plain x&&plain y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q|While _ q=>plain q&& (front q<=?128) |_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:lookup_code orig_table name vs=Some(p,(ls,sh)) -> (plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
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
End QemC.
Module QemD.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelt QemB QbZ.
Local Open Scope fmap_scope.
Import QemC.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\ source_work bare(mark n p)(painted s k)=source_work YE p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YE p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:N.of_nat n<=k ->evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\ source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite YaR;cbn[work_layer];rewrite T,<-YaR,B.
change(YiK 0(YnW(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End QemD.
Module QemE.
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
Import Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelt QemB QbZ.
Local Open Scope fmap_scope.
Import QemC QemD.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\ source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !YaR;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !YaR;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaR,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaR,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\ source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\ source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaR;cbn[work_layer].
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
Lemma many_run n p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\ source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\ source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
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
End QemE.
Module QemF.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelt QemB QbZ.
Local Open Scope fmap_scope.
Import QemE QemC QemD.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F): (n<=5)%nat ->advances n p(dec_clock s) -> (forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaR;cbn[work_layer];unfold Yan;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!YaR.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[Ykp];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End QemF.
Module QemG.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelt QemB QbZ.
Local Open Scope fmap_scope.
Import QemC QemD.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !YaR;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End QemG.
Module QemH.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelt QemB QbZ.
Local Open Scope fmap_scope.
Import QemC QemD.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaR;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!YaR,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!YaR,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaR,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaR,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F): (forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!YaR,W]].
Qed.
End Marked.
End QemH.
Module QemI.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelt QemB QbZ.
Local Open Scope fmap_scope.
Import QemC QemD QemF.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];unfold YgT;rewrite H,painted_eval.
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
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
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
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];unfold YgT;rewrite H,painted_eval.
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
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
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
End QemI.
Module QemJ.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QemB QbZ.
Local Open Scope fmap_scope.
Import QemC QemD QemF QemG QemH QemI.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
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
End QemJ.
Module QemK.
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
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I Qelt.
Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:evaluate(entry_call,set_clock k s)=(r,t) ->YWi r out ->semantics s(strlit "main") <>Fail.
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
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact YalF|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End QemK.
Module QemL.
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
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I Qelt.
Import panProps.
Import QemK.
Theorem early_entry input s0 k r t:evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\ evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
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
Definition shadow_run input out events cap:=exists s0 res t,evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\ evaluate(entry_call,set_clock cap s0)=(res,t) /\ YWi res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->Yal6 k(sourceInitialState input) (strlit "main")early=Yal6(SUC k) (YalD input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(YalC k _ _ _ _(bytes_in_word*n2w globalsWords)%w(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists ctx s r t,decs_stcnames[]later=Some ctx/\ evaluate_decls(set_structs ctx(YalD input mem ls))later=Some s/\ evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YWi r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:Yal6 cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold Yal6;rewrite early_context,D. unfold Yal5;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(YalH _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End QemL.
Module QemM.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Import QemA QemB QO8.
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
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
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
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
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
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 9 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 9 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 9 q else 0 else 0|_=>0 end.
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
End QemM.
Module QemN.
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
Import Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Import QemB.
Local Opaque evaluate.
Import QemM.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st)-bonus p st)%Z in(fst(fst(flows 9 a5 p))<=balance)%Z/\ (fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\ (forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=repeat multimatch goal with H:paid ?p ?s _ _|- _=>match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T; [try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end; (split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YFc q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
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
- apply Z.leb_le in V1. unfold Yan in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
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
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Ykp]in W;try solve[injection W as<-;assert(award 9 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YgT in W.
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
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YgT in W.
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
assert(H:forall d p,priced_run(Ybr charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QemN.
Module QemO.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QemB Qelt.
Lemma allowance_ok:List.forallb(ok 9 a5)(functions shadow)=true/\ fst(a5(strlit "main"))= (-1)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb(ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End QemO.
Module QemP.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3h QkF Qaz Qap QG QmJ.
Open Scope N_scope.
Import ZArith.
Import QdO3 Qgf QdOb QdOc.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import Qelt QemC QemD QemJ QemL QemB QemN QemO.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-9)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+15)/9.
Lemma dominates p:bare p<=YE p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:Yajs input out budget ->Yko0 input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaB YE entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(QemN.priced_work_clock _ unmarked_ok YE dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold QemN.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[QemM.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
Theorem YmgC input out events budget:sourceBehaviour input=Terminate out events ->Yajs input out budget ->shadow_run input out events(budget_ticks budget).
Proof.
intros src bounded;destruct(Ya1o _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(YaB YE entry_call(panSem.set_clock k s))as[n W].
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
pose proof(QemN.priced_work_clock _(proj1 allowance_ok)bare(fun _=>N.le_refl _)entry_call(panSem.set_clock(400*k)u)n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold QemN.paid in Paid;specialize(Paid ok ltac:(cbn[fst];intros ->;exact O));destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:400*k<=b+l)by(cbn[QemM.bonus entry_call snd painted panSem.clock panSem.set_code panSem.set_clock]in P;unfold b,budget_ticks;lia).
set(used:=400*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock(400*k)u)-panSem.clock(painted t l))(panSem.set_clock(400*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _(b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t(b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(stamp_decls _ _ _ FEMPTY D).
Qed.
End QemP.
Module QemQ.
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
Import Qa4H.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qa4I Qa4J.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import Qelt QemK QemL Qem8.
Lemma YmgD:Qelt.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl Qelt.down). Qed.
Lemma YmgE:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qelt.down early.
Theorem YmgF input mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ymg3 input mem))=(res,u) /\ YalJ res out/\ events=io_events(crepSem.ffi u).
Proof.
intros M price. destruct(local_globals_run input mem FEMPTY out events cap M price)as(ctx&st&r&final&C&D&E&O&obs).
destruct(YalL(SUC cap) (YalD input mem FEMPTY) (Ymg3 input mem)later(strlit "main")ctx st r final out)as(res&u&run&out_ok&clocks&fs).
- unfold state_rel;repeat split;reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,early_names.
- reflexivity.
- unfold Ymg3;cbn[code set_code];rewrite YmgD;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact YmgE.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite<-fs].
Qed.
End QemQ.
Module QemR.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm Qbf QbQ QdJ9 QbY QJ Qi2 QcL Qgf QdJA Qx0 QdZY QdPe QdK9 Qpn QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcE Qb7 Qdk Qdl7 Qdl9 QdlA QdlB QdlC QdlD QdlH QdlG Qac QWQ Qkp QY QdnG.
  Import QdnV Qdnb.
  Definition YmgG:list(mlstring*N):=(strlit "build_mpt_indexed",YlZT)::trie_tops++trie_layers.
Definition YmgH:=(strlit "compute_requests_hash",Qdft.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::YmgG.
Lemma YmgI:Y3n YmgH.
Proof.
refine(YRu _ _ _ _ _ _ _ QdJA.requests_decl(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydy;exact(Qdft.requests_hash_work _). }
refine(YRu _ _ _ _ _ _ _ requests_known(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydy;exact(Ykba _ _ _ _(Ykbg _)requests_checked). }
refine(YRu _ _ _ _ _ _ _ Ykvv(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydy;exact(Ykvu _). }
exact(YRu _ _ _ _ _ _ trie_env_covered trie_decl YlZV).
Qed.
Definition YmgJ:=QdnO.enc_table|+ (strlit "block_rlp_length",QdnU.length_price).
Lemma YmgK F:@Yds F(YaN YmgJ).
Proof.
refine(Ylu _ _ _ _ _ _(QdnO.YlYe F)_(QdnU.YlYt F)).
vm_compute;reflexivity.
Qed.
Definition YmgL f:=if bool_decide(f=strlit "block_rlp_length")then YaN YmgJ f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over YmgH f.
Definition YmgM:=Eval vm_compute in match normal_quote_using YlWc YmgL(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print YmgM.
Lemma YmgN:normal_quote_using YlWc YmgL(Yh guestFn_payload_header)=Some YmgM.
Proof. vm_compute;reflexivity. Qed.
Theorem YmgO:phase_ok Header YmgM.
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)YmgI)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(Un&P).
set(body0:=Yh guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:YhX body0 start YmgL).
{ intros f ps p sh n Decl;unfold YmgL;destruct(bool_decide(f=strlit "block_rlp_length"))eqn:Len.
{ intros Fee;apply Ydy;exact(YmgK _ _ _ _ _ _ Decl Fee). }
destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Test.
- apply bool_decide_spec in Test;rewrite Test in Decl;intros[= <-].
rewrite QdJA.requests_decl in Decl;injection Decl as _<- _.
intros en r t j Path Me.
destruct(Y5z _ _ _ no_hash _ _ YlWg start en _(proj1 Mh)Path hash_marked)as(v&V&Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(reached_trans _ _ _ _ _ _ AtH Rv)as Full.
destruct(YlWl _ v 0 M B Un P(N.le_0_l _)Full)as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(YlWd en Me(YlWm v en hp(path_mapped _ _ _ _ M Full)H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j(reached_trans _ _ _ _ _ _ AtH At)). }
refine(YVZ _ _ _ _ Prices _ _ _ YmgN start out fin cost(reached_root _ _)Mh).
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as<-.
intros st r t j At Map E Nt W.
destruct(YlWb _ st 0 M B Un P(N.le_0_l _) (reached_trans _ _ _ _ _ _ AtH At))as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.
Print YmgM.
Print payload_price.
End QemR.
Module QemS.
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
Import QdSf Qb8 QbY Qbg QaW Qav Qdo Qc7 QY QG QN QT QJ Qaf QQ QaS Qai QP0 Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdl0 QdW QcHy Qdl1.
Theorem YmgP input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 -> ~QdoK.Ylat start ->reached QG.entry_call start Yet s ->YaK 2749148992(globals s).
Proof.
intros D start M U P Large At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfz _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc3 YJK _ _ _ _ C R Mark)as Z;rewrite Yl3N in Z;destruct Z as[<-|[]].
pose proof(YJ _ _ C _ _ R)as Cb.
refine(YpQ YlWT YaO b s Yet 2749148992 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaU _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(YjV,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;destruct(Y16 b _ Yk7 Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
assert(Root:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction) (set_locals ls(dec_clock b))).
2:{ destruct(QdoK.journal_floor input ctxt s0 k _ 0 D Root(N.le_0_l _)U P b R)as[_[Small|Big]];[contradiction|exact Big]. }
eapply reached_trans;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End QemS.
Module QemT.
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
Import QN QT QQ QaP Qad QJ QG QaT QkC QbY QaEx Qh5 Qap Qab Qai QkH.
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
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy Qgf QVt.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy QVt QdJ4 QdJ5 Qgf QaR QbZ QdJP Qc6 QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import QdJP Qdkx Qdo4 Qdo5 QdoG QdoA QemS.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,Ylad start s ->I s 400000000) /\ (forall s t fuel,Ylad start s ->I s fuel ->reached QG.entry_call start YdI(dec_clock s) ->evaluate(YdI,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*7178+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ybv C QG.entry_call start YdI flat -> (forall s u,reached QG.entry_call start YdI s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->Yd8 C s YdI(fixed+rate*u)) ->live_debits start debit -> ~QdoK.Ylat start ->Ybv C QG.entry_call start Yet(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)Large s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlaU C QG.entry_call start tx_guard YdI(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YE5 YdI eq_refl _ _ Step).
- pose proof(Ylam _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YE(While tx_guard YdI))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YE(While tx_guard YdI))with 4 in X.
destruct(YmgP input ctxt s0 k s D Ms U P Large At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=7178).
{ unfold heap_rank,row_bytes;rewrite(YkVs s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2749148992)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End QemT.
Module QemU.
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
Import QN QT QQ QaP QJ QG QaT Qaw QkC QbY Qb7 QcE QaEx Qh5 Qab.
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
Import QN QT QG QQ QJ Qaw QcE Qb7 Qe4 QiD Qfy QcK QcL Qgf QVt.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcE Qb7 Qe4 QiD Qfy QcK QcL QVt QdJ4 QdJ5 Qdk Qgf QaR QbZ QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdo5 QemT QcK QcL Qdk Qaw QcE Qb7.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdI s ->evaluate(YdI,s)=(None,t) ->mapped s ->has_heap s ->Yd8 C s YdI b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>Ybv C QG.entry_call(set_clock k s0)YdI flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=> ~QdoK.Ylat(set_clock k s0) ->Ybv C QG.entry_call(set_clock k s0)Yet(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small)Large.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6(set_clock k s0)M Base(Yf7 _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdI,s)=(None,t))D M Base U P Flat _ _ Large).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End QemU.
Module QemV.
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
Import Parameters.
Import Base.
Import words alignment.
Import extra.
Import list.
Import SourceSemantics.
Import Qh5 Qao Qgn.
Import QdL Q6M.
Import Q8y QaBb Qab QQx Qa37 QkN Qsv QdN QaVe QaS.
Import QJ QaR Qe7 QdX QhP Qs1 QBz QBT QjJ QT QN Qrl Qap Qaz Qb4 QsX QbZ QQ Qa6.
Import Qh7 Qae QaL Qad QZ QaEV Qbb QaP QaEY Qa0B QaEZ QhC QaZ Qa2 Qdb QU Qa38 QxY QaVf Qlk Qx4 QdVa QaEd QrO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition row_width:N:=65536.
Definition YmgQ:N:=Eval vm_compute in match Yad6 32(n2w 1)4 32(n2w 1)with Some p=>p|None=>0 end.
Lemma YmgR(next root:word 64)cap:w2n next+1<=cap ->root<>n2w 0 ->Yad6 32 next cap 32 root=Some YmgQ.
Proof.
intros Room NZ;unfold Yad6,YK0,YaYh,YacE,Yabj,Yad2,Yacs,Yack.
destruct(bool_decide(root=n2w 0))eqn:R;[apply bool_decide_spec in R;contradiction|].
change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn iota.
destruct(N.ltb_spec(w2n next)cap);destruct(N.ltb_spec cap(w2n next));try lia.
vm_compute;reflexivity.
Qed.
Theorem YmgS {F} (s t:state 64 F)tab heap keys nodes order cap rows total value ret k:YJs s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yn s heap ->w2n order+(cap+1)*8<=w2n heap ->w2n heap<=w2n Yy ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_set)s=Some k ->k<=YmgQ.
Proof.
intros Index Row Room Cap M T V Hp Low Lim Run Work.
destruct Index as[(_&Empty&Layout&Head)|(pos&next& ((Layout&Head) &root&live&tag& (Index&_) &Before) &Count&Next)].
- assert(Slot:Yao s tab 0(n2w 32))by(destruct Layout as(_&_&_&_&_&L&_);exact L).
pose proof(YaaR s t tab(n2w 1)(n2w cap)32 ret k M T Empty ltac:(split;[intros off w Q;apply Head;destruct Q as[Q|[Q|Q]];injection Q as -> ->;auto|exact Slot])ltac:(rewrite(w2n_n2w cap),N.mod_small by lia;change(1<=cap);lia)ltac:(reflexivity)Run Work)as P.
eapply N.le_trans;[exact P|vm_compute;discriminate].
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
rewrite word_mul_n2w in Tree.
assert(NZ:root<>n2w 0)by(intro E;specialize(Before root Top);rewrite E in Before;change(0<0<w2n next)in Before;lia).
assert(Tab:w2n tab+88<=w2n heap)by(destruct Layout as((A&B&C) &D&E&_);change(w2n Yy)with 2952790016 in*;nia).
exact(Yad7 s t tab heap next 32 32 keys nodes order pos cap root live tag value ret k _ M T V Tree Top Root Head Hp Tab Lim ltac:(lia)ltac:(lia)Layout(YmgR next root cap ltac:(lia)NZ)Run Work).
Qed.
Lemma YmgT {F}(s:state 64 F)(p n:word 64)o:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s)(strlit "out")=Some o ->w2n n<=row_width ->Ybr s(Yh guestFn_keccak256)(sharp_steps row_width).
Proof.
intros M P N O Short.
assert(Up:sharp_steps(w2n n)<=sharp_steps row_width).
{ unfold sharp_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.Div0.div_le_mono,Short. }
refine(goes_work F sharp_table 30 _ s[(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)]_(YkWd F)M _ _).
- intros x v u A B;cbn[assoc]in A;unfold Ya in*.
destruct(Ydr x(strlit "p"))as[->|_];[injection A as<-;congruence|].
destruct(Ydr x(strlit "n"))as[->|_];[injection A as<-;congruence|].
destruct(Ydr x(strlit "out"))as[->|_];[injection A as<-;congruence|discriminate A].
- intros w _;refine(keccak_goes p n o w _ _ _ _);[intros k H|intros v w' k H _];exact(N.le_trans _ _ _ H Up).
Qed.
Definition YmgU:exp 64:=match db_len with panLang.Load _ e=>e|e=>e end.
Lemma YmgV {F}(s:state 64 F)arr i:Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")i ->eval s YmgU=Some(ValWord(Ym7 arr i+n2w 8)%w).
Proof.
intros A I;unfold YmgU,db_len;cbn[eval extra.OPT_MMAP];unfold Ya in A,I;rewrite A,I;cbn.
unfold Ym7,YgU;rewrite ?(proj1 WORD_ADD_0),?(proj2 WORD_ADD_0),<-?WORD_ADD_ASSOC,?(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YmgW:N:=Eval vm_compute in 1+(YE YbnS+sharp_steps row_width)+(1+(YE db_set+YmgQ)+YE YbnT).
Print YmgW.
Theorem YmgX {F}(s t:state 64 F)tab keys nodes order cap rows total arr st pad out len k:YckL s tab keys nodes order cap rows(YckS arr total) ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YaK(w2n order+(cap+1)*8)(globals s) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")(n2w rows) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->memory s(Ym7 arr(n2w rows)+n2w 8)%w=panSem.Word len ->w2n len<=row_width ->evaluate(snd Yzu,s)=(None,t) ->source_work YE(snd Yzu)s=Some k ->k<=YmgW.
Proof.
intros Index Row Room Cap(hp&Hp&Before&End)M T Arr I St Pad Out As Ap S P O Cell Short Run Work.
rewrite db_row_shape in Run,Work.
destruct(Yl8H _ _ _ _ _ Run Work)as(mid&a&b&Hash&A&Rest&B& ->).
destruct(Yl8H _ _ _ _ _ Rest B)as(u&c&d&Put&C&Advance&D& ->).
destruct(YBE _ _ _ _ _ Hash A)as(vs&body&ls&sh&rv&z&j&Args&Look&Call&J&Eq& ->).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src)as[src|]eqn:Src;[|discriminate Args].
destruct(eval s db_len)as[len_value|]eqn:L;[|discriminate Args].
destruct(Yg4 _ _ _ L)as(n& ->);destruct(Yg4 _ _ _ Src)as(p& ->).
pose proof(YmF s _ _ _(YmgV s arr _ Arr I)L)as Same;rewrite Cell in Same;injection Same as ->.
change(eval s db_key)with(FLOOKUP(globals s)(strlit "mpt_hash_scratch"))in Args;rewrite Out in Args;injection Args as<-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite(Ya6A:FLOOKUP Yi _=_)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(HC:j<=sharp_steps row_width)by(refine(YmgT entry p n(ValWord out)M _ _ _ Short _ _ _ Call _ J);[reflexivity|reflexivity|reflexivity|discriminate]).
destruct(evaluate_invariants _ _ _ _ Hash)as(Dm&_&Be&_).
assert(HashOwned:YckL mid tab keys nodes order cap rows(YckS arr total)).
{ apply(YckQ s mid tab keys nodes order cap rows _ Index ltac:(lia)Dm Be).
intros x Above;exact(YbnK s mid db_src db_len db_key st pad out n x(proj1 M)St Pad Out L As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash). }
pose proof(f_equal(@locals 64 F)Eq)as LocalsSame;change(locals mid=locals s)in LocalsSame.
assert(Heap:Yn mid hp).
{ unfold Yn;rewrite(YbN(strlit "heap_ptr")_(YbK(strlit "heap_ptr")6)YbnS eq_refl s mid _(proj1 M)Hash);exact Hp. }
pose proof(YI _ _ _ _ Hash M)as Mm.
destruct(YBE _ _ _ _ _ Put C)as(ws&body&ls&sh&rw&y&h&Args&Look&Set32&H&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval mid(Var Local(strlit "t")))with(FLOOKUP(locals mid)(strlit "t"))in Args.
rewrite LocalsSame,T in Args.
destruct(eval mid db_key)as[kv|];[|discriminate Args];destruct(eval mid YbnR)as[ov|]eqn:Ov;[|discriminate Args].
assert(RowValue:eval mid YbnR=Some(ValWord(Ym7 arr(n2w rows))))by(apply YuZ;unfold Ya;rewrite LocalsSame;assumption).
rewrite Ov in RowValue;injection RowValue as ->;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mm),(proj1(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Set32 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(HS:h<=YmgQ).
{ refine(YmgS en y tab hp keys nodes order cap rows total _ rw h _ Row Room Cap Mm _ _ Heap Before End Set32 H).
- apply(YbnJ mid en tab keys nodes order cap rows(proj1 HashOwned));reflexivity.
- reflexivity.
- reflexivity. }
assert(HD:d<=YE YbnT).
{ rewrite YaR in D;cbn[YbnT work_layer]in D;injection D as<-;apply N.le_refl. }
change YmgW with(1+(YE YbnS+sharp_steps row_width)+(1+(YE db_set+YmgQ)+YE YbnT)).
change(YE(panLang.Call(Some(None,None))(strlit "keccak256")[db_src;db_len;db_key]))with(YE YbnS).
change(YE(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");db_key;YbnR]))with(YE db_set).
lia.
Qed.
End QemV.
Module QemW.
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
Import Qe7 QT QN QdL QdKN QJ QaM.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ QcM Qfb Qdp7.
  Definition rounding(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=Ylc3/\w2n n<=2^w2n d/\2^w2n d<=1+2*w2n n|_,_=>False end.
Theorem YmgY F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 rounding).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Ylc1 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,Ylc3 in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(YeY(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28/\2^w2n d<=1+2*w2n n/\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(2^0)with 1;unfold after;lia].
- intros l w1 a(d& -> &Ld&Size&La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(Ylc4(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+apply YsW in G1;cbn[word_cmp]in G1;rewrite Ypa in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YRn by(unfold wrap;lia);rewrite N.pow_add_r;change(2^1)with 2;unfold after;lia].
+apply Yyi in G1;cbn[word_cmp]in G1;rewrite Ypa in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold rounding,Ylc3;repeat split;assumption].
Qed.
Theorem YmgZ F:@spec_ok F(strlit "ceil_log2") (held modest 1000 rounding).
Proof. exact(Ylbx F _ _ _ _ _ _ _ Ylc1 ltac:(vm_compute;reflexivity) (YmgY F)). Qed.
End QemW.
Module QemX.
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
Import Qe7 QT QN QdL QdKN QJ QaM.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM QdJk Qfb Qdp7.
Import QemW Qdp8.
  Definition per_tree m:N:=59500000000+28000*m.
Definition Ymga m(vs:list(panSem.v 64)):=YlcG vs/\ match vs with[_;panSem.Val(Word n);_;_]=>w2n n<=m|_=>False end.
Definition Ymgb:specs:=[(strlit "ceil_log2",held modest 1000 rounding);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True)); (strlit "alloc",Ylby);(strlit "memcpy",guarded QBz.fits copy_price YkQk);(strlit "memzero",guarded QBz.fits YZu(fun _ _=>True));(strlit "sha256_pair",Yfg YlcB);(strlit "heap_release",Yfg 5)].
Lemma Ymgc F:@specs_ok F Ymgb.
Proof.
unfold Ymgb;repeat(apply specs_cons;[|]);[exact(YmgZ F)|exact(Ylc9 F)|exact(YlcA F)|exact(Ylbz F)|exact(YkQn F)|exact(YkQo F)|exact(pair_flat F)|exact(YlcD F)|exact specs_nil].
Qed.
Lemma Ymgd(n d s:word 64)a b:rounding[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28/\w2n n<=w2n s/\1<=w2n s<=92274688/\w2n s<=1+2*w2n n/\w2n(n*n2w 32)%w=32*w2n n/\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld&Ln&Bound)Sh Sp;unfold Ylc3 in Ld;pose proof(Ylc4(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite YlcI in Sp by exact Up;pose proof(Ylc0 b);pose proof(Ylc0 a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite<-V in Ln,Bound;change(2^28)with 268435456 in*.
split;[exact Ld|split;[exact Ln|split;[lia|split;[exact Bound|split]]]].
- apply YlcI;change(2^28)with 268435456;lia.
- rewrite YlcI;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac fit_sizes:=match goal with L:rounding[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(Ymgd n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Bound& ?Vn& ?Vr)end.
Theorem small_tree_heaped F m:@spec_ok F(strlit "merkleize") (heaped(Ymga m) (per_tree m) (fun _ _=>True)).
Proof.
apply(body_ok F Ymgb 40 _ _ _ _ _(Ymgc F)YlcF eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as((Gn&Gl) &Len).
unfold guestFn_merkleize;open_step;unfold Ymgb;twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
all:try solve[apply Hr;[unfold after,per_tree in*;lia|exact Logic.I]].
all:fit_sizes.
all:try solve[unfold QBz.fits,YkQj;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YeY(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gc].
- apply YsW in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(YlcJ _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(YeY(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply YsW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YRn by(unfold wrap;lia);unfold after;lia].
+apply Yyi in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=59426014000+28000*m)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YeY(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=59426014100+28000*m+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply YsW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YRn by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,per_tree in*;lia].
all:apply Hr;[unfold after,per_tree in*;lia|exact Logic.I].
Qed.
Theorem small_tree_held F m:@spec_ok F(strlit "merkleize") (held(Ymga m) (per_tree m) (fun _ _=>True)).
Proof. exact(Ylbx F _ _ _ _ _ _ _ YlcF ltac:(vm_compute;reflexivity) (small_tree_heaped F m)). Qed.
Definition row_n(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n);_;_]=>w2n n|_=>0 end.
Definition row_spec:spec:=fun vs=>held YlcG(per_tree(row_n vs)) (fun _ _=>True)vs.
Lemma row_sound F:@spec_ok F(strlit "merkleize")row_spec.
Proof.
intros ps b sh D s w vs kx kr M W L Sh(G&H&X&R).
apply(small_tree_held F(row_n vs)ps b sh D s w vs kx kr M W L Sh).
split;[split;[exact G|]|exact(conj H(conj X R))].
destruct vs as[|p[|[[n]|?|? ?] [|[[l]|?|? ?] [|o[|? ?]]]]];try contradiction;apply N.le_refl.
Qed.
End QemX.
Module QemY.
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
Import Qe7 QT QN QdL QaZ QdKN QJ QaM.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM QdJk Qfb Qdp7 Qdp8.
  Import Qdp9 QemX.
  Definition progress_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",Ylby);(strlit "merkleize",QemX.row_spec); (strlit "memcpy",guarded QBz.fits copy_price YkQk);(strlit "memzero",guarded QBz.fits YZu(fun _ _=>True));(strlit "sha256_pair",Yfg YlcB);(strlit "heap_release",Yfg 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(YlcA F)|exact(Ylbz F)|exact(row_sound F)|exact(YkQn F)|exact(YkQo F)|exact(pair_flat F)|exact(YlcD F)|exact specs_nil].
Qed.
Definition progress_fee:N:=3490000000000.
  Definition rounds_at(n:word 64) (base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\YkZQ w/\a<=h+60000000000*k+28000*w2n off/\a<=h+60000000000*k+28000*w2n n.
Theorem progress_heaped F:@spec_ok F(strlit "merkleize_progressive") (heaped YlcQ progress_fee(fun _ _=>True)).
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _(progress_table_ok F)YlcR eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold YlcQ,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YeY(rounds_at n base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ao&Ak);reduce;split;[apply Hx;unfold after,progress_fee in*;lia|split;intro Gc].
- apply YsW in Gc;cbn[word_cmp]in Gc;rewrite Ypa in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
unfold QemX.row_spec;twalk;try assumption;unfold YlcG,per_tree in*;cbn[row_n]in*;try match goal with|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) <>n2w 0|- _=>apply YsW in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_lt in H|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) =n2w 0|- _=>apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H|H:word_cmp Lower _ _=true|- _=>cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_lt in H|H:word_cmp Lower _ _=false|- _=>cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H end;try solve[apply Hx;unfold after,progress_fee in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(YlcS _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YRn by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after;lia|shown;fail].
- clear Gc;assert(Ak':a<=3484000006000)by lia;clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(YeY(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=3484000007000+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+apply YsW in Gj;cbn[word_cmp]in Gj;assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,progress_fee in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
all:apply Hr;[unfold after,progress_fee in*;lia|exact Logic.I].
Qed.
End QemY.
Module QemZ.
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
Import Qe7 QT QN QdL QdKN QJ QaM.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM Qfb Qdp7 Qdp8.
  Import Qdp9.
  Lemma Ymge(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->w2n(r*n2w 32-n)%w<=31.
Proof.
intro Sh;unfold wordLang.word_sh in Sh;destruct(andb(negb _)_);[discriminate Sh|];injection Sh as<-.
set(c:=(n+n2w 31)%w). set(q:=word_lsr c 5).
assert(Q:w2n q=w2n c/32)by(unfold q;rewrite w2n_lsr;reflexivity).
set(d:=w2n c mod 32).
assert(L:d<32)by(apply N.mod_lt;discriminate).
assert(E:w2n c=32*w2n q+d)by(rewrite Q;apply N.div_mod;discriminate).
pose proof(w2n_lt c)as B;change(dimword 64)with 18446744073709551616 in B.
assert(A:(q*n2w 32+n2w d)%w=c).
{ rewrite<-(n2w_w2n c)at 1.
unfold word_mul;change(w2n(n2w 32:word 64))with 32;rewrite word_add_n2w.
f_equal;lia. }
replace c with(n+n2w(31-d)+n2w d)%w in A at 1 by(unfold c;rewrite<-WORD_ADD_ASSOC,word_add_n2w;replace(31-d+d)with 31 by lia;reflexivity).
apply(f_equal(fun x=>(x-n2w d)%w))in A;cbv beta in A;rewrite !WORD_ADD_SUB in A.
rewrite A,WORD_ADD_SUB2,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ymgf F:@spec_ok F(strlit "st_le64") (Yfg 74).
Proof. flat. Qed.
Definition Ymgg:specs:=[(strlit "memzero",guarded QBz.fits YZu(fun _ _=>True));(strlit "st_le64",Yfg 74);(strlit "sha256_pair",Yfg YlcB)].
Lemma Ymgh F:@specs_ok F Ymgg.
Proof. unfold Ymgg;repeat(apply specs_cons;[|]);[exact(YkQo F)|exact(Ymgf F)|exact(pair_flat F)|exact specs_nil]. Qed.
Lemma Ymgi:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ymgj F:@spec_ok F(strlit "mix_in_length") (Yfg 15000).
Proof.
apply(body_ok F Ymgg 20 _ _ _ _ _(Ymgh F)Ymgi eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_mix_in_length;open_step;unfold Ymgg;twalk;brief;unfold YlcB in*;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|exact Logic.I].
Qed.
Definition pack_table:specs:=[(strlit "alloc",Ylby);(strlit "memcpy",Yfg 3825909825638);(strlit "memzero",guarded QBz.fits YZu(fun _ _=>True))].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(Ylbz F)|exact(copy_flat F)|exact(YkQo F)|exact specs_nil]. Qed.
Definition pack_fee:N:=3825909827000.
Lemma clear_pad a(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->YZu[a;panSem.Val(Word(r*n2w 32-n)%w)]<=686.
Proof. intro Sh;exact(YlcK 36 65 _ 31(Ymge _ _ Sh)). Qed.
Theorem pack_heaped F:@spec_ok F(strlit "pack_bytes") (heaped(fun _=>True)pack_fee YlcV).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(pack_table_ok F)YlcW eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r|- _=>pose proof(Ymge n r R)as Width end;try solve[unfold QBz.fits,YkQj;cbn[List.rev List.app];unfold wrap;lia];try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r,H:?k<=YZu[?a;_] |- _=>pose proof(N.le_trans _ _ _ H(clear_pad a n r R));clear H end;try solve[apply Hx;unfold after,pack_fee in*;lia].
all:apply Hr;[unfold after,pack_fee in*;lia|unfold YlcV,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem pack_held F:@spec_ok F(strlit "pack_bytes") (held(fun _=>True)pack_fee YlcV).
Proof. exact(Ylbx F _ _ _ _ _ _ _ YlcW ltac:(vm_compute;reflexivity) (pack_heaped F)). Qed.
  End QemZ.
Module Qema.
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
Import Qe7 QT QN QQ QdL QdKN QJ QaM.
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
Import QT Qb4 QQ QN QbZ Qaz.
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
Import QgV Qaz QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdp5 Qb4 QaR Qe7 Qaz QbZ QT QN QQ QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ QcM QdJk Qfb Qdp7 Qdp8.
  Import Qdp9 QdpA QemY QemZ.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped YlcQ progress_fee(fun _ _=>True));(strlit "mix_in_length",Yfg 15000)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(progress_heaped F)|exact(Ymgj F)|exact specs_nil]. Qed.
Lemma list_lookup:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=3490000016000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem list_heaped F:@spec_ok F(strlit "htr_plist_chunks") (heaped YlcQ list_fee(fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)list_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold YlcQ in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
Definition bytes_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",held(fun _=>True)pack_fee YlcV); (strlit "htr_plist_chunks",heaped YlcQ list_fee(fun _ _=>True));(strlit "heap_release",Yfg 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(YlcA F)|exact(pack_held F)|exact(list_heaped F)|exact(YlcD F)|exact specs_nil]. Qed.
Lemma bytes_lookup:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition bytes_fee:N:=7315909844000.
Theorem bytes_heaped F:@spec_ok F(strlit "htr_pbytes") (heaped(fun _=>True)bytes_fee(fun _ _=>True)).
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _(bytes_table_ok F)bytes_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;unfold pack_fee,list_fee in*;try solve[apply Hx;unfold after,bytes_fee in*;lia].
all:first[apply Hr;[unfold after,bytes_fee in*;lia|exact Logic.I]|idtac].
all:match goal with H:YlcV _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
Definition round_fee:N:=7315909844100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped(fun _=>True)bytes_fee(fun _ _=>True))].
Lemma round_table_ok F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(bytes_heaped F)|exact specs_nil]. Qed.
Lemma round_priced F(s:state 64 F):mapped s ->has_heap s ->Qb4.Ybr s(loop_part Y9k)round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s[]_(round_table_ok F)M(YhsF s)_).
intros w W;pose proof(proj1(YkZS s w W)H)as Hw.
let v:=eval vm_compute in(loop_part Y9k)in change(loop_part Y9k)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold bytes_fee in*;unfold after in*;try lia.
Qed.
End Qema.
Module Qemb.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa96.
Local Opaque Yi evaluate Yh.
Import QcM.
Import panProps.
Import QdL.
Open Scope N_scope.
Import Qdon QdpA QaIk QU QaR QfA QgX Qaa.
Local Opaque evaluate Yi.
  Lemma Ymgk {F} (s t:state 64 F)txs n i r:mapped s ->Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w i)->w2n txs+16*n+32*n<=2952790016 ->i<n ->evaluate(Yc8I Transactions,s)=(r,t)->(r=None \/r=Some panSem.Continue)->n-i<=5242880.
Proof.
intros M T I Room Less Run A.
assert(D:memaddrs s(YmO txs i)).
{ destruct(eval s(panLang.Load One Yc8G))eqn:R.
- cbn[eval]in R;rewrite(Yc8N s txs i T I)in R.
cbn[ValWord mem_load mem_load_f]in R.
destruct(is_wf_shape _ _)in R;try discriminate;destruct(classical_dec _)in R;[assumption|discriminate].
- unfold Yc8I in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body Yc8H QaY.discard extra.OPT_MMAP]in Run.
destruct(eval s(panLang.Load One Yc8F));rewrite ?R in Run;cbn[option.OPTION_BIND]in Run;destruct A as[->| ->];discriminate. }
rewrite(proj2 M)in D;pose proof(proj1(YCD _ D))as Lo.
unfold YmO in Lo;rewrite Yo in Lo by(change(dimword 64)with 18446744073709551616;lia).
unfold sourceBase in Lo;lia.
Qed.
End Qemb.
Module Qemc.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa96 QG.
Local Opaque Yi evaluate Yh.
Import Qc6 QcM.
Import panProps.
Import Qac QdL.
Open Scope N_scope.
Import Qdoo Qdon QdpA QaIk QaIn QU Qdx Qbt Qap QaR QdpB Qema Qemb.
Definition fits {F}(start:state 64 F):=exists head n txs,reached QG.entry_call start Yc8X head/\count n head/\ n<=7864320/\ Ya head(strlit "txs")txs/\w2n txs+16*n+32*n<=2952790016.
Lemma Ymgl {F} (head s:state 64 F)txs:mapped head ->Ya head(strlit "txs")txs ->reached YMl head YMl s ->Ya s(strlit "txs")txs.
Proof.
intros M Seed R.
set(g:=Yc8E "ntx"). set(b:=Yc8I Transactions).
change(reached(While g b)head YMl s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\Ya v(strlit "txs")txs) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &T)|Ex];[|right;exact(YAN _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
pose proof(Yhx(strlit "txs")b 0 eq_refl(dec_clock x)txs T)as C.
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_|- _=>rewrite E in C;destruct K as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in C;exact C end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
Definition fee:=YE YMl+(YE YMl+round_fee)*5242880.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->fits start ->YbY QG.entry_call start YMl fee.
Proof.
intros M Base(head&n&txs&Site&Init&Bound&Txs&Room)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(Ycji head s n(path_mapped _ _ _ _ M Site)Cap Init(YlbS _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc8E "ntx"). set(b:=Yc8I Transactions).
unfold fee;eapply N.le_trans.
- refine(Yn7 YE g b(fun x l=>reached QG.entry_call start YMl x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=N.min 5242880(n-i) /\Ya x(strlit "i")(n2w i))round_fee _(N.min 5242880(n-j))s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(round_priced F(dec_clock x) (path_mapped _ _ _ _ M Here) (YlbQ start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<N.min 5242880(n-i) /\reached QG.entry_call start YMl y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=N.min 5242880(n-j) /\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
pose proof(Ymgl head x txs(path_mapped _ _ _ _ M Site)Txs(YlbS _ _ _(proj1 M)Site Here))as T.
pose proof(Ymgk(dec_clock x)y txs n i z(path_mapped _ _ _ _ M Here)T Ix Room D Step Active)as Space.
exists(N.min 5242880(n-(i+1)));split;[lia|split].
- change YMl with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc8K x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End Qemc.
Module Qemd.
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
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl.
  Definition Ymgm(n:N) (o:N ->N):=(forall j,j<n ->o j<=o(j+1)) /\o n<=2^32.
Definition sliced(mem:word 64->word_lab 64)txs(o:N ->N)n:=forall j,j<n ->mem(YmO txs j)=panSem.Word(n2w(o(j+1)-o j)).
Definition Ymgn(mem:word 64->word_lab 64)txs n:=exists o,Ymgm n o/\sliced mem txs o n.
Lemma Ymgo n o j k:Ymgm n o ->j<=k ->k<=n ->o j<=o k.
Proof.
intros(Up&_)A B;revert B;induction k as[|k IH]using N.peano_ind;intro B;[replace j with 0 by lia;lia|].
destruct(N.eq_dec j(N.succ k))as[->|Ne];[lia|].
specialize(IH ltac:(lia)ltac:(lia));specialize(Up k ltac:(lia));rewrite<-N.add_1_r;lia.
Qed.
Lemma Ymgp mem txs n:Ymgn mem txs n ->Yc8M mem txs n.
Proof.
intros(o&St&Cells)j J;exists(o(j+1)-o j);split;[|exact(Cells j J)].
pose proof(Ymgo n o(j+1)n St ltac:(lia)ltac:(lia));pose proof(proj2 St);lia.
Qed.
Lemma Ymgq mem mem' txs n:Ymgn mem txs n ->(forall j,j<n ->mem'(YmO txs j)=mem(YmO txs j)) ->Ymgn mem' txs n.
Proof. intros(o&St&Cells)K;exists o;split;[exact St|intros j J;rewrite K by exact J;exact(Cells j J)]. Qed.
End Qemd.
Module Qeme.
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
Import Qe7 QT QN QdL QdKN QJ QaM.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM QdJk Qfb Qdp7.
Import QemW Qdp8 QemX.
  Definition per_tree m:N:=450000+29000*m.
Lemma Ymgr a b(x:word 64):copy_price[a;b;panSem.Val(Word x)]<=38+96*(w2n x/8+7).
Proof. exact(YlcK 38 96 _ _(N.le_refl _)). Qed.
Lemma Ymgs a(x:word 64):YZu[a;panSem.Val(Word x)]<=36+65*(w2n x/8+7).
Proof. exact(YlcK 36 65 _ _(N.le_refl _)). Qed.
Ltac lines:=repeat match goal with|H:?k<=copy_price[?a;?b;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(Ymgr a b x));clear H|H:?k<=YZu[?a;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(Ymgs a x));clear H end.
Ltac fit_sizes:=match goal with L:rounding[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(Ymgd n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Bound& ?Vn& ?Vr)end.
Theorem small_tree_heaped F m:@spec_ok F(strlit "merkleize") (heaped(Ymga m) (per_tree m) (fun _ _=>True)).
Proof.
apply(body_ok F Ymgb 40 _ _ _ _ _(Ymgc F)YlcF eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as((Gn&Gl) &Len).
unfold guestFn_merkleize;open_step;unfold Ymgb;twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
all:try solve[apply Hr;[unfold after,per_tree in*;lia|exact Logic.I]].
all:fit_sizes.
all:try solve[unfold QBz.fits,YkQj;cbn[List.rev List.app];unfold wrap;lia].
all:lines.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YeY(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=5000+700*m+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gc].
- apply YsW in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(YlcJ _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(YeY(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply YsW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YRn by(unfold wrap;lia);unfold after;lia].
+apply Yyi in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=19000+28700*m)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YeY(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=19100+28700*m+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply YsW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YRn by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,per_tree in*;lia].
all:apply Hr;[unfold after,per_tree in*;lia|exact Logic.I].
Qed.
Theorem small_tree_held F m:@spec_ok F(strlit "merkleize") (held(Ymga m) (per_tree m) (fun _ _=>True)).
Proof. exact(Ylbx F _ _ _ _ _ _ _ YlcF ltac:(vm_compute;reflexivity) (small_tree_heaped F m)). Qed.
Definition row_spec:spec:=fun vs=>held YlcG(per_tree(row_n vs)) (fun _ _=>True)vs.
Lemma row_sound F:@spec_ok F(strlit "merkleize")row_spec.
Proof.
intros ps b sh D s w vs kx kr M W L Sh(G&H&X&R).
apply(small_tree_held F(row_n vs)ps b sh D s w vs kx kr M W L Sh).
split;[split;[exact G|]|exact(conj H(conj X R))].
destruct vs as[|p[|[[n]|?|? ?] [|[[l]|?|? ?] [|o[|? ?]]]]];try contradiction;apply N.le_refl.
Qed.
End Qeme.
Module Qemf.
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
Import Qe7 QT QN QdL QaZ QdKN QJ QaM.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM QdJk Qfb Qdp7 Qdp8.
  Import Qdp9 QemX Qeme.
  Definition progress_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",Ylby);(strlit "merkleize",Qeme.row_spec); (strlit "memcpy",guarded QBz.fits copy_price YkQk);(strlit "memzero",guarded QBz.fits YZu(fun _ _=>True));(strlit "sha256_pair",Yfg YlcB);(strlit "heap_release",Yfg 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(YlcA F)|exact(Ylbz F)|exact(Qeme.row_sound F)|exact(YkQn F)|exact(YkQo F)|exact(pair_flat F)|exact(YlcD F)|exact specs_nil].
Qed.
Definition progress_fee(n:N):N:=8000000+29000*n.
Definition Ymgt(vs:list(panSem.v 64)):N:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n|_=>0 end.
Definition Ymgu:spec:=fun vs=>heaped YlcQ(progress_fee(Ymgt vs)) (fun _ _=>True)vs.
  Definition rounds_at(n:word 64) (base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\YkZQ w/\a<=h+500000*k+29000*w2n off/\a<=h+500000*k+29000*w2n n.
Theorem progress_heaped F:@spec_ok F(strlit "merkleize_progressive")Ymgu.
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _(progress_table_ok F)YlcR eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold YlcQ,few in G;cbn[Ymgt]in Hx,Hr.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YeY(rounds_at n base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ao&Ak);reduce;split;[apply Hx;unfold after,progress_fee in*;lia|split;intro Gc].
- apply YsW in Gc;cbn[word_cmp]in Gc;rewrite Ypa in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
unfold Qeme.row_spec;twalk;try assumption;unfold YlcG,per_tree in*;cbn[row_n]in*;try match goal with|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) <>n2w 0|- _=>apply YsW in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_lt in H|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) =n2w 0|- _=>apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H|H:word_cmp Lower _ _=true|- _=>cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_lt in H|H:word_cmp Lower _ _=false|- _=>cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H end;try solve[apply Hx;unfold after,progress_fee in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(YlcS _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YRn by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after;lia|shown;fail].
- clear Gc;assert(Ak':a<=7505000+29000*w2n n)by lia;clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(YeY(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=7506000+29000*w2n n+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+apply YsW in Gj;cbn[word_cmp]in Gj;assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,progress_fee in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
all:apply Hr;[unfold after,progress_fee in*;lia|exact Logic.I].
Qed.
End Qemf.
Module Qemg.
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
Import Qe7 QT QN QdL QdKN QJ QaM.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdp5 QaR Qe7 QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM Qfb Qdp7 Qdp8.
  Import Qdp9.
Import QemZ Qema Qeme Qemf.
Definition pack_table:specs:=[(strlit "alloc",Ylby);(strlit "memcpy",guarded QBz.fits copy_price YkQk);(strlit "memzero",guarded QBz.fits YZu(fun _ _=>True))].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(Ylbz F)|exact(YkQn F)|exact(YkQo F)|exact specs_nil]. Qed.
Definition pack_fee(n:N):N:=3000+12*n.
Definition Ymgv(vs:list(panSem.v 64)):N:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n|_=>0 end.
Definition Ymgw(vs:list(panSem.v 64)):Prop:=Ymgv vs<=2^32.
Definition Ymgx(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few/\32*w2n c<=Ymgv vs+31|_=>False end.
Definition Ymgy:spec:=fun vs=>heaped Ymgw(pack_fee(Ymgv vs))Ymgx vs.
Definition Ymgz:spec:=fun vs=>held Ymgw(pack_fee(Ymgv vs))Ymgx vs.
Lemma Ymh0(n r:word 64):w2n n<=2^32 ->wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->32*w2n r<=w2n n+31.
Proof.
intros B Sh;change(2^32)with 4294967296 in B;unfold wordLang.word_sh in Sh;destruct(andb(negb _)_);[discriminate Sh|];injection Sh as<-.
rewrite w2n_lsr,YRn by(change(w2n(n2w 31:word 64))with 31;unfold wrap;lia);change(w2n(n2w 31:word 64))with 31;change(2^5)with 32.
apply N.Div0.mul_div_le.
Qed.
Lemma clear_pad a(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->YZu[a;panSem.Val(Word(r*n2w 32-n)%w)]<=686.
Proof. intro Sh;exact(YlcK 36 65 _ 31(Ymge _ _ Sh)). Qed.
Theorem pack_heaped F:@spec_ok F(strlit "pack_bytes")Ymgy.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(pack_table_ok F)YlcW eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;unfold Ymgw in G;cbn[Ymgv]in*;pose proof G as G';change(2^32)with 4294967296 in G'.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r|- _=>pose proof(Ymge n r R)as Width;pose proof(Ymh0 n r G R)as Count end;try solve[unfold QBz.fits,YkQj;cbn[List.rev List.app];unfold wrap;lia];try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r,H:?k<=YZu[?a;_] |- _=>pose proof(N.le_trans _ _ _ H(clear_pad a n r R));clear H end;lines;try solve[apply Hx;unfold after,pack_fee in*;lia].
all:apply Hr;[unfold after,pack_fee in*;lia|unfold Ymgx,ValWord;split;[eapply chunk_count;eassumption|exact Count]].
Qed.
Theorem pack_held F:@spec_ok F(strlit "pack_bytes")Ymgz.
Proof.
intros ps b sh D s w vs kx kr M W L Sh H.
refine(Ylbx F _ _ _ _ _ _ _ YlcW ltac:(vm_compute;reflexivity)_ ps b sh D s w vs kx kr M W L Sh(_:held(fun x=>x=vs) (pack_fee(Ymgv vs))Ymgx vs w kx kr)).
- intros ps' b' sh' D' s' w' vs' kx' kr' M' W' L' Sh' (-> &H').
destruct H as(G&_);exact(pack_heaped F ps' b' sh' D' s' w' vs kx' kr' M' W' L' Sh' (conj G H')).
- destruct H as(_&H);exact(conj eq_refl H).
Qed.
  Definition list_table:specs:=[(strlit "merkleize_progressive",Ymgu);(strlit "mix_in_length",Yfg 15000)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(Qemf.progress_heaped F)|exact(Ymgj F)|exact specs_nil]. Qed.
Definition list_fee(n:N):N:=8050000+29000*n.
Definition Ymh1:spec:=fun vs=>heaped YlcQ(list_fee(Ymgt vs)) (fun _ _=>True)vs.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped,Ymgu,Ymh1,Ymgz;cbn[Ymgt Ymgv]].
Theorem list_heaped F:@spec_ok F(strlit "htr_plist_chunks")Ymh1.
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)list_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold YlcQ in G;cbn[Ymgt]in Hx,Hr.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
Definition bytes_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",Ymgz); (strlit "htr_plist_chunks",Ymh1);(strlit "heap_release",Yfg 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(YlcA F)|exact(pack_held F)|exact(list_heaped F)|exact(YlcD F)|exact specs_nil]. Qed.
Definition bytes_fee(n:N):N:=8200000+1000*n.
Definition Ymh2:spec:=fun vs=>heaped Ymgw(bytes_fee(Ymgv vs)) (fun _ _=>True)vs.
Theorem bytes_heaped F:@spec_ok F(strlit "htr_pbytes")Ymh2.
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _(bytes_table_ok F)bytes_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;cbn[Ymgv]in Hx,Hr.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;try match goal with H:Ymgx _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;destruct H as(Few&Count);cbn[Ymgv]in Count end;unfold list_fee in*;try match goal with C:32*w2n ?c<=_,H:?k<=8050000+29000*_|- _=>change(k<=8050000+29000*w2n c)in H end;unfold pack_fee in*;try solve[apply Hx;unfold after,bytes_fee in*;lia];try exact Few.
all:try solve[apply Hr;[unfold after,bytes_fee in*;lia|exact Logic.I]].
all:shown;fail.
Qed.
End Qemg.
Module Qemh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX QZ Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qh7.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaS Qac QaP QaY QaZ Qaa QU QbB.
Import asm.
Import QwZ Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Qdx Q1Z Q09 QdO Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm Qdx QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE Qap Qaz QaIk QaID QgX.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa96 QG.
Local Opaque Yi evaluate Yh.
Import Qb4 Qaz Qc6 QcM.
Import panProps.
Import QY Qac QdL.
Open Scope N_scope.
Import Qdoo Qdon QdpA QaIk QaIn QU Qdx Qap QaR QdpB Qema Qemb QbZ Qaz QlO Qbf Qemc QaIl Qemd Qemg Qdp7 Qtv QqJ QhP QdX QdJk.
Local Opaque Yi evaluate.
    Lemma budget_loop {F} g body(inv:state 64 F ->N ->Prop)c: (forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->exists p,p<=n/\(forall k,source_work YE body(dec_clock s)=Some k ->YE(While g body)+k<=p) /\ match r with None|Some panSem.Continue=>exists m,p+m<=n/\inv u m|_=>True end) ->YE(While g body)=c ->forall s n r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YE(While g body)s=Some k ->k<=c+n.
Proof.
intros Step C s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->n r t I E good k W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:T;[injection W as<-;lia|apply N.eqb_neq in T].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as(p&Pn&Pay&Next).
destruct(YaB YE body(dec_clock s))as[j J];specialize(Pay _ J).
rewrite<-YaR,J in W;pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[injection W as<-;lia].
all:destruct Next as(m&Room&In);destruct(YaB YE(While g body)u)as[h H];pose proof(IH(clock u)ltac:(lia)u eq_refl m _ _ In E good _ H);rewrite H in W;injection W as<-;lia.
Qed.
Definition round_flat:N:=8201000.
Lemma Ymh3 {F}(s:state 64 F)txs j l:mapped s ->has_heap s ->Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w j) ->memory s(YmO txs j)=panSem.Word(n2w l) ->l<=2^32 ->Qb4.Ybr s(Yc8H Transactions)(YE(Yc8H Transactions)+bytes_fee l).
Proof.
intros M H T I Cell Cap;unfold Yc8H,discard;apply YaXC;intros vs p ls sh A L.
cbn[extra.OPT_MMAP]in A;destruct(eval s(panLang.Load One Yc8F))as[v|],(eval s(panLang.Load One Yc8G))as[val|]eqn:Read,(eval s Yc6C)as[o|];try discriminate A.
injection A as<-;destruct(Yg4 _ _ _ Read)as(w& ->).
pose proof(YmF _ _ _ _(Yc8N s txs j T I)Read)as V;rewrite Cell in V;injection V as<-.
assert(D:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
destruct v as[[a]|?|? ?];try solve[inversion Sh as[|? ? ? ? Q3 _];cbn in Q3;discriminate Q3];destruct o as[[b]|?|? ?];try solve[inversion Sh as[|? ? ? ? _ Q1];inversion Q1 as[|? ? ? ? _ Q2];inversion Q2 as[|? ? ? ? Q3 _];cbn in Q3;discriminate Q3].
assert(Vl:w2n(n2w l:word 64)=l)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia);reflexivity).
intros r t k E Nt K;pose proof(YEl F s)as W.
pose proof(bytes_heaped F _ _ _ D(set_locals _(dec_clock s))_[panSem.Val(Word a);panSem.Val(Word(n2w l));panSem.Val(Word b)] (fun k=>k<=bytes_fee l)(fun _ _ k=>k<=bytes_fee l)M W eq_refl eq_refl ltac:(unfold Ymh2,heaped,Ymgw;cbn[Ymgv];rewrite Vl;split;[exact Cap|split;[exact(proj1(YkZS _ _ W)H)|split;[auto|auto]]])r t k E Nt K)as Q.
destruct r as[[]|];try exact Q;destruct Q as(? &_&Q);exact Q.
Qed.
Lemma Ymh4 {F}(s:state 64 F)txs j l:mapped s ->has_heap s ->Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w j) ->memory s(YmO txs j)=panSem.Word(n2w l) ->l<=2^32 ->Qb4.Ybr s(Yc8I Transactions)(round_flat+1000*l).
Proof.
intros M H T I Cell Cap r t k E Nt K.
pose proof(YGr(Yc8H Transactions)Yc6F _ 4 s M(Ymh3 s txs j l M H T I Cell Cap) (@Yeg F Yta Yvz Yc6F 4 ltac:(vm_compute;reflexivity))r t k E Nt K)as Q.
change(YE(Yc8H Transactions))with(ltac:(let v:=eval vm_compute in(YE(Yc8H Transactions))in exact v))in Q.
unfold bytes_fee,round_flat in*;lia.
Qed.
Section Rows.
Context {F:Type} (head:state 64 F) (n:N) (txs roots scratch:word 64) (o:N ->N).
Let g:=Yc8E "ntx".
Let b:=Yc8I Transactions.
Hypothesis Mh:mapped head.
Hypothesis Cap:n<=2^32.
Hypothesis Floor:YaK(w2n roots)(globals head).
Hypothesis Sc:FLOOKUP(globals head)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Hypothesis Safe:w2n scratch+32<=dimword 64.
Hypothesis Low:0<n ->w2n scratch+32<=w2n txs.
Hypothesis Gap:w2n txs+16*n<=w2n roots.
Hypothesis Room:w2n roots+32*n<=2952790016.
Hypothesis St:Ymgm n o.
Definition row(x:state 64 F)j:=Ya x(strlit "txs")txs/\Ya x(strlit "roots")roots/\Ya x(strlit "ntx")(n2w n) /\ j<=n/\Ya x(strlit "i")(n2w j) /\sliced(memory x)txs o n.
Lemma row_floor st:reached(While g b)head(Yc8H Transactions)st ->YaK(w2n roots)(globals st) /\ FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Proof.
intro Path;change(reached(Yc8J Transactions)head(Yc8H Transactions)st)in Path;set(loop:=Yc8J Transactions)in Path;split.
- refine(YnQ loop head _(proj1 Mh)_ Yc89 payload_dynamic_writers eq_refl eq_refl Floor _ st Path eq_refl).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)loop head q y(proj1 Mh)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
- destruct length_path_checks as(_&Entries&_);rewrite(proj2(Yai _ _ Entries loop head _ _(proj1 Mh)eq_refl Path));exact Sc.
Qed.
Lemma Ymh5 x j w z y:reached(While g b)head(While g b)x ->row x j ->eval x g=Some(ValWord w) ->w<>n2w 0 ->0<clock x ->evaluate(b,dec_clock x)=(z,y) ->(z=None \/z=Some panSem.Continue) ->j<n/\row y(j+1).
Proof.
intros Site(T&R&Nw&Le&I&Cells)G V L Step Active.
destruct(next_count x y n j w z Cap Le Nw I G V Step Active)as(Less&N1&I1).
assert(z=None)as ->.
{ destruct Active as[->|E];[reflexivity|exfalso;pose proof(YfF b eq_refl _ _ _ Step)as Q;rewrite E in Q;exact Q]. }
assert(D:2952790016<dimword 64)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Step)as(u&Call&Inc).
assert(Here:reached(While g b)head(Yc8H Transactions)(dec_clock x))by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g b x w G V ltac:(lia))]|apply seq_left_run]).
destruct(row_floor _ Here)as((hp&H&Lo&Hi) &Key).
assert(Sizes:Yc8M(memory(dec_clock x))txs n)by(apply Ymgp;exists o;split;[exact St|exact Cells]).
pose proof(Yc8P Transactions(dec_clock x)u roots hp scratch j n(path_mapped _ _ _ _ Mh Here)H Hi Lo R I Less ltac:(lia)Key Safe(fun _=>ex_intro _ txs(conj T Sizes))Call)as Frame.
destruct(YcZ _ _ _ _ Inc)as(v&_&Z).
pose proof(Yhx(strlit "roots")b 0 eq_refl(dec_clock x)roots R)as Kr.
pose proof(Yhx(strlit "txs")b 0 eq_refl(dec_clock x)txs T)as Kt.
rewrite Step,(proj1 WORD_ADD_0)in Kr,Kt.
split;[exact Less|]. split;[exact Kt|]. split;[exact Kr|]. split;[exact N1|]. split;[lia|]. split;[exact I1|].
intros k K;rewrite Z;change(memory u(YmO txs k)=panSem.Word(n2w(o(k+1)-o k))).
specialize(Low ltac:(lia)).
assert(A:w2n(YmO txs k)=w2n txs+(16*k+8))by(unfold YmO;apply Yo;lia).
rewrite(Frame(YmO txs k)ltac:(lia)ltac:(right;lia));exact(Cells k K).
Qed.
Lemma Ymh6 x:(exists j,row head j) ->reached(While g b)head(While g b)x ->exists j,row x j.
Proof.
intros Seed R.
assert(A:forall q v,reached(While g b)head q v ->(q=While g b/\exists j,row v j) \/no_hash q=true).
{ intros q v P;induction P as[|p y q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ Mh P)as My.
destruct IH as[(-> &j&Here)|Ex];[|right;exact(YAN _ _ hash_exclusions _ _ _ _(proj1 My)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_,G:eval _ g=Some(ValWord ?w),V:?w<>_|- _=>exists(j+1);exact(proj2(Ymh5 _ _ _ _ _ P Here G V ltac:(lia)E K))end. }
destruct(A _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
End Rows.
Definition spanned {F}(start:state 64 F):=exists head n txs roots scratch,reached QG.entry_call start Yc8X head/\count n head/\n<=7864320/\ Ya head(strlit "txs")txs/\Ya head(strlit "roots")roots/\YaK(w2n roots)(globals head) /\ FLOOKUP(globals head)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=dimword 64/\(0<n ->w2n scratch+32<=w2n txs) /\ w2n txs+16*n<=w2n roots/\w2n roots+32*n<=2952790016/\Ymgn(memory head)txs n.
Definition fee:N:=47300000000000.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->spanned start ->YbY QG.entry_call start YMl fee.
Proof.
intros M Base(head&n&txs&roots&scratch&Site&Init&Bound&Txs&Roots&Floor&Sc&Safe&Low&Gap&Room&o&St&Cells)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
set(g:=Yc8E "ntx"). set(b:=Yc8I Transactions).
pose proof(YlbS _ _ _(proj1 M)Site At)as Path;change(reached(While g b)head(While g b)s)in Path.
assert(Back:forall x,reached(While g b)head(While g b)x ->reached QG.entry_call start YMl x).
{ intros x P;refine(reached_trans _ _ _ _ _ _ Site _);eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact P]. }
assert(Seed:exists j,row n txs roots o head j)by(destruct Init as(Nw&j&Le&I);exists j;exact(conj Txs(conj Roots(conj Nw(conj Le(conj I Cells)))))).
destruct(Ymh6 head n txs roots scratch o Mh Cap Floor Sc Safe Low Gap Room St s Seed Path)as(j0&Row0).
set(A:=round_flat+10).
pose(rest:=fun j=>N.min 5242880(n-j)*A+1000*(o n-o j)).
assert(Q:k<=YE(While g b)+rest j0).
{ refine(budget_loop g b(fun x m=>reached(While g b)head(While g b)x/\exists j,row n txs roots o x j/\m=rest j)_ _ eq_refl s(rest j0)r t(conj Path(ex_intro _ j0(conj Row0 eq_refl)))Run Good k W).
intros x m w z y(Here&j&Rx& ->)G V L Step NT;pose proof Rx as(T&R&Nw&Le&I&Cx).
pose proof(Yc8K x _ j n w Le Cap I Nw G V)as Less.
pose proof(Ymgo n o j(j+1)St ltac:(lia)ltac:(lia))as O1;pose proof(Ymgo n o(j+1)n St ltac:(lia)ltac:(lia))as O2;pose proof(proj2 St)as Top.
exists(A+1000*(o(j+1)-o j)).
split;[unfold rest;assert(1<=N.min 5242880(n-j))by lia;nia|split].
- intros h H;pose proof(Ymh4(dec_clock x)txs j(o(j+1)-o j)(path_mapped _ _ _ _ Mh Here)(YlbQ start x M Base(Back x Here))T I(Cx j Less)ltac:(lia)z y h Step NT H)as C.
change(YE(While g b))with(ltac:(let v:=eval vm_compute in(YE(Yc8J Transactions))in exact v));unfold A;lia.
- assert(Again:z=None \/z=Some panSem.Continue ->exists m,A+1000*(o(j+1)-o j)+m<=rest j/\reached(While g b)head(While g b)y/\exists j',row n txs roots o y j' /\m=rest j').
{ intro Active;destruct(Ymh5 head n txs roots scratch o Mh Cap Floor Sc Safe Low Gap Room St x j w z y Here Rx G V L Step Active)as(_&Ry).
pose proof(Ymgk(dec_clock x)y txs n j z(path_mapped _ _ _ _ Mh Here)T I ltac:(lia)Less Step Active)as Space.
exists(rest(j+1));split;[unfold rest;rewrite !N.min_r by lia;replace(n-j)with(n-(j+1)+1)by lia;rewrite N.mul_add_distr_r;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia]|exists(j+1);auto]. }
destruct z as[q|];[destruct q|];try exact Logic.I;apply Again;auto. }
refine(N.le_trans _ _ _ Q _);change(YE(While g b))with(ltac:(let v:=eval vm_compute in(YE(Yc8J Transactions))in exact v)).
unfold rest,fee;pose proof(proj2 St)as Top;change(2^32)with 4294967296 in Top.
pose proof(N.mul_le_mono_r _ _ A(N.le_min_l 5242880(n-j0)))as P;unfold A,round_flat in*;lia.
Qed.
End Qemh.
Module Qemi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import extra.
Import Ast.
Import Base Classical.
Import words.
Import asm.
Import Parameters SourceSemantics.
Import QsC QaVe QaEb QnD Qj8 Qa2 QaS QdO Qx4 QdN QT QU QN Qbe Qbf Qa09 QeI QaEZ QcW QQ Qdx QaO Qaz Qaa QdnL QaHV QaHW Qmv Qb4 QxN QbZ Qe7 Qap QaNC Qdpn QdnM QJ Qaj QaEV Qad Qae Qdpo QaVf Qemh QemV.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition short_rows {F}(s:state 64 F)(arr:word 64)(count:N):Prop:=forall i,i<count ->exists n,memory s(Ym7 arr(n2w i)+n2w 8)%w=panSem.Word n/\w2n n<=row_width.
Lemma Ymh7 {F}(s t:state 64 F)(arr:word 64)(top count:N):w2n arr+16*count<=top ->top<dimword 64 ->short_rows s arr count -> (forall a,w2n arr<=w2n a ->w2n a+8<=top ->memory t a=memory s a) ->short_rows t arr count.
Proof.
intros Fits Top Rows Keep i I;destruct(Rows i I)as(n&Cell&Small);exists n;split;[|exact Small].
rewrite Keep;[exact Cell| |];rewrite(proj2(Yzx arr i 8)),Yo by lia;lia.
Qed.
Definition row_loop:prog 64:=While(fst Yzu)(snd Yzu).
Definition loop_step:N:=Eval vm_compute in YE row_loop.
Definition Ymh8:N:=loop_step+QdnK.row_price.
Definition row_fee:N:=loop_step+YmgW.
Lemma Ymh9:YE row_loop=loop_step.
Proof. vm_compute;reflexivity. Qed.
Theorem YmhA {F}(s:state 64 F)tab keys nodes order cap total arr st pad out:mapped s ->YckL s tab keys nodes order cap 0(YckS arr total) ->YaK(w2n order+(cap+1)*8)(globals s) ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->total<dimword 64 ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w total) ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<total ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->w2n arr+16*total<=w2n tab ->2*total+2<=cap ->cap<dimword 64 ->short_rows s arr total ->Ybr s row_loop(loop_step+(Ymh8+total*row_fee)).
Proof.
intros M Index Heap Low An Ao Big Zero N T Arr St Pad Out As Ap Sep KeyFit Fits Room Cap Rows.
set(owns:=YckS arr total)in*.
set(Inv:=fun(z:state 64 F)i=>mapped z/\YckL z tab keys nodes order cap i owns/\ YaK(w2n order+(cap+1)*8)(globals z) /\ Ya z(strlit "i")(n2w i) /\Ya z(strlit "n")(n2w total) /\ Ya z(strlit "t")tab/\Ya z(strlit "slice_arr")arr/\ FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\ FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ short_rows z arr total).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|split]).
intros r t k E Nt W.
refine(budget_loop(fst Yzu)(snd Yzu)(fun z b=>exists i,i<=total/\Inv z i/\b=Ymh8+(total-i)*row_fee)loop_step _ Ymh9 s _ r t _ E Nt k W).
2:{ exists 0;split;[lia|split;[exact Start|rewrite N.sub_0_r;reflexivity]]. }
clear r t k E Nt W;intros z b v r u(i&Li& (Map&Idx&H&Ix&Nn&Tz&Az&Ks&Kp&Ko&Descs) & ->)G NZ Clock R Nt.
assert(Lt:i<total).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G NZ)as(j&n&J&W&Hlt).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in W.
rewrite Ix in J;rewrite Nn in W;injection J as<-;injection W as<-.
rewrite !w2n_n2w,!N.mod_small in Hlt by lia;exact Hlt. }
assert(Split:(total-i)*row_fee=row_fee+(total-(i+1))*row_fee)by(replace(total-i)with(1+(total-(i+1)))by lia;rewrite N.mul_add_distr_r,N.mul_1_l;reflexivity).
change(While(fst Yzu)(snd Yzu))with row_loop;rewrite Ymh9.
destruct r as[r|].
- exists Ymh8;split;[apply N.le_add_r|split].
+intros k K;apply N.add_le_mono_l;exact(QdnK.row_work F(dec_clock z)_ u k Map R Nt K).
+pose proof(YfF(snd Yzu)eq_refl _ _ _ R)as Flow;destruct r;try exact Logic.I;contradiction.
- destruct(Sep ltac:(lia))as(S&P&O).
destruct(Descs i Lt)as(len&Cell&Short).
exists row_fee;split;[rewrite Split,N.add_comm,<-N.add_assoc;apply N.le_add_r|split].
+intros k K;apply N.add_le_mono_l.
exact(YmgX(dec_clock z)u tab keys nodes order cap i total arr st pad out len k Idx Lt Room Cap H Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit Cell Short R K).
+destruct(YckT(dec_clock z)u tab keys nodes order cap i total arr st pad out Idx Lt Room Cap H Low An Ao Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit R)as(Next&HeapMid&Keep).
exists(Ymh8+(total-(i+1))*row_fee);split;[rewrite Split,!N.add_assoc,(N.add_comm row_fee Ymh8);apply N.le_refl|].
exists(i+1);split;[lia|split;[|reflexivity]].
unfold Inv;refine(conj _(conj Next(conj HeapMid(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))).
*exact(YI _ _ _ _ R Map).
*pose proof(Yhx(strlit "i")(snd Yzu)1 eq_refl(dec_clock z)_ Ix)as Step.
rewrite R,word_add_n2w in Step;exact Step.
*pose proof(Yhx(strlit "n")(snd Yzu)0 eq_refl(dec_clock z)_ Nn)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
*pose proof(Yhx(strlit "t")(snd Yzu)0 eq_refl(dec_clock z)_ Tz)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
*pose proof(Yhx(strlit "slice_arr")(snd Yzu)0 eq_refl(dec_clock z)_ Az)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
*rewrite(YbN _ _(YbK(strlit "keccak_st")6)(snd Yzu)eq_refl(dec_clock z)u None(proj1 Map)R);exact Ks.
*rewrite(YbN _ _(YbK(strlit "keccak_pad")6)(snd Yzu)eq_refl(dec_clock z)u None(proj1 Map)R);exact Kp.
*rewrite(YbN _ _(YbK(strlit "mpt_hash_scratch")6)(snd Yzu)eq_refl(dec_clock z)u None(proj1 Map)R);exact Ko.
*apply(Ymh7 z u arr(w2n tab)total Fits(w2n_lt tab)Descs).
intros a A Before;apply Keep;lia.
Qed.
Definition short_loop_price:N:=loop_step+(Ymh8+1048575*row_fee).
Definition YmhB:N:=2+(1+(short_loop_price+2)).
Definition short_price:N:=Eval vm_compute in 2+(1+(Yc33+(YE Ya6E+(163065+YmhB)))).
Print short_price.
Theorem YmhC {F}(s:state 64 F)tab n arr st pad out:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "n")(n2w n) ->n<1073741824 ->Ya s(strlit "slice_arr")arr ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<n ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->w2n arr+16*n<=w2n tab ->short_rows s arr n ->Ybr s(Yh guestFn_nodedb_build)short_price.
Proof.
intros M Hp Range Al Nn Small Arr St Pad Out As Ap Sep KeyFit Fits Rows r t k E Nt W.
change(k<=2+(1+(Yc33+(YE Ya6E+(163065+YmhB))))).
apply(Ypt(strlit "cap")One(panLang.Const(n2w 4)) (Seq YNz Ya6E)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(YxV YNz Ya6E en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@Yc34 F en o u h M).
- intros mid Made;pose proof(YI _ en _ _ Made M)as Mm.
destruct(Ylcy en mid n ltac:(unfold en;apply Yat;[discriminate|exact Nn])ltac:(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Made)as(cap&Cp&Bounds&Pow&Fixed).
pose proof(Ygp(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YNz eq_refl en mid None(proj1 M)Made)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Ptr:Yn mid tab)by(unfold Yn;rewrite G;exact Hp).
assert(ArrM:Ya mid(strlit "slice_arr")arr)by(unfold Ya;rewrite(Ybf(strlit "slice_arr")YNz eq_refl en mid None Made Logic.I);apply Yat;[discriminate|exact Arr]).
set(post:=fun(v:panSem.v 64)(u:state 64 F)=>v=ValWord tab/\n<=1048575/\ (exists keys nodes order,YJs u tab keys nodes order cap 0/\YaK(w2n order+(cap+1)*8)(globals u) /\ sourceBase<=w2n keys/\aligned 3 nodes/\aligned 3 order) /\ (forall a,w2n a+8<=w2n tab ->memory u a=memory mid a) /\ FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out)).
apply(Ylcz _ _ _ _ db_iter _ _ mid post);[exact Mm| |].
+intros ps b sh ls D(vs&Args&Look&_);split.
*intros o u h;exact(Yc39 _ _ _ _ 163065 D eq_refl(set_locals ls(dec_clock mid))o u h Mm).
*intros v u Call;cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst b ls sh.
lazymatch type of Call with evaluate(_,?entry)=_=>set(c:=entry)in*end.
destruct(YcQl c u tab n cap v Mm Ptr Range Al eq_refl eq_refl Bounds Call)as(-> & (keys&nodes&order&Index) &Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Ybd7 c u tab(n2w 32)(n2w cap)(ValWord tab) (proj1 Mm)Ptr(proj2 Range)eq_refl eq_refl ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)as(ks&ns&os&frontier&Ks&Ns&Os&_&An&Ao&Front&_&Space).
rewrite Cap in Space.
assert(Layout:YdQ u tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_&_&L)|(pos&next&_&B&_)];[exact(proj1 L)|lia]. }
destruct Layout as(_&Low&_&_&_&_&_& [_ K] & [_ N0] &_& [_ O0]).
rewrite K in Ks;injection Ks as<-;rewrite N0 in Ns;injection Ns as<-;rewrite O0 in Os;injection Os as<-.
destruct(Ybed c u tab(ValWord tab)Mm Ptr(proj2 Range)Call)as(stop&Pstop&_&Limit).
unfold Yn in Front;rewrite Front in Pstop;injection Pstop as<-.
assert(Gk:forall key,call_global_check key(preserves_key key 6)(Yh guestFn_htab_new)=true ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key Kc;rewrite(YbN key _(YbK key 6)_ Kc c u _(proj1 Mm)Call);change(globals c)with(globals mid);rewrite G;reflexivity. }
split;[reflexivity|split;[exact(Yld0 u tab keys nodes order cap n(proj1 Range) (proj1 Bounds)Index Pow)|]].
split;[exists keys,nodes,order;split;[exact Index|split;[exists frontier;auto|split;[lia|split;assumption]]]|].
split;[intros a A;exact(Old a A)|].
rewrite !Gk by reflexivity;auto.
+intros u val Mu(-> &Bound& (keys&nodes&order&Index&Heap&Low&An&Ao) &Old&Ku&Kp&Ko).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals mid)u)).
change(Qb4.Ybr b db_iter YmhB);intros o z h Run Ok Work.
unfold YmhB;apply(Ypt(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)b z o h _);[|exact Run|exact Ok|exact Work].
intros v Eq;injection Eq as<-;set(c:=set_var(strlit "i")(ValWord(n2w 0))b).
intros fin1 out1 k1;refine(YxV row_loop db_result c _ _ _ _ out1 fin1 k1).
*assert(Tb:Ya c(strlit "t")tab)by(apply Yat;[discriminate|apply YaT]).
assert(Nb:Ya c(strlit "n")(n2w n))by(do 2(apply Yat;[discriminate|]);exact Fixed).
assert(Ab:Ya c(strlit "slice_arr")arr)by(do 2(apply Yat;[discriminate|]);exact ArrM).
assert(RowsC:short_rows c arr n).
{ apply(Ymh7 s c arr(w2n tab)n Fits(w2n_lt tab)Rows);intros a _ Before;change(memory c a)with(memory u a);rewrite(Old a Before),Mem;reflexivity. }
assert(Ic:YckL c tab keys nodes order cap 0(YckS arr n))by(split;[exact Index|left;reflexivity]).
intros o1 u1 h1 R1 N1 W1.
pose proof(YmhA c tab keys nodes order cap n arr st pad out Mu Ic Heap Low An Ao ltac:(change(n<18446744073709551616);lia) (YaT _ _ _)Nb Tb Ab Ku Kp Ko As Ap Sep KeyFit Fits(proj1 Bounds)ltac:(change(cap<18446744073709551616);lia)RowsC o1 u1 h1 R1 N1 W1)as Cost.
refine(N.le_trans _ _ _ Cost _);unfold short_loop_price;do 2 apply N.add_le_mono_l;apply N.mul_le_mono_r,Bound.
*intros u1 Pass;intros o1 t0 h1;apply(@Yeg F Yc36 Yc39 db_result 2 eq_refl u1 o1 t0 h1(YI _ c _ _ Pass Mu)).
Qed.
End Qemi.
Module Qemj.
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
Import QU QhS Qdc QaM QaX QaO Qa3 Qax Qa6 Qad Qam Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN QaD QaS Qa1 Qhz QtJ Qoa Qbe QaA Qh7 Qae.
Import alignment.
Import QdO QfR QaS QaP QaZ QU QwZ QaD Qa6m.
Import Q28 Q09 QdO Qa1 Qgn QaGM.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F Qc7 QaIN QaA QaIS QaI9 QaIk Qgn Q09 QaGL.
Import QaJ0 ProtectedGlobal.
Import ast.
Import QaJ0 QaJ2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YmhD {F}(s t:state 64 F)arr p len first n ret:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(YbyM,s)=(Some(panSem.Return ret),t) ->ret=YRd arr n.
Proof.
intros C A P L Fst Count Small E;rewrite YbyZ in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(QaA.YdA(While YN2 split_row)_ _ _ _(fun st fin r X=>YfF(While YN2 split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaT]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
assert(Ku:forall key w,QaO.framed key(While YN2 split_row)=true ->Ya b key w ->Ya u key w)by(intros key w Good H;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcV _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybm _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[YbyY evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
reflexivity.
Qed.
Theorem YmhE {F}(s t:state 64 F)hp p len first n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(YbyD,s)=(Some(panSem.Return ret),t) ->ret=YRd hp n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yn s arr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yab hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YI _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yab hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
pose proof(YmhD b fin hp p len first n ret C(YaT _ _ _) (K(strlit "p")_ ltac:(discriminate)P) (K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Tail)as Answer.
split;[exact Answer|].
exists(Yab hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@YuO F(strlit "heap_ptr")4)YbyM eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YmhF {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->evaluate(YWl,s)=(Some(panSem.Return ret),t) ->exists n,n<1073741824/\ret=YRd hp n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L E.
destruct(YaE(Yc9M YWl)Yby9 _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YOO s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One YbyA YbyB _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaE(Yc9M YbyB) (Dec(strlit "count")One Yc9N YbyC)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YOO b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaT.
cbn[Yc9N loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaE(Yc9M YbyC)YbyD _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YOO c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(YmhE c fin hp p len first(w2n cnt)ret M H Hi(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaT)Small Alloc).
Qed.
Theorem YmhG {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->evaluate(Yby8,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=YRd arr n/\n<1073741824/\(0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L E;change(evaluate(Seq Ybyc YWl,s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn Ybyc s)in E;change Ybyc with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with|(None,u)=>evaluate(YWl,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(YWl,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(YmhF s t hp p len ret M H Hi P L E)as(n&Small&Answer&Heap).
exists hp,n;auto.
Qed.
End Qemj.
Module Qemk.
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
Import Base.
Import words alignment.
Import Parameters.
Import extra.
Import finite_map alist.
Import alignment.
Import Qdx QsC Qbc Qx4 QN QT QJ QaH QhS QaM QaX QaO QZ Qa3 Qax Qa6 Qad Qbb QQ QbL Qa1 Qhz QtJ Qoa Qbe QaA Qh7 Qae QcW QdO QfR QaS QhC QaP QaZ QU QwZ QaGJ QaJ0 QaN7 QdVa QemV Qemi Qemj.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition scan_seq:prog 64:=match YcQa with Dec _ _ _ p=>p|p=>p end.
Definition scan_loop:prog 64:=match scan_seq with Seq p _=>p|p=>p end.
Definition scan_guard:exp 64:=match scan_loop with While g _=>g|_=>panLang.Const(n2w 0)end.
Definition scan_body:prog 64:=match scan_loop with While _ b=>b|p=>p end.
Definition YmhH:prog 64:=match scan_body with Seq p _=>p|p=>p end.
Definition YmhI:exp 64:=match YmhH with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YmhJ:exp 64:=match YmhI with Cmp _ _ e=>e|e=>e end.
Definition scan_address:exp 64:=match YmhJ with panLang.Load _ e=>e|e=>e end.
Definition YmhK:prog 64:=match YmhH with If _ p _=>p|p=>p end.
Definition YmhL:prog 64:=match scan_body with Seq _ p=>p|p=>p end.
Definition scan_return:prog 64:=match scan_seq with Seq _ p=>p|p=>p end.
Lemma YmhM:YcQa=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq scan_loop scan_return) /\scan_loop=While scan_guard scan_body/\ scan_body=Seq(If(Cmp asm.Lower(Var Local(strlit "maxb"))(panLang.Load One scan_address))YmhK panLang.Skip)YmhL/\ scan_guard=Cmp asm.Less(Var Local(strlit "i"))(RField 1(Var Local(strlit "r"))) /\ YmhK=panLang.Call(Some(None,None))(strlit "ssz_fail")[panLang.Const(n2w 70)].
Proof. repeat split;reflexivity. Qed.
Definition YmhN {F}(s:state 64 F)(arr n:word 64):Prop:=FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord arr;ValWord n]).
Lemma YmhO {F}(s:state 64 F)arr n i:YmhN s arr n ->Ya s(strlit "i")i ->eval s scan_address=Some(ValWord(Ym7 arr i+n2w 8)%w).
Proof.
intros A I;unfold scan_address,YmhJ,YmhI,YmhH,scan_body,scan_loop,scan_seq,YcQa;cbn[Yh guestFn_decode_bytes_list panLang.body].
cbn[eval extra.OPT_MMAP];unfold YmhN,Ya in A,I;rewrite A,I;cbn.
unfold Ym7,YgU;rewrite ?(proj1 WORD_ADD_0),?(proj2 WORD_ADD_0),<-?WORD_ADD_ASSOC,?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YmhP {F}(s t:state 64 F):code s=Yi ->evaluate(YmhK,s)=(None,t) ->False.
Proof.
intros C E;rewrite(proj2(proj2(proj2(proj2 YmhM))))in E.
destruct(YbM _ _ _ _ _ E Logic.I)as(args&body&ls&sh&rv&u&Args&Look&Call&_).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exact(Ybxx _ _ _ Call).
Qed.
Lemma YmhQ {F}(s t:state 64 F)arr n i m:code s=Yi ->YmhN s arr n ->Ya s(strlit "i")i ->Ya s(strlit "maxb")m ->evaluate(scan_body,s)=(None,t) -> (exists len,memory s(Ym7 arr i+n2w 8)%w=panSem.Word len/\w2n len<=w2n m) /\ memory t=memory s/\code t=Yi/\YmhN t arr n/\Ya t(strlit "i")(i+n2w 1)%w/\Ya t(strlit "maxb")m.
Proof.
intros C R I Mb E.
pose proof(Yhx(strlit "i")scan_body 1 eq_refl s i I)as Step;rewrite E in Step.
pose proof(Yhx(strlit "maxb")scan_body 0 eq_refl s m Mb)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
pose proof(Ybf(strlit "r")scan_body eq_refl s t None E Logic.I)as Keep.
pose proof(f_equal fst(YdD _(Yb3 3)scan_body eq_refl s t _ C E))as Mem;change(memory t=memory s)in Mem.
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct.
split;[|split;[exact Mem|split;[congruence|split;[unfold YmhN;rewrite Keep;exact R|split;assumption]]]].
rewrite(proj1(proj2(proj2 YmhM)))in E;destruct(Ya2 _ _ _ _ E)as(u&Check&_).
rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "maxb"))(panLang.Load One scan_address)))as[[[w]| |]|]eqn:G;try discriminate Check.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Check;[|exfalso;exact(YmhP _ _ C Check)].
apply bool_decide_spec in Z;subst w.
destruct(YPz s _ _ G)as(x&y&X&Y&Ge).
change(FLOOKUP(locals s)(strlit "maxb")=Some(ValWord x))in X;unfold Ya in Mb;rewrite Mb in X;injection X as<-.
pose proof(YmF s _ _ _(YmhO s arr n i R I)Y)as Cell.
exists y;split;[exact Cell|lia].
Qed.
Lemma YmhR {F}(s t:state 64 F)arr n i m:n<1073741824 ->i<=n ->w2n m<=row_width ->code s=Yi ->YmhN s arr(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "maxb")m ->short_rows s arr i ->evaluate(scan_loop,s)=(None,t) ->short_rows t arr n/\memory t=memory s.
Proof.
intros Small;remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->Li Wide C R I Mb Rows E;rewrite(proj1(proj2 YmhM))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Word:forall j,j<=n ->w2n(n2w j:word 64)=j)by(intros;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct(eval s scan_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof G as G0;rewrite(proj1(proj2(proj2(proj2 YmhM))))in G0;cbn[eval]in G0.
unfold YmhN,Ya in R,I;rewrite R,I in G0.
change(Some(ValWord(if word_cmp asm.Less(n2w i:word 64)(n2w n:word 64)then n2w 1 else n2w 0))=Some(ValWord w))in G0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(panSem.Val(panSem.Word x))=>x|_=>w end))in G0.
change((if word_cmp asm.Less(n2w i:word 64)(n2w n:word 64)then n2w 1 else n2w 0)=w)in G0.
rewrite QcJH.Yhwo in G0 by(rewrite Word by lia;change(QcJH.half)with 9223372036854775808;lia).
rewrite !Word in G0 by lia.
destruct(negb(bool_decide(w=n2w 0)))eqn:On.
- destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(scan_body,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(YfF scan_body eq_refl _ _ _ B)as Flow;destruct r;try discriminate E;contradiction. }
destruct(YmhQ(dec_clock s)u arr(n2w n)(n2w i)m C R I Mb B)as((len&Cell&Short) &Mem&Cu&Ru&Iu&Mu).
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[Q|];[exfalso|lia];subst i.
rewrite N.ltb_irrefl in G0;subst w;discriminate On. }
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)Wide Cu Ru ltac:(rewrite word_add_n2w in Iu;exact Iu)Mu)as(Q&Qm);[|exact E|split;[exact Q|rewrite Qm;exact Mem]].
intros j J;rewrite Mem;destruct(N.eq_dec j i)as[->|];[exists len;split;[exact Cell|lia]|apply Rows;lia].
- injection E as<-;split;[|reflexivity].
assert(Done:i=n);[|subst i;exact Rows].
destruct(N.eq_dec i n)as[|Ne];[assumption|exfalso].
rewrite(proj2(N.ltb_lt i n))in G0 by lia;subst w;discriminate On.
Qed.
Theorem YmhS {F}(s t:state 64 F)hp p len m ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "maxb")m ->w2n m<=row_width ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=YRd arr n/\n<1073741824/\short_rows t arr n/\(0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M Hp Fit P Len Mb Wide Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&u&final&Args&Look&Call&Rest& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Yh guestFn_ssz_split_var_list,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite(P:FLOOKUP(locals s)(strlit "p")=_),(Len:FLOOKUP(locals s)(strlit "len")=_)in Args;destruct(FLOOKUP(locals s)(strlit "lim"));[injection Args as<-|discriminate Args].
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in Call end.
destruct(YmhG en u hp p len val M Hp Fit ltac:(reflexivity)ltac:(reflexivity)Call)as(arr&n& -> &Small&Origin&Allocated).
lazymatch type of Rest with evaluate(_,?x)=_=>set(b:=x)in Rest end.
assert(Val:YmhN b arr(n2w n))by(unfold YmhN,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YcQb b final _ ret Val Rest)as ->.
assert(C:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
pose proof(YdD _(Yb3 3)YcQa eq_refl b final _ C Rest)as Frame.
pose proof(f_equal snd Frame)as Global;change(globals final=globals u)in Global.
pose proof(f_equal fst Frame)as Mem;change(memory final=memory b)in Mem.
exists arr,n;split;[reflexivity|split;[exact Small|split;[|split;[exact Origin|change(YaK(w2n arr+16*n)(globals final));rewrite Global;exact Allocated]]]].
change(short_rows final arr n).
change(evaluate(YcQa,b)=(Some(panSem.Return(YRd arr n)),final))in Rest.
change(evaluate(YcQa,b)=(Some(panSem.Return(YRd arr n)),final))in Rest.
rewrite(proj1 YmhM)in Rest;destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero&z&Zero&Body&End).
change(Some(ValWord(n2w 0))=Some zero)in Zero;injection Zero as<-.
set(e:=set_var(strlit "i")(ValWord(n2w 0))b)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(scan_loop,e))as[[r|]w]eqn:Loop.
{ injection Body as ->_;exact(False_rect _(YfF scan_loop eq_refl _ _ _ Loop)). }
destruct(YmhR e w arr n 0 m Small(N.le_0_l _)Wide C ltac:(unfold YmhN,e;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Val)(YaT _ _ _)ltac:(unfold e,b;do 2(apply Yat;[discriminate|]);exact Mb)ltac:(intros j J;lia)Loop)as(Rows&Same).
intros j J;destruct(Rows j J)as(x&Cell&Bound);exists x;split;[|exact Bound].
rewrite Mem,<-Cell,Same;reflexivity.
Qed.
End Qemk.
Module Qeml.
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
Import QT QU QN Qbe Qax QaM QJ Qam QaN QaI QaUp QaGl QaGr QaGi QaS Qda Qbr QQ QG Qac Qa2 Qaa QaUq Qcx QfB Qbo QaUr QaGa.
Import list.
Import SourceSemantics Parameters.
Import HostMemory.
Import QaGa QQ QaUp QaUq QaUr Qx4 QemV Qemi Qemk.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition short_table {F}(s:state 64 F)(si:word 64)off:Prop:=exists arr n,n<1073741824/\ memory s(si+n2w off)%w=panSem.Word arr/\memory s(si+n2w(off+8))%w=panSem.Word(n2w n) /\short_rows s arr n/\ (0<n ->w2n si+96<=w2n arr) /\YaK(w2n arr+16*n)(globals s).
Definition YmhT(args:list(exp 64)):Prop:=exists a b c m,args=[a;b;c;panLang.Const m] /\w2n m<=row_width.
Lemma YmhU {F} root(start s t:state 64 F)name off args tail si scratch ret:mapped s ->YmhT args ->YchA(w2n si+96)scratch(globals s) ->name<>strlit "si" ->Ya s(strlit "si")si ->w2n si+off+16<=w2n si+96 ->reached root start(Ych8 name off args tail)s ->evaluate(Ych8 name off args tail,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\ Ya u(strlit "si")si/\memory t=memory last/\globals t=globals last/\YchA(w2n si+96)scratch(globals u) /\short_table u si off.
Proof.
intros Ms(e1&e2&e3&m& -> &Wide)Pres Ne Si Room Path E;pose proof Pres as((hp&Hp&Above&Fit) &_);pose proof(proj1 Ms)as C;pose proof(w2n_lt hp)as Top.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ Path E)as(vs&b&ls&rt&val&z&last&Args&Look&Visit&Call&Cont&Body).
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
pose proof Args as Args0;pose proof Look as Look0;cbn[extra.OPT_MMAP]in Args.
destruct(eval s e1)as[v1|]eqn:V1;[|discriminate Args];destruct(eval s e2)as[v2|]eqn:V2;[|discriminate Args].
destruct(eval s e3)as[v3|]eqn:V3;[|discriminate Args].
change(eval s(panLang.Const m))with(Some(ValWord m))in Args;injection Args as<-.
rewrite C in Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_&&_)%bool eqn:Shapes in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shapes as[_ Shapes].
apply bool_decide_spec in Shapes.
inversion Shapes as[|? ? ? ? One1 Rest1];subst;inversion Rest1 as[|? ? ? ? One2 Rest2];subst.
destruct v1 as[[p]|?|? ?];try discriminate One1;destruct v2 as[[len]|?|? ?];try discriminate One2.
clear One1 One2 Rest1 Rest2 Shapes.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YmhS entry z hp p len m val Ms Hp Fit ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Wide Call)as(arr&n& -> &Small&Rows&Origin&Allocated).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YcV _ _ _ _ _ _ Body)as(mid&First&Next).
destruct(YcV _ _ _ _ _ _ Next)as(u&Second&Tail).
destruct(Ybm _ _ _ _ First)as(L&G).
assert(P0:Ya bound(strlit "si")si)by(apply Yat;assumption).
assert(P:Ya mid(strlit "si")si)by(unfold Ya;rewrite L;exact P0).
assert(V0:FLOOKUP(locals bound)name=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(V:FLOOKUP(locals mid)name=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))by(rewrite L;exact V0).
assert(Q0:eval bound(RField 0(Var Local name))=Some(ValWord arr))by(cbn[eval];rewrite V0;reflexivity).
assert(Q:eval mid(RField 1(Var Local name))=Some(ValWord(n2w n)))by(cbn[eval];rewrite V;reflexivity).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _(n2w off)P0)Q0 First)as(_&Saved0&Keep0).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _(n2w(off+8))P)Q Second)as(_&Saved&Keep).
destruct(Ybm _ _ _ _ Second)as(L2&G2).
assert(Place:forall x,x<=96 ->w2n(si+n2w x)%w=w2n si+x)by(intros;apply Yo;lia).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite L2;exact P).
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs2&b2&ls2&rt2&val2&z2&last2&A2&Lk&C2&B2& ->).
rewrite Args0 in A2;injection A2 as<-;rewrite Look0 in Lk;injection Lk as<- <- <-.
lazymatch type of Call with ?l=_=>assert(C3:l=(Some(panSem.Return val2),z2))by exact C2 end;rewrite Call in C3;injection C3 as<- <-;change(evaluate(Seq(list_field name 0 off)(Seq(list_field name 1(off+8))tail),bound)=(Some(panSem.Return ret),last2))in B2;rewrite Body in B2;injection B2 as<-.
exists u,last;split;[eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)]|].
split;[exact Tail|split;[exact Siu|split;[reflexivity|split;[reflexivity|split;[rewrite G2,G;exact(YchB _ _ entry z _ Ms Pres Call)|]]]]].
exists arr,n;split;[exact Small|split;[|split;[exact Saved|split;[|split;[intros Pos;rewrite(Origin Pos);exact Above|rewrite G2,G;exact Allocated]]]]].
- rewrite Keep;[exact Saved0|intro D;apply(f_equal w2n)in D;rewrite !Place in D by lia;lia].
- intros i I;destruct(Rows i I)as(x&Cell&Bound);exists x;split;[|exact Bound].
assert(Sep:w2n si+96<=w2n(Ym7 arr(n2w i)+n2w 8)%w).
{ rewrite(Origin ltac:(lia)),(proj2(Yzx hp i 8))by lia.
destruct Allocated as(fr&_&Span);rewrite(Origin ltac:(lia))in Span;pose proof(w2n_lt fr).
rewrite Yo by lia;lia. }
rewrite Keep,Keep0;[exact Cell| |];intro D;rewrite D,Place in Sep by lia;lia.
Qed.
Lemma YmhV first name: (first=56/\name=strlit "st0") \/ (first=72/\name=strlit "cd") ->Ybzz first[] (Ych7(witness_binding name)).
Proof. exact(YchC first name). Qed.
Lemma table_arguments name:name=strlit "st0" \/name=strlit "cd" ->YmhT(Ych6(witness_binding name)).
Proof. intros[->| ->];do 4 eexists;(split;[reflexivity|vm_compute;discriminate]). Qed.
Theorem YmhW {F}(start s t:state 64 F)name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->mapped start ->reached QG.entry_call start(witness_binding name)s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off ->YchA(w2n si+96)scratch(globals s) ->evaluate(witness_binding name,s)=(Some(panSem.Return ret),t) ->short_table t si off.
Proof.
intros Choice M At P Fits Low(Floor&Sc)E;pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Shape:witness_binding name=Ych8 name off(Ych6(witness_binding name))(Ych7(witness_binding name)))by(destruct Choice as[(-> & ->)|(-> & ->)];apply witness_store_sites).
assert(Bound:off+16<=96)by(destruct Choice as[(_& ->)|(_& ->)];lia).
assert(Args:YmhT(Ych6(witness_binding name)))by(apply table_arguments;destruct Choice as[(-> &_)|(-> &_)];auto).
assert(Frame:Ybzz(off+16) [] (Ych7(witness_binding name)))by(apply YmhV;destruct Choice as[(-> & ->)|(-> & ->)];auto).
assert(Heap:forall fl(a b:state 64 F)r,mapped a ->YaK fl(globals a) ->evaluate(Ych7(witness_binding name),a)=(Some(panSem.Return r),b) ->YaK fl(globals b)).
{ intros fl a b r Ma Fa Run;refine(Yps _(YsV fl)_(decoder_heap_sound fl)(Ych7(witness_binding name))_ a b _ Ma Fa Run Logic.I);destruct Choice as[(-> &_)|(-> &_)];vm_compute;reflexivity. }
pose proof At as At0;pose proof E as E0;rewrite Shape in At,E.
destruct(YmhU QG.entry_call start s t name off _ _ si scratch ret Ms Args(conj Floor Sc)ltac:(destruct Choice as[(-> &_)|(-> &_)];discriminate)P ltac:(lia)At E)as(u&last&R&Tail&Si&End&Glob& (Fu&Scu) &arr&n&Small&A&Cnt&Rows&Above&Allocated).
pose proof(path_mapped _ _ _ _ M R)as Mu.
assert(Move:forall a,w2n scratch+40<=w2n a ->(w2n a<w2n si+(off+16) \/w2n si+96<=w2n a) ->YaK(w2n a+8)(globals u) ->memory t a=memory u a).
{ intros a Lo Sep Al;rewrite End;refine(Frame F start u last si a scratch ret M R _ Fits Lo Sep Tail).
split;[exact Si|split;[intros k sh Bad;discriminate Bad|split;[exact Scu|exact Al]]]. }
assert(Weak:forall x y gs,x<=y ->YaK y gs ->YaK x gs)by(intros x y gs Le(h&H&U&V);exists h;split;[exact H|lia]).
assert(Place:forall x,x<=96 ->w2n(si+n2w x)%w=w2n si+x)by(intros;apply Yo;lia).
exists arr,n;split;[exact Small|split;[|split;[|split;[|split;[exact Above|rewrite Glob;exact(Heap _ _ _ _ Mu Allocated Tail)]]]]].
- rewrite Move;[exact A|rewrite Place by lia;lia|left;rewrite Place by lia;lia|apply(Weak _(w2n si+96));[rewrite Place by lia;lia|exact Fu]].
- rewrite Move;[exact Cnt|rewrite Place by lia;lia|left;rewrite Place by lia;lia|apply(Weak _(w2n si+96));[rewrite Place by lia;lia|exact Fu]].
- intros i I;destruct(Rows i I)as(x&Cell&Bd);exists x;split;[|exact Bd].
specialize(Above ltac:(lia));pose proof Allocated as(fr&_&Span);pose proof(w2n_lt fr).
assert(W:w2n(Ym7 arr(n2w i)+n2w 8)%w=w2n arr+i*16+8)by(rewrite(proj2(Yzx arr i 8)),Yo by lia;lia).
rewrite Move;[exact Cell|rewrite W;lia|right;rewrite W;lia|apply(Weak _(w2n arr+16*n));[rewrite W;lia|exact Allocated]].
Qed.
Theorem short_prefix {F}(start s t:state 64 F)p name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->prefix_target(YchE name)[strlit "si"]p=Some(witness_binding name) ->arena_check Ybzp(before_mark(YchE name)p)=true ->call_global_check(strlit "ssz_offs")(preserves_key(strlit "ssz_offs")6)(before_mark(YchE name)p)=true ->mapped start ->reached QG.entry_call start p s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off ->YchA(w2n si+96)scratch(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->short_table t si off.
Proof.
intros Choice P Credit Safe M At Si Fits Low(Floor&Sc)E.
destruct(Yhd _ _ _ _ P _ _ _ _ _ At E)as(b&last&Path&R&Slots&Body).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Gl).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(prefix:=before_mark(YchE name)p)in*.
pose proof(Yps _(YsV _)_(decoder_heap_sound _)prefix Credit s pre _ Ms Floor Cut Logic.I)as Bound.
pose proof(YbN(strlit "ssz_offs")_(YbK(strlit "ssz_offs")6)prefix Safe s pre _(proj1 Ms)Cut)as CC.
pose proof(f_equal snd Gl)as G;change(globals pre=globals b)in G.
pose proof(YmhW start b last name off si scratch ret Choice M R ltac:(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Si)Fits Low ltac:(split;rewrite<-G;[exact Bound|rewrite CC;exact Sc])Body)as Done.
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(z&Out&Keep);rewrite E in Out;injection Out as<-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem;pose proof(f_equal snd Keep)as Gs;change(globals t=globals last)in Gs.
unfold short_table,short_rows in*;rewrite Mem,Gs;exact Done.
Qed.
Theorem YmhX {F}(start s t:state 64 F)name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->mapped start ->reached QG.entry_call start YXo s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off ->YchA(w2n si+96)scratch(globals s) ->evaluate(YXo,s)=(Some(panSem.Return ret),t) ->short_table t si off.
Proof.
intros Choice;apply(short_prefix start s t YXo name off si scratch ret Choice);destruct Choice as[(-> & ->)|(-> & ->)];vm_compute;reflexivity.
Qed.
End Qeml.
Module Qemm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Import asm.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ QrZ Qoa Qh7 Qae.
Import alignment.
Import QfR Qac QaP QaZ Qaa QU QwZ QaD QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGe QfS Qa01 QaGy QaGu QaGz QJP.
Import QaH0 QaH2 Qa39 QaH3 QaF3 Qke Qls QrZ QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qah Qaw QuU Qo8 Quy Qbp QaHC QaHD QaHB QgW.
Import finite_map.
Import QN QT QU Qdc QJ QQ Q1Z Q09 Q4e QaZ QaX QG QaGa QaGv QaGu QaGw QaM Qgn QaGb QaGc Qac QaD QJP Qad Qae QaGd QaGY QaGW Qaa QaGO QZJ Q0F QaHB QgW QgV QsC.
Import GasLimit.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHD Qah Qke Qo8 QTX QaHC QfS QaHY QaHZ Qad QT QU QN QaM QJ QaGl QaGr QJP QaGp QaGq QaGh QaGi QQ QG Qac Qaa QaGX.
Import SourceSemantics Parameters.
Import Qae Qah QaGa Qa01 Qad QQ Qke QaF3 Quy Qo8 QaH6 QaHC QTX QaJ0 Qemi Qeml.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Definition decoder:=Yh guestFn_decode_payload.
  Local Lemma returned_tail_actual_state {F}(s t:state 64 F)fn args ret:evaluate(panLang.Call None fn args,s)=(Some(panSem.Return ret),t) ->exists vs body ls sh u,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)fn vs=Some(body,(ls,sh)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\t=empty_locals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-.
exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Definition YmhY input(start final:state 64 HostMemory)base scratch:=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in exists entry last ret,reached QG.entry_call start Yc1R entry/\ evaluate(Yc1R,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\globals final=globals last/\ Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\ FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn entry si/\ YaC0 entry base input 0(YyM input) /\ w2n scratch+32<=w2n base/\w2n base+YyM input+8<=w2n si/\w2n si<=w2n Yy/\YyM input<=134217712.
Theorem YmhZ input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start YQE s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YQE,s)=(Some(panSem.Return ret),t) ->YmhY input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaN0 input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(YbzV input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returned_tail_actual_state _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Same).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[rewrite Same;reflexivity|];split;[rewrite Same;reflexivity|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
Theorem Ymha input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->YmhY input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Y6n YQE s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YQE a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0x(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(YmhZ input start a t base scratch ret M Ra ltac:(unfold Yn;rewrite(Yc0w s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0w s a _(proj1 Ms)Pre);exact Sc)Gap Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Ymhb input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start Yga s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yga,s)=(None,t) ->YmhY input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yga in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ YbrL L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Ymha input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y5A Ya1a);[reflexivity|exact E].
Qed.
Theorem Ymhc input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga s ->evaluate(Yga,s)=(None,t) ->exists base scratch,Yn s base/\ YmhY input(set_clock k s0)t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Yc1E start s Yga M Base(Yc17 _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc1O start s Yga M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1N HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybrg _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(Ymhb input start s t base scratch M At Hp Sc Low Fit(Yc1X _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajk _ _ _ _ At)(YamI guestAst _ s0 D))Run).
Qed.
Definition Ymhd input(start final:state 64 HostMemory)base scratch:=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in let np:=(base+n2w 18)%w in exists b z n ret,reached QG.entry_call start YXo b/\ evaluate(YXo,b)=(Some(panSem.Return ret),z) /\memory final=memory z/\globals final=globals z/\ Ya b(strlit "np")np/\Ya b(strlit "nlen")n/\Ya b(strlit "si")si/\ FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn b pl/\ w2n np+w2n n<=w2n si/\w2n scratch+32<=w2n np/\w2n si+96<=w2n pl/\w2n pl<=w2n Yy/\ YaC0 b np input 18(w2n n).
Theorem Ymhe input(start final:state 64 HostMemory)base scratch:mapped start ->YmhY input start final base scratch ->YTk input=62/\Ymhd input start final base scratch.
Proof.
intros M(en&last&ret&Visit&Ev&Mem&Glo&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
set(n:=n2w(LENGTH input):word 64)in*;change(YyM input)with(w2n n)in*.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite<- (n2w_w2n n)at 1;apply Yo;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yc1V input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)as(First&outer&R1&E1&G1&P1&N1&Fit1&Cells1).
destruct(Yc3M start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn in*;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)as(alloc&done1&wit&R2&E2&M1&G2&P2&O&W&Fit2&Cells2).
destruct(Yc3O start alloc done1 scratch(base+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn in*;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)as(b&done2&R3&E3&M2&G3&SiRoom&Hi&Si&Np&Nlen&Min&Cells3).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yo;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaC0 b(base+n2w 18)%w input(Y4G input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yo;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j/\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j/\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yo;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(Yc3P input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3 ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact(eq_trans Glo(eq_trans(f_equal snd M1)(f_equal snd M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yn;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
Theorem Ymhf input ctxt s0 k s t base name off: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga s ->evaluate(Yga,s)=(None,t) ->Yn s base ->short_table t(Yab base(n2w(LENGTH input)+n2w 8)%w)off.
Proof.
intros Choice D At E Hp;destruct(Ymhc input ctxt s0 k s t D At E)as(b&scratch&Hb&Bytes).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ymhe input(set_clock k s0)t base scratch M Bytes)as(_& (b&z&len&ret&R&Run&Last&Glo&Np&Len&Si&Sc&H&Room&Away&Sep&Fit&_)).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
assert(Done:short_table z si off).
{ apply(YmhX(set_clock k s0)b z name off si scratch ret Choice M R Si).
- change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia.
- destruct Choice as[(_& ->)|(_& ->)];lia.
- split;[exists pl;split;[exact H|lia]|exact Sc].
- exact Run. }
unfold short_table,short_rows in*;rewrite Last,Glo;exact Done.
Qed.
End Qemm.
Module Qemn.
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
Import QN QT QU Qbe QJ QQ QaZ QaX QG QaM Qgn Qac QaD Qad Qae Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaHb Qah Qaw QaHg Qag QaZ QaUj QaUk QdpS QdpT QaS QaUl QaHe QaUo Qcr Qan QdpQ Qke Qac QwZ Qdpd Qae QQ QtJ QaHI Qhz QaD Qar.
Import Parameters.
Import QaD ProtectedGlobal Qac.
Import QaVm Qaa QaS Qan QlY Qag Qcr Qdpb Qdpc Qdpd Qdpe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst evaluate_decls.
  Theorem Ymhg input ctxt s0 k d c p u base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga d ->evaluate(Yga,d)=(None,c) ->reached YnX c p u ->transaction_array_mark p=true ->Yn d base ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->exists fin t,Yn c fin/\N.max(w2n si+96)(w2n pl+136)<=w2n fin/\reached Ya1l t p u/\mapped t/\YZ t/\Yb6 t Yc1 Yc0 YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaK(w2n fin)(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\ (forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycgm input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ycgp h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(Ycgn _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3n input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(w2n fin)(globals t)).
{ apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Ych5 start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc3Z input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
exists fin,t;split;[exact Hfin|];split;[exact Span|];split;[exact Rt|];split;[exact(YI _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YyI _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
Theorem Ymhh {F}(s u:state 64 F)p si pl raw st pad top:mapped s ->YZ s ->N.max(w2n si+96)(w2n pl+136)<=top ->YaK top(globals s) ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->reached Qdpc.attempt_validation s p u ->transaction_array_mark p=true ->exists v,reached headers_after v p u/\mapped v/\YZ v/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\memory v si=panSem.Word pl/\memory v pl=panSem.Word raw/\ YaK top(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\ (forall a,w2n si<=w2n a ->w2n a+8<=top ->memory v a=memory s a).
Proof.
intros M(hp&fp&sp&P&O)Wide(other&Ptr&Floor&Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaI en hp fp sp)by(unfold YaI;rewrite G;exact P).
pose proof(fun a L R Top=>Yckm en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yap _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|split;[exact(eq_trans(Yap _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
Theorem Ymhi input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base fin v,let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in reached headers_after v p u/\mapped v/\YZ v/\Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ memory v si=panSem.Word pl/\memory v pl=panSem.Word(base+n2w 62)%w/\YaK(w2n fin)(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord Yc1) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord Yc0) /\ w2n YG<=w2n si<=w2n pl/\ exists d c,reached QG.entry_call(set_clock k s0)Yga d/\evaluate(Yga,d)=(None,c) /\Yn d base/\Yn c fin/\N.max(w2n si+96)(w2n pl+136)<=w2n fin/\ (forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d&c&base&At&Dec&Suffix&Hp&_&Obj&Raw&_).
destruct(Ymhg input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)as(fin&t&Hfin&Wide&Rt&Mt&Arena& (St&Pad&As&Ap&Pads&Top) &Front&Order&Floor&Si&O&R&Before).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b&Rb&Sib&Mem&Gl&Cb&Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:YZ b)by(destruct Arena as(h&fp&sp&P&Or);exists h,fp,sp;split;[unfold YaI;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V&Plb&Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in*end.
assert(Fb:YaK(w2n fin)(globals b))by(rewrite Gl;exact Floor).
destruct(Ymhh entry u p si pl(base+n2w 62)%w Yc1 Yc0(w2n fin)Mb Ab Wide Fb Siv Plb Ob ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc1));rewrite Gl;exact St)ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc0));rewrite Gl;exact Pad)As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v&Tail&Mv&Av&Sv&Pv&ObjV&RawV&Fv&Stv&Padv&After).
exists base,fin,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|];split;[exact Hfin|];split;[exact Wide|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End Qemn.
Module Qemo.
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
Import QN QT QU QJ QQ QaX Qa5 QG QaM Qgn Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qke QdpQ QaS Qan Qar QaW1 Qdph Qdpi Qemn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst evaluate_decls.
  Theorem Ymhj input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base fin b,let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in reached db_bindings b p u/\mapped b/\YZ b/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\ YaK(w2n fin)(globals b) /\ FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc1) /\ FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc0) /\w2n YG<=w2n si<=w2n pl/\ Yl b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input/\ exists d c,reached QG.entry_call(set_clock k s0)Yga d/\evaluate(Yga,d)=(None,c) /\Yn d base/\Yn c fin/\N.max(w2n si+96)(w2n pl+136)<=w2n fin/\ (forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(Ymhi input ctxt s0 k p u array D Path Mark Arr)as(base&fin&h&Rest&M&Arena&Si&Pl&Obj&Raw&Floor&St&Pad&Order&d&c&Site&Dec&Hp&Hfin&Wide&Saved).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(header_gas_layout _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite<-(YlT _ _ _ _ R),(YlT _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
pose proof(YclB input ctxt s0 k d c base D Site Dec Hp)as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:Yl v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold Yl in*;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp&_&Span&Hi);rewrite Yo by(change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark)as(b&Rb&Mb&Gb&Pb&Min&Db&Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,fin,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite<-(YlT _ _ _ _ Rb),(YlT _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaI;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold Yl in*;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first[assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End Qemo.
Module Qemp.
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
Import QT QU QN Qa0B.
Import Parameters SourceSemantics.
Import QQ QaZ Qaz Qaa Qb4 QZ QUA Qdb QJ Qa0B Qae QaNG Qad.
Import alignment.
Import QaN9 QaNG QaNH QJj Qbp Qav Qdpm Qdpk QaW3 Qhe QbH Qdpp QN QT QU QJ QQ QaZ QaX QG QaM Qgn Qad Qae Qdb QZ Qaf Qaa.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qbp QaZ QJj Qan QaNG Qhe QTX Qah Qaw QaN9 Qke QaW3 Qd1 QbY QdpQ Qdpm Qdpk QJ Qdpp Qemi Qemm Qemo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst evaluate_decls.
  Definition Ymhk {F}(s:state 64 F)(si:word 64)off high:Prop:=exists arr n,n<1073741824/\ Yl s si off=panSem.Word arr/\Yl s si(off+8)=panSem.Word(n2w n) /\short_rows s arr n/\ (0<n ->w2n si+96<=w2n arr) /\w2n arr+16*n<=high.
Lemma Ymhl {F}(s t:state 64 F)(si:word 64)off high:off+16<=96 ->w2n si+96<=high ->high<dimword 64 -> (forall a,w2n si<=w2n a ->w2n a+8<=high ->memory t a=memory s a) ->Ymhk s si off high ->Ymhk t si off high.
Proof.
intros In Room Fit Keep(arr&n&Small&A&N&Rows&Above&Top);exists arr,n;split;[exact Small|].
unfold Yl in*;split;[rewrite Keep;[exact A| |];rewrite Yo by lia;lia|].
split;[rewrite Keep;[exact N| |];rewrite Yo by lia;lia|].
split;[|split;[exact Above|exact Top]].
destruct(N.eq_dec n 0)as[->|Pos];[intros i I;lia|specialize(Above ltac:(lia))].
apply(Ymh7 s t arr high n Top Fit Rows);intros a Lo Hi;apply Keep;lia.
Qed.
Theorem short_site {F}(s:state 64 F)si off p ls rt high st pad out:YrB s high st pad out ->mapped s ->Ya s(strlit "si")si ->Ymhk s si off high ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))p short_price.
Proof.
intros((tab&fp&sp& (Hp&_) &Base&Limit&A0&B0&C0&Al&_) & (hp&Ptr&End&Cap) &St&Pad&Out)M Si(arr&n&Small&Cell0&Cell&Rows&Above&Top)As Ap S P O Room(vs&Args&Look&Fuel).
rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al;cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(Yj8(strlit "si")off))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Yj8(strlit "si")(off+8)))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yg4 _ _ _ A)as(origin& ->);destruct(Yg4 _ _ _ B)as(count& ->).
pose proof(YmF _ _ _ _(Ybg _ _ _(n2w off)Si)A)as Match0.
change(Yl s si off=panSem.Word origin)in Match0;rewrite Cell0 in Match0;injection Match0 as<-.
pose proof(YmF _ _ _ _(Ybg _ _ _(n2w(off+8))Si)B)as Match.
change(Yl s si(off+8)=panSem.Word count)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as P0 L0 T0;subst p ls rt|discriminate].
lazymatch goal with|- Qb4.Ybr ?entry _ _=>set(en:=entry)in*end.
refine(YmhC en tab n arr st pad out M Hp(conj Base Cap)Al _ Small _ St Pad Out As Ap _ _ _ Rows); [reflexivity|reflexivity|intros Pos;specialize(Above Pos);lia|lia|lia].
Qed.
Lemma Ymhm {F}(s u:state 64 F)off key q si high st pad out:mapped s ->YrB s high st pad out ->Ya s(strlit "si")si ->Ymhk s si off high ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s Ylcq u ->Ybr u Ylcq short_price \/exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\ reached q(set_var key ret(set_locals(locals s)t))Ylcq u.
Proof.
intros M W Si Cell As Ap S P O Room At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(a&x&Edge&Tail)];[discriminate Bad|].
pose proof(YfB _ _ _ _(proj1 M)Edge)as Cx.
inversion Edge;subst.
- left;match goal with H:QJ.entry_call _ _ _ ?pc ?ls ?rt|-_=>pose proof(short_site s si off pc ls rt high st pad out W M Si Cell As Ap S P O Room H)as Cost;destruct H as(v&A&Look&_);unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate]end.
rewrite<-(Ylcv _ _ Cx Tail);exact Cost.
- right;do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem Ymhn {F}(s u:state 64 F)si high st pad out:mapped s ->YrB s high st pad out ->Ya s(strlit "si")si ->Ymhk s si 40 high ->Ymhk s si 56 high ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->high<dimword 64 ->reached(YcQf(strlit "nodedb"))s Ylcq u ->Ybr u Ylcq short_price.
Proof.
intros M W Si Nodes Codes As Ap S P O Size Fit Path;rewrite database_bindings_shape in Path.
destruct(Ymhm s u 40(strlit "nodedb")_ si high st pad out M W Si Nodes As Ap S P O Size Path)as[Done|(pc&ls&rt&ret&t&Site&Run&Rest)];[exact Done|].
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
pose proof Nodes as(arr0&n&N1&_&N0&_).
destruct(YcQs s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
pose proof(Ymhl s b si 56 high ltac:(lia)Size Fit Keep Codes)as Codesb.
destruct(Ymhm b u 56(strlit "codedb")_ si high st pad out Mb Wb Sib Codesb As Ap S P O Size Rest)as[Done|(q&ls2&rt2&rv&last&Call&End&Tail)];[exact Done|].
destruct Ylcu as(_&_&_&Closed&_&Off&Hit).
pose proof(YJ _ _(proj1 Mb)_ _ Rest)as Cu.
pose proof(YI _ _ _ _ End Mb)as Ml.
lazymatch type of Tail with reached _ ?x _ _=>pose proof(YaU _ _ Closed _ x _ _(proj1 Ml)Off Tail);congruence end.
Qed.
Theorem Ymho input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->YbY QG.entry_call(set_clock k s0)Ylcq short_price.
Proof.
intros D Gas u r t w Visit Mu Run Good Work.
set(start:=set_clock k s0)in*.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ylcw start u(proj1 Map)Visit)as(caller&Entry&Rest).
destruct(QdpQ.transaction_array_heap start caller db_bindings Map(Yac _ _ _ D)eq_refl Entry)as(array&Arr&_).
destruct(Ymhj input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)as(base&fin&b&Self&Mb&Ab&Sb&Pb&Floor&St&Pad&Order&Limit&Min&d&c&Site&Dec&Hp&Hfin&Wide&Save).
pose proof(Ylco b caller(proj1 Mb)Self)as<-;change(reached(YcQf(strlit "nodedb"))b Ylcq u)in Rest.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
set(high:=w2n fin)in*.
assert(A:w2n si+96<=high)by lia.
assert(B:w2n pl+136<=high)by lia.
assert(Fit:high<dimword 64)by(destruct Floor as(h&_&U&L);change(w2n Yy)with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YcFN(set_clock k s0)d Yga M(Yac _ _ _ D)eq_refl Site)as(out&Init&_&hp&H&Below&_).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(YcFN(set_clock k s0)b db_bindings M(Yac _ _ _ D)eq_refl Entry)as(ptr&Same&Out&_).
rewrite Init in Same;injection Same as<-.
destruct(Yc1a input ctxt s0 k d c D Site Dec)as(h&sc&Ptr&en&last&ret&_&_&_&_&_&_&_&_&_&Span&_).
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;fold si in Span.
assert(Tables:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->Ymhk b si off high).
{ intros name off Choice;assert(In:off+16<=96)by(destruct Choice as[(_& ->)|(_& ->)];lia).
apply(Ymhl c b si off high In A Fit Save).
destruct(Ymhf input ctxt s0 k d c base name off Choice D Site Dec Hp)as(arr&n&Small&A0&N0&Rows&Above& (top&Ht&Span0&_)).
unfold Yn in Hfin,Ht;rewrite Hfin in Ht;injection Ht as<-.
exists arr,n;split;[exact Small|split;[exact A0|split;[exact N0|split;[exact Rows|split;[exact Above|exact Span0]]]]]. }
pose proof(Tables(strlit "st0")40(or_introl(conj eq_refl eq_refl)))as Nodes.
pose proof(Tables(strlit "cd")56(or_intror(conj eq_refl eq_refl)))as Codes.
assert(W:YrB b high Yc1 Yc0 out)by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).
exact(Ymhn b u si high Yc1 Yc0 out Mb W Sb Nodes Codes eq_refl eq_refl ltac:(change(2701132360<=w2n si);change(w2n YG)with 2701132496 in Order;lia)ltac:(change(2701132496<=w2n si);apply Order)ltac:(lia)ltac:(lia)Fit Rest r t w Run Good Work).
Qed.
End Qemp.
Module Qemq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qaj Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QY Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn Qdps Qdpt.
Lemma array_prefix {F} (origin start s:state 64 F)hp n txs:reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc8a s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->Ya s(strlit "txs")txs ->w2n txs+16*n<=w2n hp ->towards Yc8a s->Qemc.fits origin.
Proof. intros Whole M Site H Lo Hi Nw Cap Tx Fit E.
destruct(YJ9 payload_hash_body start s(strlit "m2")Yc8Z hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Yld9 payload_hash_body start b(strlit "roots")(Yc8V "ntx")Yc8Y(n*32+32)hp Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc8b b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
exists en,n,txs;split;[exact(QY.reached_trans _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yy)with 2952790016 in Limit;split;[lia|split;[apply Kept;congruence||discriminate|lia]]]].
Qed.
Lemma tx_path_bound {F} root(start s:state 64 F)pl txs n:reached root start Y4i s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->towards Y4i s ->exists b,reached root start Yc8a b/\towards Yc8a b/\ Yx b=Yx s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\ (forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;destruct(dec_to _ _ _ _ root start s Site E)as(v&Read&Here&Tail).
rewrite(Yc8c s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(dec_to _ _ _ _ root start c Here Tail)as(v2&Read2&Inside&Body);rewrite(Yc8c c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;split;[exact Inside|];split;[exact Body|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaT]|];split;[apply YaT|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End Qemq.
Module Qemr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp.
Import QaIr QaIs QaIt QaIu QdpU QaIv QaIq Qdps Qemq Qdpw.
Lemma stage_path {F}(origin start s:state 64 F) (ch:word 64)pl txs n:reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaK(w2n ch)(globals start) ->reached payload_hash_body start Y4i s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n txs+16*n<=w2n ch ->towards Y4i s ->Qemc.fits origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap Fit E.
assert(Heap:YaK(w2n ch)(globals s)).
{ refine(YnQ payload_hash_body start _(proj1 M)_ Yc8k tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(tx_path_bound payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(array_prefix origin start b hp n txs Whole M Inside Hb ltac:(lia)Hi Bn Cap Btx ltac:(lia)Run).
Qed.
Theorem payload_path_funds {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Yc95(memory s)pl hp scratch ->towards payload_hash_body s ->Qemc.fits origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YldD s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc96 s b hp scratch pl)as Cell1.
exact(stage_path origin s b hp pl txs ntx Whole Lo M Floor At Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap TFit Body).
Qed.
End Qemr.
Module Qems.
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
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaLL QdpV QaUk Qdps Qdpt Qemr.
Lemma path_field {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc7w s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Yc95(memory s)pl hp scratch ->towards Yc7w s ->Qemc.fits origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc7q 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc7x s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(payload_path_funds origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem path_request {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin YUd s ->2701131776<=w2n ch ->mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJR(memory s)si ch scratch ->towards YUd s ->Qemc.fits origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc7w Yc7v).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YJ9 YUd s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yld9 YUd s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yab ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(Yld7 Yc7w Yc7v c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys YUd s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc7w c).
{ eapply reached_child;[exact(QY.reached_trans _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(path_field origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YcJP _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem main_path_funds {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJR(memory s)si hp scratch ->towards payload_hash_call s ->Qemc.fits origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Ycgo _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(path_request origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End Qems.
Module Qemt.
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
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QaY QU.
Import asm.
Import QwZ.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp.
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
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QaY QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp QaHb QaHe QdpR QaHc QaHd.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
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
Import QN QT QU QaM QJ QQ Qad Q1Z Q09 Q4e QaX Q0F QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa QaGv QaGu QaGw QaM Qgn QaGb QaGc Qac QJP Qad Qae QaGd QaGY QaGW QaGO QZJ Q0F QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaH0 QaGz QJP QwZ QaH3 QaH2 Qke QaHb QaH8 QaH5 Qah Qaw Qbp QaHg QaHf Qag QaUj QaUk QdpS QaLL QaIv QaII QdpT.
Local Opaque guestAst evaluate_decls.
Import QaHe QaHd QaHc QaUo QaUm QdpW QdpX Qaw QY.
Import Qdps Qdpt Qems Qdpz Qdon QaIk.
Theorem decoder_path_funds input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YMl u ->Qemc.fits(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Qdpz.main_crosses_decoder HostMemory _ start _ u YMl M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycgm input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(Yld9 YnX c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached YnX c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(Yld7 payload_hash_call Ya1l h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yab fin(n2w 32))).
{ pose proof(Ycgz start d M(Yac _ _ _ D)At)as Ad.
pose proof(Qaw.YbLK d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(Ych2 _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yn in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(main_path_funds start h si fin(Yab fin(n2w 32))scratch(reached_trans _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab fin(n2w 32)));lia)ltac:(rewrite Mem;apply(Ycgn _ _ fin);[lia|exact Layout])Hash).
Qed.
End Qemt.
Module Qemu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN Qbt.
Open Scope N_scope.
Import QJ.
Import Ast.
Local Opaque Yi evaluate source_work.
Import Qfb Qik QdpI.
Open Scope hol_string_scope.
Definition boxes:=take[] (fast_leaves,[]) (Row 21 "htr_pcontainer" [top;(0,19);top]).
Lemma Ymhp F:good F boxes.
Proof. apply take_good;[constructor|split;[apply fast_sound|constructor]]. Qed.
Eval vm_compute in snd boxes.
Definition Ymhq(p:prog 64):option N:=match p with|panLang.Call _ f _=>if bool_decide(f=strlit "htr_pcontainer")then option_map rc(plan_price[]boxes 1 p[])else None|_=>None end.
Lemma Ymhr {F} p n:Ymhq p=Some n->@Yb7 F YE p n.
Proof.
destruct p;try discriminate;unfold Ymhq.
destruct(bool_decide _);[|discriminate].
destruct(plan_price _ _ _ _ _)as[quote_result|]eqn:B;[|discriminate].
intros[= <-]s r t k M E Nt W.
destruct(Ymhp F)as[Env All].
exact(proj1(price_sound _ _ 1 F(known_ok F(fst boxes) (snd boxes)Env All) (any_loop_ok F[] (List.Forall_nil _) (fst boxes)Env)_ s[]quote_result M(knows_none F s)B r t k E Nt W)).
Qed.
End Qemu.
Module Qemv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN Qbt.
Open Scope N_scope.
Import QJ.
Import Ast.
Import QbQ QdpI QBl.
Local Opaque Yi evaluate source_work.
Import QdpL.
Import lemmas.
Import QdpM Qemu.
Definition sites p:=match Ymhq p with Some n=>Some n|None=>Ylcj list_fee p end.
Lemma Ymhs {F} p n:sites p=Some n->@Yb7 F YE p n.
Proof.
unfold sites;destruct(Ymhq p)eqn:B.
- intros[= <-];exact(Ymhr _ _ B).
- exact(Ylck list_fee(@list_work)p n).
Qed.
Definition total_requests:=Eval vm_compute in match call_site_quote sites(YaN fast_leaves)QdPX.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Yb7 F YE QdPX.requests total_requests.
Proof. refine(Yaaq sites Ymhs _ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End Qemv.
Module Qemw.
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
Import Qe7 QT QN QQ QdL QdKN QJ QaM QdPW.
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
Import QT Qbf QQ QN QbQ QbZ.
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
Import QG QgV QN QT QQ QJ Qah QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QdPX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QQ QdX Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM Qdoz QdpA Qdon QdpI QdpN Qgf Qaw Qah.
  Import QdpO QdpP Qemt QmF Qemu Qemv.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some Qemc.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match region_quote Ymhq thin_loop_fee(YaN fast_leaves)payload with Some n=>n|None=>0 end.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",Qemv.total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Definition thin_merkle:N:=Eval vm_compute in match Ydp(YaN thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Print thin_merkle.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start Y9k u ->Qemc.fits start.
Lemma tx_loop_reached:YbY QG.entry_call start Y9k Qemc.fee.
Proof. intros u r t k At;exact(Qemc.tx_priced start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:YbY QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y2t Ymhq thin_loop_fee _(reached QG.entry_call start) (fun _=>true)_(leaves_reached _ start)_ _ _ _ _).
- intros;eapply reached_child;eassumption.
- generalize payload;fix IH 1;intro p;destruct p;cbn[region_checks];destruct(Ymhq _)eqn:E;try solve[apply Ydy;eapply Ymhr;exact E|exact I|apply IH|split;apply IH].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
- repeat split;intros price P.
+assert(E:price=Qemc.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
+apply Ydy;change(leaf_loop_fee(Ykv3 YlcY) (loop_part YlcY)=Some price)in P.
exact(root_loop(Ykv3(site Ykv2 payload))_(Ykv4(site Ykv2 payload))_ price Ykur(proj2(proj2(proj2 Ykv5)))P).
- vm_compute;reflexivity.
Qed.
Lemma thin_env:YhX QG.entry_call start(YaN thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaN,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkvQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydy,Qemv.requests_work. }
apply Ydy;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YbY QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yac _ _ _ D)as B.
refine(YMX _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>decoder_path_funds input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End Qemw.
Module Qemx.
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
Import QU QhS Qdc QaM QaX QaO Qa3 Qax Qa6 Qad Qam Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN QaI QaD QaS Qa1 Qhz QtJ Qoa Qbe QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaS QhC QaP QaZ Qaa QU QbB.
Import asm.
Import QaB QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Qaa Qdx Q28 Q1Z Q09 QdO Q4e Qa1 QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm Qdx QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV Qmc QaI QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Import QaJ1.
Import ast.
Import QaGQ QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 Qemd.
    Definition cut(mem:word 64->word_lab 64)arr m e:=exists o:N ->N,(forall k,k<m ->o k<=o(k+1)) /\o m=e/\sliced mem arr o m.
Lemma Ymht mem arr n e:cut mem arr n e ->e<=2^32 ->Ymgn mem arr n.
Proof. intros(o&Up& <- &Cells)Cap;exists o;split;[split;assumption|exact Cells]. Qed.
Lemma Ymhu mem mem' arr m e:cut mem arr m e ->(forall k,k<m ->mem'(YmO arr k)=mem(YmO arr k)) ->cut mem' arr m e.
Proof. intros(o&Up&E&Cells)K;exists o;split;[exact Up|split;[exact E|intros k B;rewrite K by exact B;exact(Cells k B)]]. Qed.
Lemma Ymhv mem arr e:cut mem arr 0 e.
Proof. exists(fun _=>e);split;[intros;lia|split;[reflexivity|intros k B;lia]]. Qed.
Lemma Ymhw(arr:word 64)j k:w2n arr+16*(k+1)<=dimword 64 ->j<k ->YmO arr j<>YmO arr k.
Proof. intros Fit Lt Eq;apply(f_equal w2n)in Eq;unfold YmO in Eq;rewrite !Yo in Eq by lia;lia. Qed.
Lemma Ymhx mem mem' arr m a b:cut mem arr m a ->a<=b ->w2n arr+16*(m+1)<=dimword 64 ->mem'(YmO arr m)=panSem.Word(n2w(b-a)) ->(forall x,x<>YmO arr m ->mem' x=mem x) ->cut mem' arr(m+1)b.
Proof.
intros(o&Up&E&Cells)Ab Fit W Frame;exists(fun k=>if k<=?m then o k else b).
assert(In:forall k,k<=m ->(if k<=?m then o k else b)=o k)by(intros k B;destruct(N.leb_spec k m);[reflexivity|lia]).
assert(Out:(if m+1<=?m then o(m+1)else b)=b)by(destruct(N.leb_spec(m+1)m);[lia|reflexivity]).
split;[|split;[exact Out|]].
- intros k B;destruct(N.eq_dec k m)as[->|Ne];[rewrite Out,In by lia;lia|rewrite !In by lia;apply Up;lia].
- intros k B;destruct(N.eq_dec k m)as[->|Ne];[rewrite Out,In by lia;rewrite E;exact W|].
rewrite !In by lia;rewrite Frame by(apply Ymhw;[exact Fit|lia]);apply Cells;lia.
Qed.
Lemma Ymhy {F}(s t:state 64 F)arr j prev curr:Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->w2n prev<=w2n curr ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->cut(memory s)arr(j-1)(w2n prev) ->evaluate(YbyO,s)=(None,t) ->cut(memory t)arr j(w2n curr).
Proof.
intros A I O P Mono Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[apply Ymhv|].
set(k:=j-1)in*;assert(J:j=k+1)by(unfold k;lia).
rewrite J in I;unfold YbyO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc9F s k ltac:(lia)I)in E.
change(evaluate(YbyN,s)=(None,t))in E.
destruct(Yc9E s t(strlit "i") "o" "prev" arr k curr prev A I O P Mono E)as(W&Frame).
rewrite J;exact(Ymhx _ _ _ _ _ _ Old Mono ltac:(lia)W Frame).
Qed.
Theorem Ymhz {F}(s t:state 64 F)arr p len first prev j:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->cut(memory s)arr(j-1)(w2n prev) ->evaluate(split_row,s)=(None,t) ->exists curr,Ya t(strlit "prev")curr/\w2n curr<=w2n len/\cut(memory t)arr j(w2n curr).
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite YbyS in E.
destruct(YdW _ _ _ _ _ _ E)as(v&last&Read&Body& ->);destruct(Yxx _ _ _ _ Read)as(curr& ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in*.
assert(O:Ya b(strlit "o")curr)by apply YaT.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yat;congruence).
destruct(Ya2 _ _ _ _ Body)as(u&Check&Next).
destruct(Yc9C b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L) (K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range&Same);subst u.
destruct(Ya2 _ _ _ _ Next)as(z&Maybe&Rest).
pose proof(Ymhy b z arr j prev curr(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O(K(strlit "prev")_ ltac:(discriminate)Pr) (proj1 Range)Limit ltac:(lia)Old Maybe)as Sizes.
assert(Kept:forall key w,QaO.framed key YbyO=true ->Ya b key w ->Ya z key w)by(intros key w Test V;unfold Ya;rewrite(QaO.Ybf _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya2 _ _ _ _ Rest)as(y&Ptr&Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(YuZ z(strlit "arr")(strlit "i")arr(n2w j)16(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbQ _ _ _ _ _ _ Addr(Y29 z "p" "o" p curr Pz Oz)Ptr)as(_&_&Frame).
destruct(Ya2 _ _ _ _ Bumps)as(f&Prev&Inc);destruct(YcZ _ _ _ _ Prev)as(pv&V& ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybm _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as<-.
destruct(YcZ _ _ _ _ Inc)as(iv&_& ->).
exists curr;split;[apply Ycy;[discriminate|apply Yat;[discriminate|apply YaT]]|split;[lia|]].
refine(Ymhu(memory z)_ _ _ _ Sizes _);intros k B;change(memory y(YmO arr k)=memory z(YmO arr k)).
rewrite Frame;[reflexivity|];intro Eq;apply(f_equal w2n)in Eq;unfold YmO,YgU in Eq;rewrite word_mul_n2w,!Yo in Eq by lia;lia.
Qed.
Theorem Ymi0 {F} arr p len first n:forall(s t:state 64 F)j prev,code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->cut(memory s)arr(j-1)(w2n prev) ->evaluate(While YN2 split_row,s)=(None,t) ->exists last,Ya t(strlit "prev")last/\(0<n ->w2n last<=w2n len) /\cut(memory t)arr(n-1)(w2n last).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc9I s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as<-;replace n with j by lia;exists prev;auto. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfF split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(Ymhz(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Row)as(last&Prev&Last&Sizes).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaO.framed key split_row=true ->Ya s key w ->Ya u key w)by(intros key w Good V;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(Yhx(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C) (K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit(fun _=>Last)ltac:(replace(j+1-1)with j by lia;exact Sizes)E).
Qed.
Theorem Ymi1 {F}(s t:state 64 F)arr p len first n ret:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(YbyM,s)=(Some(panSem.Return ret),t) ->ret=YRd arr n/\Ymgn(memory t)arr n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite YbyZ in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(QaA.YdA(While YN2 split_row)_ _ _ _(fun st fin r X=>YfF(While YN2 split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaT]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
destruct(Ymi0 arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaT)ltac:(lia)Small Cap Fit ltac:(lia)ltac:(apply Ymhv)Loop)as(last&Prev&Bound&Sizes).
assert(Ku:forall key w,QaO.framed key(While YN2 split_row)=true ->Ya b key w ->Ya u key w)by(intros key w Good H;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcV _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybm _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[YbyY evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|];change(Ymgn(memory y)arr n);destruct(N.eq_dec n 0)as[->|Pos];[exact(Ymht _ _ _ 0(Ymhv _ _ _)ltac:(lia))|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu;fold k in Sizes.
destruct(Yc9E u y(strlit "count") "len" "prev" arr k len last Au Nu Lu Prev(Bound ltac:(lia))Put)as(W&Frame).
rewrite Eq;exact(Ymht _ _ _ _(Ymhx _ _ _ _ _ _ Sizes(Bound ltac:(lia))ltac:(lia)W Frame)Cap).
Qed.
Theorem Ymi2 {F}(s t:state 64 F)hp p len first n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->evaluate(YbyD,s)=(Some(panSem.Return ret),t) ->ret=YRd hp n/\Ymgn(memory t)hp n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yn s arr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yab hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YI _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yab hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(Ymi1 b fin hp p len first n ret C(YaT _ _ _) (K(strlit "p")_ ltac:(discriminate)P) (K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer&Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yab hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@YuO F(strlit "heap_ptr")4)YbyM eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ymi3 {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YWl,s)=(Some(panSem.Return ret),t) ->exists n,n<1073741824/\ret=YRd hp n/\Ymgn(memory t)hp n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaE(Yc9M YWl)Yby9 _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YOO s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One YbyA YbyB _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaE(Yc9M YbyB) (Dec(strlit "count")One Yc9N YbyC)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YOO b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaT.
cbn[Yc9N loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaE(Yc9M YbyC)YbyD _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YOO c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(Ymi2 c fin hp p len first(w2n cnt)ret M H Hi(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaT)Small Cap Alloc).
Qed.
Theorem Ymi4 {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(Yby8,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=YRd arr n/\n<1073741824/\Ymgn(memory t)arr n/\(0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq Ybyc YWl,s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn Ybyc s)in E;change Ybyc with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with|(None,u)=>evaluate(YWl,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[exact(Ymht _ _ _ 0(Ymhv _ _ _)ltac:(lia))|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(YWl,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Ymi3 s t hp p len ret M H Hi P L Cap E)as(n&Small&Answer&Sizes&Heap).
exists hp,n;auto.
Qed.
Theorem Ymi5 {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->w2n lo<=w2n hi ->w2n hi<=2^32 ->evaluate(Ybyv,s)=(Some(panSem.Return out),t) ->exists arr n(b last:state 64 F),n<1073741824/\Ymgn(memory b)arr n/\(0<n ->arr=hp) /\ YaK(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(YRd arr n) /\ (forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b/\ (forall start,mapped start ->reached QG.entry_call start Ybyv s ->8<=w2n hp ->YbyJ s b hp) /\ evaluate(Yc9Q,b)=(Some(panSem.Return out),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yc9R;Yc9S;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yc9R Yc9S loc eval]in Args;rewrite P,L,U in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Yc9T _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ymi4 en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B Call)as(arr&n& -> &Small&Sizes&Where&Heap)end.
lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YI _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start Yby8 st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);exact(Ybye start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
Theorem Ymi6 {F}(s t:state 64 F)pl arr n out:Ya s(strlit "pl")pl ->FLOOKUP(locals s)(strlit "txs")=Some(YRd arr n) ->w2n pl+136<dimword 64 -> (0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->Ymgn(memory s)arr n ->evaluate(Yc9Q,s)=(Some(panSem.Return out),t) ->exists u,memory u(pl+n2w 32)%w=panSem.Word arr/\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\Ymgn(memory u)arr n/\ (forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s/\globals u=globals s/\ evaluate(Yc9V,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(YcV _ _ _ _ _ _ E)as(b&Put&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(u&Save&End).
destruct(Ybm _ _ _ _ Put)as(Lb&Gb);destruct(Ybm _ _ _ _ Save)as(Lu&Gu).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr))by(cbn[eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite Lb,Tx;reflexivity).
destruct(YbQ s b _ _ _ _(Ybg s(strlit "pl")pl(n2w 32)P)F0 Put)as(_&W0&R0).
destruct(YbQ b u _ _ _ _(Ybg b(strlit "pl")pl(n2w 40)Pb)F1 Save)as(_&W1&R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a)by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
refine(Ymgq _ _ _ _ Sizes _);intros j J;rewrite Frame;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;unfold YmO in Eq;rewrite !Yo in Eq by lia;specialize(Apart ltac:(lia));lia.
Qed.
End Qemx.
Module Qemy.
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
Import QU QhS Qdc QaM QaX Qa3 Qax Qa6 Qad Qam Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN QaI QaD Qa1 Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ Qaa QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e Qa1 QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaI QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu.
Import QaIv QaLL Qemd Qemx.
  Definition Ymi7(mem:word 64->word_lab 64)(pl hp scratch:word 64):=w2n scratch+32<=w2n pl/\w2n pl+136<=w2n hp/\Yc94 mem pl 24/\Yc94 mem pl 56/\Yc94 mem pl 72/\ exists txs ntx,mem(pl+n2w 32)%w=panSem.Word txs/\mem(pl+n2w 40)%w=panSem.Word(n2w ntx) /\ntx<=2^32/\ (0<ntx ->w2n scratch+32<=w2n txs) /\w2n txs+16*ntx<=w2n hp/\Ymgn mem txs ntx.
Definition Ymi8(mem:word 64->word_lab 64)(si ch scratch:word 64):=w2n scratch+32<=w2n si/\w2n si+40<=w2n ch/\exists pl rq n,mem(si+n2w 0)%w=panSem.Word pl/\ mem(si+n2w 16)%w=panSem.Word(n2w n) /\n<=2^32/\mem(si+n2w 32)%w=panSem.Word rq/\ w2n scratch+32<=w2n rq/\w2n rq+80<=w2n ch/\Yc7F mem rq/\Ymi7 mem pl ch scratch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM Qgn QaN Qdc QaI Qbe Qam QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIO QZJ QaJ4 QaJ3 QaLC QaIv QgX.
Import lemmas.
Theorem Ymi9 {F}(s t:state 64 F)pl hp scratch arr n len bal wd out:code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->Yc94(memory s)pl 24 ->memory s(pl+n2w 32)%w=panSem.Word arr ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n hp ->Ymgn(memory s)arr n ->evaluate(Yc9V,s)=(Some(panSem.Return out),t) ->out=ValWord pl/\globals t=globals s/\Ymi7(memory t)pl hp scratch.
Proof.
intros Code P L B W Ord Cap Low Room(extra&Bound&Word)Ptr Count N Sep Span Sizes E.
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YcIz s t pl len bal wd out Code P L B W Fit E)as(Out&G&WCount&BCount&Keep).
split;[exact Out|];split;[exact G|];split;[exact Low|];split;[exact Room|].
assert(Early:forall off,off<48 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w)by(intros off H;apply Keep;left;rewrite Yo by lia;lia).
split;[exists extra;rewrite Early by lia;auto|].
split;[exists(w2n(bal-wd)%w/44);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.le_trans with(m:=w2n bal-w2n wd);[apply N.div_le_upper_bound;lia|lia]|exact WCount]|].
split;[exists(w2n(len-bal)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact BCount]|].
exists arr,n;rewrite !Early by lia;split;[exact Ptr|];split;[exact Count|];split;[exact N|];split;[intros Pos;specialize(Sep Pos);lia|];split;[exact Span|].
refine(Ymgq _ _ _ _ Sizes _);intros j J;rewrite Keep;[reflexivity|right].
unfold YmO;rewrite Yo by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM Qgn QaN Qdc QaI Qbe Qam QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIO QZJ QaJ4 QaJ3 QaLC QaIv QgX.
Import lemmas.
Import QaGQ QJ Qae QaGi Qad QQ QaGM.
Import QaLE.
Theorem YmiA {F}(start s t:state 64 F)pl hp scratch base lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start Ybyv s ->Yn s hp ->w2n hp<=w2n Yy ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->Yc94(memory s)pl 24 ->evaluate(Ybyv,s)=(Some(panSem.Return out),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\out=ValWord pl/\Ymi7(memory t)pl fin scratch.
Proof.
intros Ms M Site H Hi Low Room P Base Lo W B L O1 O2 Cap(extra&Bound&Extra)E.
pose proof(YcJ1(w2n hp)s t _ M ltac:(exists hp;split;[exact H|lia])E I)as(fin&Hp&Final).
destruct(Ymi5 s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Ymi6 b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
assert(Early:memory u(pl+n2w 24)%w=panSem.Word(n2w extra)).
{ rewrite Untouched;[rewrite(Frame start Ms Site ltac:(lia));[exact Extra|rewrite Yo by lia;lia]| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
pose proof(Inherit(strlit "pl")pl ltac:(discriminate)P)as Pu.
pose proof(Inherit(strlit "len")len ltac:(discriminate)L)as Lu.
pose proof(Inherit(strlit "o_bal")bal ltac:(discriminate)B)as Bu.
pose proof(Inherit(strlit "o_wd")wd ltac:(discriminate)W)as Wu.
pose proof(proj1(proj2(YcIz u last pl len bal wd out C Pu Lu Bu Wu Fit End)))as G.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord fin))in Hp.
rewrite<-Gl,G,Gu,Top in Hp;injection Hp as<-.
destruct(Ymi9 u last pl top scratch arr n len bal wd out C Pu Lu Bu Wu O2 Cap Low ltac:(lia)ltac:(exists extra;auto)Ptr Count ltac:(lia)Sep(proj1 Space)Lens End)as(Out&_&Hash).
exists top;split;[unfold Yn;rewrite<-Gl,G,Gu;exact Top|];split;[lia|];split;[exact Out|rewrite<-Mem;exact Hash].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM Qgn QaN Qdc QaI Qbe Qam QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIO QZJ QaJ4 QaJ3 Qa1 QaIQ QaGV QaGS QaGN QaIU QJ QaJ6 QaD QQ QaLA QaLE Qae Qad QaIv Q0F QaGQ QG.
Import lemmas.
Import QaLF.
Definition YmiB {F}(t:state 64 F)pl scratch out:=exists fin,Yn t fin/\w2n fin<=w2n Yy/\ out=ValWord pl/\Ymi7(memory t)pl fin scratch.
Theorem YmiC {F}(start s t:state 64 F)hp hash pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start Yc9e s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->evaluate(Yc9e,s)=(Some(panSem.Return out),t) ->YmiB t pl hash out.
Proof.
intros Ms M Site H Hi Low Room P Base X Lo W B L A C D Cap E.
destruct(YaE YcJ4 _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YOO s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(YcV _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(YcV _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybm _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybm _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(YbQ b z _ _ _ _(Ybg b _ _(n2w 24)Pb)V Count)as(_&Written&_).
assert(R:reached QG.entry_call start Ybyv z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
refine(YmiA start z t pl hp hash base lo wd bal len out Ms(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))R ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Low Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap _ Run).
exists(w2n(lo-extra)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact Written].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM Qgn QaN Qdc QaI Qbe Qam QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIO QZJ QaJ4 QaJ3 Qa1 QaIQ QaGV QaGS QaGN QaIU QJ QaJ6 QaD QQ QaLA QaLE Qae Qad QaIv Q0F QaGQ QG.
Import lemmas.
Import QaLF.
Import QaLG.
Definition YmiD keys(p:prog 64):=forall F(start s t:state 64 F)hp hash scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->YcJ6 s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->YmiB t pl hash out.
Lemma YmiE:YmiD Yc9c Yc9d.
Proof.
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(YcJ7 s Yc9c Vars)as Ready.
destruct(YcIu start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(YmiC start u t hp hash pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap Run);apply T,Ready;cbn;auto.
Qed.
Lemma YmiF keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->YmiD(key::keys)p ->YmiD keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yxx _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcJ6 b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaT|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaT|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp hash scratch pl base len out Ms M R H Hi Low Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap New Tail).
Qed.
Theorem YmiG:YmiD[]YcJB.
Proof.
do 4(apply YmiF;[discriminate|discriminate|discriminate|]).
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
apply(YmiE F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn[Yc9c List.In]in*;tauto.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM Qgn QaN Qdc QaI Qbe Qam QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIO QZJ QaJ4 QaJ3 Qa1 QaIQ QaGV QaGS QaGN QaIU QJ QaJ6 QaD QQ QaLA QaLE Qae Qad QaIv Q0F QaGQ QG.
Import lemmas.
Import QaLF QaLG QeA.
Import QaLH.
Lemma YmiH a e p:YmiD[]p ->YmiD[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap _ E.
destruct(YcV _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybm _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp hash scratch pl base len out Ms(YI _ _ _ _ Put M)R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma YmiI:YmiD[]YcJH.
Proof. apply YmiH,YmiH,YmiG. Qed.
Theorem YmiJ {F}(start s t:state 64 F)hp hash scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcJE s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YcJE,s)=(Some(panSem.Return out),t) ->YmiB t hp hash out.
Proof.
intros Ms M Site H Hi Low Sc Fit P L Cap E.
destruct(YaE YcJF YcJG _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YOO s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcJG s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybc _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(Yaod _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yn s ptr)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yab hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcJH b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(YmiI F start b last top hash scratch hp base len out Ms(YI _ _ _ _ Call M)Rb); [unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaT|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM Qgn QaN Qdc QaI Qbe Qam QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIO QZJ QaJ4 QaJ3 Qa1 QaIQ QaGV QaGS QaGN QaIU QJ QaJ6 QaD QQ QaLA QaLE Qae Qad QaIv Q0F QaGQ QG.
Import lemmas.
Import QaLF QaLG QeA QaLH QgX.
Lemma YmiK mem mem' pl hp hp' scratch scratch':Ymi7 mem pl hp scratch ->w2n hp<=w2n hp' ->w2n scratch'<=w2n scratch -> (forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n hp ->mem' a=mem a) ->Ymi7 mem' pl hp' scratch'.
Proof.
intros(Low&Room&X&W&B&arr&n&A&Nw&Small&Sep&Span&Sizes)H S Frame.
assert(Field:forall off,off+8<=136 ->mem'(pl+n2w off)%w=mem(pl+n2w off)%w).
{ intros off F;apply Frame;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Count:forall off,off+8<=136 ->Yc94 mem pl off ->Yc94 mem' pl off).
{ intros off Bound(x&Xb&Xv);exists x;rewrite Field by exact Bound;auto. }
split;[lia|];split;[lia|];split;[apply(Count 24);[lia|exact X]|];split;[apply(Count 56);[lia|exact W]|];split;[apply(Count 72);[lia|exact B]|].
exists arr,n;rewrite !Field by lia;split;[exact A|];split;[exact Nw|];split;[exact Small|];split;[intros P;specialize(Sep P);lia|];split;[lia|].
refine(Ymgq _ _ _ _ Sizes _);intros j J;rewrite Frame;[reflexivity| |];unfold YmO;rewrite Yo by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
End Qemy.
Module Qemz.
Import Qemy.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM Qgn QaN Qdc QaI Qbe Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QaD QQ Qae Qad QG.
Import lemmas.
Import QaLH QaLI QaGX QJP QaGt Qac Qa2 Qag ProtectedGlobal.
Import QaLJ.
Theorem YmiL {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YQH s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Y8D=Some[ValWord raw;ValWord n] ->evaluate(YQH,s)=(Some(panSem.Return ret),t) ->exists u last hp,reached QG.entry_call start YbzD u/\evaluate(YbzD,u)=(Some(panSem.Return ret),last) /\ memory t=memory last/\globals t=globals last/\Yn u hp/\w2n hp<=w2n Yy/\Ya u(strlit "si")si/\ FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl/\Ymi7(memory u)pl hp(Y3e pl) /\ (forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJM _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Y3e pl)+32=w2n pl)by(apply YcJL;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YmiJ start entry z pl(Y3e pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcV _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybg inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbQ inst u _(loc "pl")si pl Dest(YaT _ _ _)Put)as(_&W&Rest).
destruct(Ybm _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbN(strlit "ssz_offs")_(YbK(strlit "ssz_offs")6)YcJE eq_refl entry z _(proj1 Ms)Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold Yn;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold Ya;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(YmiK(memory z)_ pl hp hp(Y3e pl) (Y3e pl)Layout ltac:(lia)ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n)in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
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
Import QN QT QU QaM Qdc Qbe Qam QJ QQ QaZ QaX QG Qae Qad QaLI QaLJ QaGX QaGt QaGr QaS QaGi Qda Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YmiM {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YQH s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Y8D=Some[ValWord raw;ValWord n] ->evaluate(YQH,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\memory t si=panSem.Word pl/\Ymi7(memory t)pl fin(Y3e pl).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E.
destruct(YmiL start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap A E)as(u&last&hp&At&Run&Mem&Gl&Hu&Bound&Siu&Su&Word&Layout&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Floor:YaK(w2n hp)(globals last)).
{ exact(Yps _(YsV(w2n hp))_(decoder_heap_sound(w2n hp))YbzD ltac:(vm_compute;reflexivity)u last _ Mu ltac:(exists hp;split;[exact Hu|lia])Run Logic.I). }
destruct Floor as(fin&Hfin&Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(Yc0O F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1(proj2 Layout))as PlRoom.
exists fin;split;[unfold Yn;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(Yc0T start u last si ret At Siu Run)|].
rewrite Mem;split;[rewrite Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(YmiK(memory u)_ pl hp fin(Y3e pl)(Y3e pl)Layout ltac:(lia)ltac:(lia)).
intros a Above Fit;rewrite YcJL in Above by lia;apply Keep;[lia|exact Fit|right;lia].
Qed.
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
Import QN QT QU QaM Qdc Qbe Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGr Qae QaGi Qda QaS Qac QJP QaGX QaN QaI Qa2 QaL7 QaL8 QaL9 QaIW QaIf QaLI QaLJ.
Import lemmas.
Theorem YmiN {F}(start s t:state 64 F)si pl scratch hash np lo vh rq len ret:mapped start ->reached QG.entry_call start YQH s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->Ya s(strlit "np")np ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->w2n lo<=w2n vh ->w2n vh<=w2n rq ->w2n rq<=w2n len ->w2n len<=2^32 ->evaluate(YQH,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymi8(memory t)si fin hash.
Proof.
intros M Site Si H Sc Gap Low Room Hi Np Lo Vh Rq Len A B C Cap E.
assert(Args:extra.OPT_MMAP(eval s)Y8D=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]).
{ cbn[Y8D extra.OPT_MMAP loc eval];rewrite Np,Lo,Vh;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Bound:w2n(vh-lo)%w<=2^32)by(rewrite word_sub_w2n by(apply WORD_LS;lia);lia).
destruct(YmiM start s t si pl scratch(np+lo)%w(vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)as(fin&Hfin&High&Out&Obj&Layout).
destruct(YmiL start s t si pl scratch(np+lo)%w(vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)as(u&last&hp&At&Run&Mt&Gt&Hu&Hcap&Siu&Su&Ptr&Initial&Vars).
assert(K:forall k w,k<>strlit "pl" ->Ya s k w ->Ya u k w)by(intros k w Diff;unfold Ya;rewrite Vars by exact Diff;auto).
destruct(YcIs start u last si vh rq ret M At Siu(K(strlit "o_vh")_ ltac:(discriminate)Vh) (K(strlit "o_rq")_ ltac:(discriminate)Rq)B ltac:(lia)ltac:(pose proof(w2n_lt pl);lia)Run)as(n&c&z&Size&Max&Stage&Tail&Gz&Mz&Stored&Gc&Vc).
assert(Values:forall k w,k<>strlit "nvh" ->k<>strlit "pl" ->Ya s k w ->Ya c k w)by(intros k w N P Word;unfold Ya;rewrite Vc by exact N;apply K;assumption).
assert(ArgRq:extra.OPT_MMAP(eval c)YcIo=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]).
{ cbn[YcIo extra.OPT_MMAP loc eval];rewrite(Values(strlit "np")_ ltac:(discriminate)ltac:(discriminate)Np), (Values(strlit "o_rq")_ ltac:(discriminate)ltac:(discriminate)Rq),(Values(strlit "nlen")_ ltac:(discriminate)ltac:(discriminate)Len);change(Some[ValWord(np+(rq+n2w 0))%w;ValWord(len-rq)%w]=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(proj1(proj2 Initial))as PlRoom.
destruct(YcIq start c z si hp scratch(np+rq)%w(len-rq)%w n ret Yc7F ltac:(intros m m' ptr T Keep;apply(Yc7o _ _ _ T);intros off Row;apply Keep;destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia)ltac:(intros en end0 rv Map Hp Sc0 P L Call;exact(YcIt en end0 scratch hp(np+rq)%w(len-rq)%w rv Map Hp Sc0 ltac:(lia)Hcap P L ltac:(rewrite word_sub_w2n by(apply WORD_LS;lia);lia)Call))M Stage(Values(strlit "si")_ ltac:(discriminate)ltac:(discriminate)Si)ltac:(unfold Yn;rewrite Gc;exact Hu)ltac:(rewrite Gc;exact Su)Gap ltac:(lia)Hcap Stored ArgRq Tail)as((top&Top&TopFit) &Nvh&Rp&Table).
unfold Yn in Hfin;rewrite Gt,<-Gz,Top in Hfin;injection Hfin as<-.
exists top;split;[unfold Yn;rewrite Gt,<-Gz;exact Top|];split;[exact High|];split;[exact Out|].
split;[exact Low|];split;[lia|];exists pl,hp,n;rewrite(proj1 WORD_ADD_0);split;[exact Obj|];rewrite Mt,<-Mz;split;[exact Nvh|];split;[lia|];split;[exact Rp|];split;[lia|];split;[lia|];split;[exact Table|].
rewrite Mz,<-Mt;refine(YmiK _ _ pl top top(Y3e pl)hash Layout ltac:(lia)_ ltac:(intros;reflexivity));pose proof(YcJL pl ltac:(lia));lia.
Qed.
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
Import QN QT QU QaM Qdc Qbe Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac QaD QJP Qad QaN Qae QaHB QaL4 QaHX QaHA QaJ8.
Theorem YmiO {F}(start s t:state 64 F)scratch hash si p len(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc1R s ->Yn s si ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->evaluate(Yc1R,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymi8(memory t)si fin hash.
Proof.
intros M Site H Sc Gap Low Hi P L Fit Cap E.
destruct(Yc1S start s t scratch p len si limit ret M Site Sc H P L Fit E)as(u&R1&E1&G1&P1&L1&Fit1).
destruct(YcIj start u t scratch(p+n2w 2)%w(len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn;rewrite G1;exact H)P1 L1 Gap Hi Fit1 E1)as(a&t2&wit&R2&E2&D2&G2&Pa&O&W&Fit2).
destruct(Yc3L start a t2 scratch(p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn;rewrite G2,G1;exact H)Pa O W Gap Hi E2)as(b&t3&R3&E3&D3&G3&Room&Top&Sib&Np&NL).
destruct(Yc1Q start b t3 si((p+n2w 2)+n2w 16)%w(wit-n2w 16)%w ret R3 Sib Np NL E3)as(o&t4&lo&vh&rq&R4&E4&D4&G4&Sio&Npo&NLo&Lo&Vh&Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(Yc9j start o t4 scratch lo vh rq(wit-n2w 16)%w ret M R4 So ltac:(pose proof(w2n_lt si);lia)Lo Vh Rq NLo E4)as(c&R5&E5&L5&G5&A&B&C).
assert(K:forall k w,Ya o k w ->Ya c k w)by(intros k w;unfold Ya;rewrite L5;auto).
set(pl:=Yab si(n2w 96))in*.
destruct(YmiN start c t4 si pl scratch hash((p+n2w 2)+n2w 16)%w lo vh rq(wit-n2w 16)%w ret M R5(K _ _ Sio)ltac:(unfold Yn;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite G5;exact So)Gap Low Room Top(K _ _ Npo)(K _ _ Lo)(K _ _ Vh)(K _ _ Rq)(K _ _ NLo)A B C ltac:(lia)E5)as(fin&Hp&CapF&Out&Hash).
pose proof(eq_trans D2(eq_trans D3 D4))as Final;exists fin;split;[unfold Yn;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|].
split;[exact CapF|];split;[exact Out|rewrite(f_equal fst Final:memory t=memory t4);exact Hash].
Qed.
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
Import QN QT QU QaM Qdc Qbe Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac QaD QJP Qad QaN Qae QaHB QaL4 QaHX QaHA QaJ8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaGe QfS Qa01 QaGz QJP QwZ.
Import QaLO.
Theorem YmiP input(start s t:state 64 HostMemory)base scratch hash ret:mapped start ->reached QG.entry_call start YQE s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YQE,s)=(Some(panSem.Return ret),t) ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymi8(memory t)si fin hash.
Proof.
intros M R Hp Sc Low Hash Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YbzV input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(YcJV _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YmiO start en end_ scratch hash si base(n2w(LENGTH input))si ret M EndR Hnew(eq_trans Snew Sc)ltac:(lia)ltac:(lia)Limit eq_refl eq_refl ltac:(unfold YyM in Space;lia)ltac:(change(w2n Yy)with 2952790016 in Limit;lia)Run)as(fin&HpFin&Bound&Out&Layout)end.
exists fin;split;[change(Yn last fin);unfold Yn;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
split;[exact Bound|];split;[exact Out|change(Ymi8(memory last)si fin hash);rewrite(f_equal fst Mem:memory last=memory end_);exact Layout].
Qed.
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
Import QN QT QU QaM Qdc Qbe Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac QaD QJP Qad QaN Qae QaHB QaL4 QaHX QaHA QaJ8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaGe QfS Qa01 QaGz QJP QwZ QaLO QaH2 Qa39 QaF3 Qke Qls QrZ.
Theorem YmiQ input(start s t:state 64 HostMemory)base scratch hash ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymi8(memory t)si fin hash.
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Y6n YQE s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YQE a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0x(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(YmiP input start a t base scratch hash ret M Ra ltac:(unfold Yn;rewrite(Yc0w s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0w s a _(proj1 Ms)Pre);exact Sc)Gap Low Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YmiR input(start s t:state 64 HostMemory)base scratch hash:mapped start ->reached QG.entry_call start Yga s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yga,s)=(None,t) ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\Ya t(strlit "si")si/\Ymi8(memory t)si fin hash.
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yga in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ YbrL L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(YmiQ input start en u base scratch hash rv M At Hp Sc Gap Low Fit Al O H Dom Run)as(fin&Hz&Bound&Eq&Layout);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply YaT|exact Layout].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y5A Ya1a);[reflexivity|exact E].
Qed.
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
Import QN QT QU QaM Qdc Qbe Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac QaD QJP Qad QaN Qae QaHB QaL4 QaHX QaHA QaJ8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaGe QfS Qa01 QaGz QJP QwZ QaLO QaH2 Qa39 QaF3 Qke Qls QrZ QaH8 QaH9 QaH7 QaH6 Qah Qaw QuU Qo8 Quy Qbp QaHg QaHf Qag Qa2 QaZ.
Local Opaque guestAst evaluate_decls.
Theorem YmiS input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga s ->evaluate(Yga,s)=(None,t) ->exists base scratch fin,Yn s base/\w2n scratch+32<=w2n base/\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\Yn t fin/\w2n fin<=w2n Yy/\ let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\Ymi8(memory t)si fin scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Yc1E start s Yga M Base(Yc17 _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc1O start s Yga M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1N HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybrg _ _ _ D))).
destruct(Yc3s start s Yga M Base(Yc3q _ _ D)eq_refl At)as(hash&Sh&h&Hh&Floor&_).
rewrite Hp in Hh;injection Hh as<-.
destruct(YmiR input start s t base scratch hash M At Hp Sc Low Floor Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajk _ _ _ _ At)(YamI guestAst _ s0 D))Run)as(fin&Ht&Bound&Si&Hash).
destruct length_path_checks as(_&Post&_).
assert(Keep:FLOOKUP(globals t)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk"))by(exact(Yap _ _ Post(Yga,s) (proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run)).
exists base,hash,fin;split;[exact Hp|];split;[exact Floor|];split;[exact(eq_trans Keep Sh)|];auto.
Qed.
End Qemz.
Module QenA.
Import Qemd Qemy Qemz Qemh.
  Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw.
Import QaLL.
Lemma YmiT mem pl lo hi scratch:w2n lo<=w2n hi ->Ymi7 mem pl lo scratch ->Ymi7 mem pl hi scratch.
Proof.
intros Le(Sc&Gap&A&B&C&txs&n&P&Nw&Cap&Low&Room&Sizes);split;[exact Sc|];split;[lia|];split;[exact A|];split;[exact B|];split;[exact C|].
exists txs,n;repeat split;try assumption;lia.
Qed.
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
Import QN QT QU Qaa QaM Qdc QJ QQ Qad Q1Z Q09 Q4e QaX Q0F QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa QaGv QaGu QaGw QaM Qgn QaGb QaGc Qac QJP Qad Qae QaGd QaGY QaGW Qaa QaGO QZJ Q0F QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaH0 QaGz QJP QaH3 QaH2 Qke QaHb QaH8 QaH5 Qah Qaw Qbp QaHg QaHf QaHx QaLL QaIg QaII QwZ QaIv.
Import QaUk.
Lemma YmiU mem si lo hi scratch:w2n lo<=w2n hi ->Ymi8 mem si lo scratch ->Ymi8 mem si hi scratch.
Proof. intros Gap(S&H&pl&rq&n&Ptr&V&N&R&Sr&Gr&Counts&P);split;[exact S|];split;[lia|].
exists pl,rq,n;split;[exact Ptr|];split;[exact V|];split;[exact N|];split;[exact R|];split;[exact Sr|];split;[lia|];split;[exact Counts|];exact(YmiT _ _ _ _ _ Gap P).
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP Qaa QU.
Import asm.
Import QwZ QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn Qdps Qdpt.
Import Qemq.
Lemma YmiV {F} (origin start s:state 64 F)hp n txs scratch:FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->Ymgn(memory s)txs n ->reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc8a s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->Ya s(strlit "txs")txs ->w2n txs+16*n<=w2n hp ->towards Yc8a s->Qemh.spanned origin.
Proof. intros Sc Safe Low Spans Whole M Site H Lo Hi Nw Cap Tx Fit E.
destruct(YJ9 payload_hash_body start s(strlit "m2")Yc8Z hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Yld9 payload_hash_body start b(strlit "roots")(Yc8V "ntx")Yc8Y(n*32+32)hp Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc8b b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
assert(Site2:reached payload_hash_body start Yc8X en)by exact Inside.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Inside))as Key.
assert(Me:memory en=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(R:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
change(w2n Yy)with 2952790016 in Limit.
exists en,n,txs,hp,scratch;split;[exact(QY.reached_trans _ _ _ _ _ _ Whole Inside)|].
split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|].
split;[lia|]. split;[apply Kept;congruence||discriminate|]. split;[exact R|].
split;[exists(Yab hp(n2w(n*32+32)));split;[exact Next|change(w2n Yy)with 2952790016;lia]|].
split;[exact(eq_trans Key Sc)|]. split;[exact Safe|]. split;[exact Low|]. split;[exact Fit|]. split;[lia|rewrite Me;exact Spans].
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP Qaa QU.
Import asm.
Import QwZ QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp.
Import QaIr QaIs QaIt QaIu QdpU QaIv QaIq Qdps Qemq Qdpw.
Import Qemr.
Lemma YmiW {F}(origin start s:state 64 F) (ch:word 64)pl txs n scratch:FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->Ymgn(memory s)txs n ->reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaK(w2n ch)(globals start) ->reached payload_hash_body start Y4i s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n txs+16*n<=w2n ch ->towards Y4i s ->Qemh.spanned origin.
Proof.
intros Sc Safe Low Spans Whole Lo M Floor At P Tx Count Cap Fit E.
assert(Heap:YaK(w2n ch)(globals s)).
{ refine(YnQ payload_hash_body start _(proj1 M)_ Yc8k tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(tx_path_bound payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(YmiV origin start b hp n txs scratch Sc Safe Low ltac:(rewrite(f_equal fst Data:memory b=memory s);exact Spans)Whole M Inside Hb ltac:(lia)Hi Bn Cap Btx ltac:(lia)Run).
Qed.
Theorem YmiX {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Ymi7(memory s)pl hp scratch ->towards payload_hash_body s ->Qemh.spanned origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YldD s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc96 s b hp scratch pl)as Cell1.
exact(YmiW origin s b hp pl txs ntx scratch Sc Safe TLow ltac:(refine(Ymgq _ _ _ _ Sizes _);intros j J;specialize(TLow ltac:(lia));apply W1;unfold YmO;rewrite Yo by(pose proof(w2n_lt hp);lia);[lia|right;lia])Whole Lo M Floor At Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap TFit Body).
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP Qaa QU.
Import asm.
Import QwZ QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaLL QdpV QaUk Qdps Qdpt Qemr.
Import Qems.
Lemma YmiY {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc7w s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Ymi7(memory s)pl hp scratch ->towards Yc7w s ->Qemh.spanned origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc7q 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc7x s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(YmiX origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YmiZ {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin YUd s ->2701131776<=w2n ch ->mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Ymi8(memory s)si ch scratch ->towards YUd s ->Qemh.spanned origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc7w Yc7v).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YJ9 YUd s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yld9 YUd s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yab ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(Yld7 Yc7w Yc7v c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys YUd s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc7w c).
{ eapply reached_child;[exact(QY.reached_trans _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(YmiY origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YmiT _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem Ymia {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Ymi8(memory s)si hp scratch ->towards payload_hash_call s ->Qemh.spanned origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Ycgo _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(YmiZ origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag QfR QaS Qac QaP Qaa QU.
Import asm.
Import QwZ QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qh7 Qae.
Import alignment.
Import Qag QfR QaS Qac QaP Qaa QU.
Import asm.
Import QwZ QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qaw Qbp QaHb QaHe QdpR QaHc QaHd Qpa Qfj.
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
Import QN QT QU Qdc QJ QQ Q1Z Q09 Q4e QaX QG QaGa QaGv QaGu QaGw QaM Qgn QaGb QaGc Qac QJP Qad Qae QaGd QaGY QaGW Qaa QaGO QZJ Q0F QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaH0 QaGz QJP QwZ QaH3 QaH2 Qke QaHb QaH8 QaH5 Qah Qbp QaHg QaHf Qag QaUk QdpS QaLL QaIv QaII QdpT QaS QaHe QaHd QaHc QaUo QaUm QdpW QdpX Qaw QY Qdps Qdpt Qems Qdpz Qdon QaIk.
Local Opaque evaluate Yi guestAst evaluate_decls.
Import Qemt.
Theorem Ymib input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YMl u ->Qemh.spanned(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Qdpz.main_crosses_decoder HostMemory _ start _ u YMl M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YmiS input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(Yld9 YnX c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached YnX c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(Yld7 payload_hash_call Ya1l h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yab fin(n2w 32))).
{ pose proof(Ycgz start d M(Yac _ _ _ D)At)as Ad.
pose proof(Qaw.YbLK d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(Ych2 _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yn in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(Ymia start h si fin(Yab fin(n2w 32))scratch(reached_trans _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab fin(n2w 32)));lia)ltac:(rewrite Mem;apply(YmiU _ _ fin);[lia|exact Layout])Hash).
Qed.
End QenA.
Module QenB.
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
Import Qe7 QT QN QQ QdL QdKN QJ QaM QdPW.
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
Import QT Qbf QQ QN QbQ QbZ.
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
Import QG QgV QN QT QQ QJ Qah QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QdPX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe7 QbZ QT QN QQ QdX Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ QcM Qdoz QdpA Qdon QdpI QdpN Qgf Qaw Qah Qemw Qemh QenA.
  Import QdpO QdpP QmF Qemu Qemv.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some Qemh.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match region_quote Ymhq thin_loop_fee(YaN fast_leaves)payload with Some n=>n|None=>0 end.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",Qemv.total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Definition thin_merkle:N:=Eval vm_compute in match Ydp(YaN thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Print thin_merkle.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start Y9k u ->Qemh.spanned start.
Lemma tx_loop_reached:YbY QG.entry_call start Y9k Qemh.fee.
Proof. intros u r t k At;exact(Qemh.tx_priced start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:YbY QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y2t Ymhq thin_loop_fee _(reached QG.entry_call start) (fun _=>true)_(leaves_reached _ start)_ _ _ _ _).
- intros;eapply reached_child;eassumption.
- generalize payload;fix IH 1;intro p;destruct p;cbn[region_checks];destruct(Ymhq _)eqn:E;try solve[apply Ydy;eapply Ymhr;exact E|exact I|apply IH|split;apply IH].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
- repeat split;intros price P.
+assert(E:price=Qemh.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
+apply Ydy;change(leaf_loop_fee(Ykv3 YlcY) (loop_part YlcY)=Some price)in P.
exact(root_loop(Ykv3(site Ykv2 payload))_(Ykv4(site Ykv2 payload))_ price Ykur(proj2(proj2(proj2 Ykv5)))P).
- vm_compute;reflexivity.
Qed.
Lemma thin_env:YhX QG.entry_call start(YaN thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaN,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkvQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydy,Qemv.requests_work. }
apply Ydy;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YbY QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yac _ _ _ D)as B.
refine(YMX _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>Ymib input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End QenB.
Module QenC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgr QaX8 Qa7 QJ QgD QaO QcZ Qaj QT QN QU Qdb QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZ6.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->follows_route Ycwr YeH s Yyo h ->YcoS h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YcoX,Ycwr in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yg4 _ _ _ ReadN)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(YcoV entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(Ygp _(@YhH F)Y54 eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybf(strlit "si")Y54 eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import SourceSemantics.
Import GasLimit.
End QenC.
Module QenD.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgr QaX8 Qa7 QJ QaW QG QgD QT QN QU Qdb QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QaX7 QenC QcC QaIk Qdx.
Import extra.
Definition Ymic:=Seq Y54(Seq panLang.Skip Yyo).
Definition Ymid:=[seq_second;declaration_tail;declaration_tail;declaration_tail].
Definition Ymie(p:prog 64):bool:=match p with|While(Cmp Less _(Var Local k)) (Seq(If _(Raise _ _)_)_) =>bool_decide(k=strlit "ntx") |_=>false end.
Definition Ymif(p:prog 64):=match p with Seq a _=>Ymie a|_=>false end.
Lemma parents:unique_route Ymid Ymif YeH Ymic/\ YeM(Yjw Ymie)QG.entry_call=[Ymic;Y54] /\ forallb(Yrn Ymie(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->eval s YcoP=Some(ValWord w)->w<>n2w 0 ->evaluate(YcoR,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc8K s "ntx" j n w Le Cap Is Ns G V)|].
pose proof(Yhx(strlit "i")YcoR 1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(Yhx(strlit "ntx")YcoR 0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma seed input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ymic h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 parents)C Root)as(st&Reach&Route).
destruct(YcoO input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Alloc&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
rename st into s. rename Route into Path. rename Num into Count.
rewrite checked_header_scan_shape in Path;unfold YcoX,Ymid in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yg4 _ _ _ ReadN)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
destruct P4 as[_<-].
exists n;split;[change(n<=4294967296);lia|]. unfold count;split;[|exists 0;split;[lia|]].
all:unfold s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QenD.
Module QenE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaX8 QJ Qaf QaW QG QgD QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QcC QaIk.
Import extra.
Import QenD.
Lemma Ymig {F} p q(s t:state 64 F):code s=Yi ->child_run p s q t ->Ymie q=true ->Yjw Ymie p=true.
Proof.
intros C Edge M;destruct Edge;try solve[exact M].
- cbn[Yjw];rewrite M;reflexivity.
- cbn[Yjw];rewrite M;apply orb_true_r.
- cbn[Yjw];destruct(negb _)in M;rewrite M;[reflexivity|apply orb_true_r].
- exfalso;assert(false=true)by(eapply(Yb32 Ymie(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- exfalso;assert(false=true)by(eapply(Yb32 Ymie(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- cbn[Yjw];rewrite M;reflexivity.
- cbn[Yjw];rewrite M;apply orb_true_r.
Qed.
Theorem Ymih input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Y54 h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(I:forall q v,reached QG.entry_call start q v ->q=Y54 ->exists n,n<=2^32/\count n v).
2:{ exact(I _ _ Root eq_refl). }
clear Root h. intros q v P.
induction P as[|p s q t At IH Edge];intro Eq.
- discriminate Eq.
- subst q.
pose proof(Ymig _ _ _ _(YJ _ _ C _ _ At)Edge eq_refl)as M.
pose proof(Yc3(Yjw Ymie)_ _ _ _ C At M)as Z.
rewrite(proj1(proj2 parents))in Z;destruct Z as[<-|[<-|[]]].
+change(child_run(Seq Y54(Seq panLang.Skip Yyo))s Y54 t)in Edge. inversion Edge;subst;exact(seed input ctxt s0 k _ D At).
+destruct(IH eq_refl)as(n&Cap&Ns&j&Le&Is).
change(child_run(While YcoP YcoR)s(While YcoP YcoR)t)in Edge.
inversion Edge;subst.
match goal with E:evaluate(YcoR,_)=(?r,_),K:?r=None \/_,G:eval _ YcoP=Some(ValWord ?w),V:?w<>_|- _=>destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);exists n;split;[exact Cap|split;[exact H|exists(j+1);split;[lia|exact J]]]end.
Qed.
End QenE.
Module QenF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaX8 QJ QG QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QaIk QQ.
Import extra.
Import QenD QenE Qbt Qap QaR Qbf Qah Qac.
Definition round_fee:=Eval vm_compute in match Ydp(fun _=>None)YcoR with Some n=>n|None=>0 end.
Lemma row_bound F:@Yb7 F YE YcoR round_fee.
Proof.
refine(Yeg(fun _=>None)_ _ _ _).
- intros f args p sh n D Bad;discriminate.
- vm_compute;reflexivity.
Qed.
Definition Ymii:=(YE Y54+round_fee)*4294967296.
Theorem length_price input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbY QG.entry_call start Y54(YE Y54+Ymii).
Proof.
intros D start s r t cost At Map Run Good W.
destruct(Ymih input ctxt s0 k s D At)as(n&Cap&Ns&j&Le&I).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
set(g:=YcoP). set(b:=YcoR).
unfold Ymii;eapply N.le_trans.
- refine(Yn7 YE g b(fun x l=>reached QG.entry_call start Y54 x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good cost W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(row_bound _(dec_clock x)z y h(path_mapped _ _ _ _ M Here)Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start Y54 y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(Decr&N1&I1).
exists(n-(i+1));split;[lia|split].
- change Y54 with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc8K x "ntx" i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;change(n<=4294967296)in Cap;lia.
Qed.
End QenF.
Module QenG.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX Qs1 QBz QBT QDJ QEB QdJ8 QdIm QbQ Qa4y Qmd Qa0B QtV QJ Qi2 QrO QaHG Qbf QdJ7 QdJe QdJN Qgf QdQe.
Import QdnO QtV QenF QaX8 Qemi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdnJ.headers_price else if(bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool then YaN enc_table f else if bool_decide(f=strlit "nodedb_build")then Some short_price else Ykz5 f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y2V(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yan1 si ph eb f.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YUB(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamm;intros t[= <-];unfold open_value,fast_pending,Yan1;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start: @YbY F root start(Yh guestFn_nodedb_build)short_price -> @YhX F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply Ydy;assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdnJ.headers_work F)as H;rewrite QdnJ.headers_checked in H;exact H. }
destruct((bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply Ydy;exact(YlYe F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact Db. }
intro H;apply Ydy;exact(YkzC F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static.
Definition scan_loop(_:exp 64)(_:prog 64):=Some Ymii.
Fixpoint scan_quote(env:mlstring->option open_cost) (p:prog 64):option open_cost:=Yaml(YE p) (match p with|Dec _ _ _ q=>scan_quote env q|Seq a b=>Yamk(scan_quote env a)(scan_quote env b) |If _ a b=>Yamj Yami(scan_quote env a)(scan_quote env b) |DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>Yamk(env f)(scan_quote env q) |panLang.Call _ f _=>env f|While g b=>option_map Y2V(scan_loop g b) |_=>Some(Y2V 0)end).
Theorem Ymij prices env callee:(forall f,YUB prices(env f)(callee f)) ->forall p,YUB prices(scan_quote env p)(normal_quote_using scan_loop callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply Yamn;try solve[exact(Yamm prices(Some 0))|apply Yamm|apply IH|apply Yamp;apply IH|apply Yamq;apply IH|apply Yamp;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply Yamp;[apply Calls|apply IH].
Qed.
Definition scan_rest:N:=1216778196200276403.
Local Transparent fast_static.
Example scan_structure:scan_quote fast_phase_open(Yh guestFn_run_attempt)=Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_cast_no_check(eq_refl(Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]))). Qed.
Theorem scan_affine vh si ph eb:normal_quote_using scan_loop(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(scan_rest+vh+si+ph+eb).
Proof.
pose proof(Ymij _ _ _(fast_phase_agree vh si ph eb)_ _ scan_structure)as Eq.
rewrite Eq;change(Some(scan_rest+(si+(ph+(vh+(eb+0)))))=Some(scan_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Opaque fast_static.
Theorem Ymik {F} root(start:state 64 F)vh si ph eb:YbY root start Y54(YE Y54+Ymii) ->YbY root start(Yh guestFn_nodedb_build)short_price ->YbY root start YyW vh ->YbY root start(Yh guestFn_state_init)si ->YbY root start(Yh guestFn_payload_header)ph ->YbY root start(Yh guestFn_execute_block)eb ->YbY root start(Yh guestFn_run_attempt) (scan_rest+vh+si+ph+eb).
Proof.
intros Loop Db Vh Si Ph Eb;refine(YVZ root start scan_loop(fast_phase_prices vh si ph eb)_ _ _ _(scan_affine vh si ph eb)).
2:{ unfold guestFn_run_attempt;cbv beta iota zeta delta[reached_loops Yh body];repeat split;intros j[= <-];exact Loop. }
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End QenG.
Module QenH.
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
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QAX.
Import list.
Import QuK Qqo Qi2 Qe4 QCo.
Import QJ Qe7 Qap QaO Qhz QaR Qpu Qc6.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Import QJ QcG QcM Qc6.
Section Credit.
Context {F:Type}.
Variables C Extra:N.
Variable root:prog 64.
Variable start:state 64 F.
  Definition credits(p:prog 64) (b:N):=forall s,reached root start p s ->mapped s ->has_heap s ->forall v t k,evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YE p s=Some k ->k+C*room t+C*Extra<=b+C*room s/\has_heap t.
Lemma Ymil key sh f args q a b: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ybv C root start body a) ->credits q b ->credits(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s Re M H v0 t k E W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Ybv C root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try discriminate E.
destruct(andb _ _)eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as -> <-;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)v0 y h Qe Hw)as(X2&Z2);change(room entry)with(room z)in X2 end.
injection W as<-.
lazymatch goal with|-context[room ?w]=>change(room w)with(room y)end.
split;[nia|exact Z2].
Qed.
Lemma Ymim p q a b:falls_through p=true ->Ybv C root start p a ->credits q b ->credits(Seq p q) (1+(a+b)).
Proof.
intros Fall P Q s Re M H v t k E0 W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E0 as ->_;exact(False_rect _(YiD p Fall _ _ _ L)).
- destruct(YaB YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E0 Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+C*room t+C*Extra<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
  Section Chain.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable is_rest:prog 64 ->bool.
Hypothesis YNS:forall p n,plain p=Some n ->YbY root start p n.
Hypothesis YIK:YhX root start prices.
Hypothesis rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybv C root start body n.
Fixpoint chain fuel(p:prog 64):option(N*prog 64):=match fuel with O=>None|S fuel=>if is_rest p then Some(0,p)else match p with|Seq a b=>if falls_through a then match rate_quote plain prices rate 400%nat a,chain fuel b with Some x,Some(y,r)=>Some(1+(x+y),r)|_,_=>None end else None|DecCall _ _ f _ b=>match YkVQ prices rate f,chain fuel b with Some x,Some(y,r)=>Some(YE p+(x+y),r)|_,_=>None end|_=>None end end.
Lemma Ymin fuel:forall p n r m,chain fuel p=Some(n,r) ->credits r m ->credits p(n+m).
Proof.
induction fuel as[|fuel IH];intros p n r m Q R;[discriminate Q|cbn[chain]in Q].
destruct(is_rest p);[injection Q as<- <-;rewrite N.add_0_l;exact R|].
destruct p;try discriminate Q.
- destruct(falls_through p1)eqn:Fall;[|discriminate Q].
destruct(rate_quote plain prices rate 400%nat p1)as[x|]eqn:X;[|discriminate Q].
destruct(chain fuel p2)as[[y r0]|]eqn:Y;[|discriminate Q].
assert(Hn:n=1+(x+y))by congruence;assert(Hr:r=r0)by congruence;subst n r.
replace(1+(x+y)+m)with(1+(x+(y+m)))by lia.
exact(Ymim _ _ _ _ Fall(YkVR C plain prices rate root start YNS YIK rate_ok _ _ _ X)(IH _ _ _ _ Y R)).
- destruct(YkVQ prices rate _)as[x|]eqn:X;[|discriminate Q].
destruct(chain fuel p)as[[y r0]|]eqn:Y;[|discriminate Q].
lazymatch type of Q with Some(?u,_)=_=>assert(Hn:n=u)by congruence end;assert(Hr:r=r0)by congruence;subst n r.
lazymatch goal with|-credits ?q(?st+(x+y)+m)=>replace(st+(x+y)+m)with(st+(x+(y+m)))by lia end.
refine(Ymil _ _ _ _ _ _ _ _(IH _ _ _ _ Y R)).
exact(YZr C prices rate root start YIK rate_ok _ _ X).
Qed.
End Chain.
End Credit.
End QenH.
Module Qena.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT QkC QaEx Qh5 Qab Qfy.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ.
Import Qva Qa3 Qe4 QcK QcL QdIm Qbf.
Import string.
Import QSV QdIs QdIt Qgf QdJ4.
Import QsC Qad QcM QfH Qs1 Qpi.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW3.
  Import Qdof.
Import QenH QdYF QdYD QaE Qbl.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Local Abbreviation quick:=(YaN Qdbg.capped_prices).
  Definition Ymio:N:=16777280.
Definition Ymip(p:prog 64):bool:=match p with Seq(panLang.Call(Some(Some(Global,k),None))_ _)_=>bool_decide(k=strlit "sk_buf")|_=>false end.
Definition Ymiq:=Eval vm_compute in chain(Ydp quick)quick(Ybp funded_prices)Ymip 80 init_body.
Definition tail_flat:=Eval vm_compute in match Ydp quick journal_tail with Some n=>n|None=>0 end.
Definition Ymir:=Eval vm_compute in match Ymiq with Some(n,_)=>n+tail_flat|None=>0 end.
Print Ymir.
Lemma Ymis:chain(Ydp quick)quick(Ybp funded_prices)Ymip 80 init_body=Some(Ymir-tail_flat,journal_tail).
Proof. vm_compute;reflexivity. Qed.
Lemma tail_checked:Ydp quick journal_tail=Some tail_flat.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qdbg.capped_prices Ymir tail_flat journal_tail witness_rate funded_prices.
Lemma Ymit {F} (root:prog 64) (start:state 64 F):credits witness_rate Ymio root start journal_tail tail_flat.
Proof.
intros s R M(low&H)v t k E W.
assert(K:k<=tail_flat).
{ refine(Ydy _ _ _ _(Yeg _(Qdbg.capped_prices_sound F)_ _ tail_checked)s _ _ _ R M E _ W);discriminate. }
destruct H as(buf&Hp&Lo&Hi).
destruct(Ycxa s t buf v M Hp Hi E)as(log&stop& (_&_&_&Stop) &Gap&Span&Top).
split;[|exists 0;exists stop;split;[exact Stop|split;[apply N.le_0_l|exact Top]]].
rewrite(Yvq s buf Hp Hi),(Yvq t stop Stop Top).
change YP with 16777216 in Span;unfold Ymio.
assert(Rm:1+(w2n Yy-w2n stop)+16777280<=1+(w2n Yy-w2n buf))by lia.
pose proof(N.mul_le_mono_l _ _ witness_rate Rm)as Mu;rewrite N.mul_add_distr_l in Mu;lia.
Qed.
Theorem Ymiu:covered_starts(fun _ _ s0 k=>credits witness_rate Ymio QG.entry_call(set_clock k s0)init_body Ymir).
Proof.
refine(Ybk _ _ _ funded_environment);intros input ctxt s0 k Prices.
replace Ymir with(Ymir-tail_flat+tail_flat)by(vm_compute;reflexivity).
refine(Ymin witness_rate Ymio _ _(Ydp quick)quick(Ybp funded_prices)Ymip _ _ _ 80 _ _ _ _ Ymis(Ymit _ _)).
- intros p n Q;apply Ydy;exact(Yeg _(Qdbg.capped_prices_sound _)_ _ Q).
- intros f ps p sh m L Q;apply Ydy;exact(Qdbg.capped_prices_sound _ f ps p sh m L Q).
- exact Prices.
Qed.
End Qena.
Module Qenb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import QaD QbY QT Qbo Qb1u QeE QaX QbH QQ Qac QJ QN QG Qak Qh9 Q8E.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qc6 Qdy QaM QcM Qdoi Qdog Qa4y Qdoj.
Import finite_map.
Local Abbreviation init_body:=(Yh guestFn_state_init).
  Definition Ymiv(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Definition Ymiw:=YavG "state_init" attempt_body.
Definition init_call:=match Ymiw with Seq a _=>a|_=>panLang.Skip end.
Definition Ymix:=match Ymiw with Seq _ b=>b|_=>panLang.Skip end.
Definition Ymiy:=match init_call with panLang.Call _ _ a=>a|_=>[]end.
Definition Ymiz:=spine_route Ymiv Ymix.
Lemma Ykla:Ymiw=Seq init_call Ymix/\init_call=panLang.Call(Some(None,None))(strlit "state_init")Ymiy.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YmjA:unique_route(seq_second::Ymiz)Ymiv Ymiw Ysa/\ unique_route Ymiz Ymiv Ymix Ysa/\ spine_check Ymiz Ymiv Ymiv Ymix=true/\ floor_ok(before_mark Ymiv Ymix)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YmjB:exists ps,FLOOKUP Yi(strlit "state_init")=Some(ps,(init_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YmjC {F} f args(z y:state 64 F):evaluate(panLang.Call(Some(None,None))f args,z)=(None,y) ->exists body ls rt v mid,QJ.entry_call z f args body ls rt/\ evaluate(body,set_locals ls(dec_clock z))=(Some(panSem.Return v),mid) /\globals y=globals mid.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock z=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,set_locals ls(dec_clock z)))as[[[| | | |v|eid exn|ev]|]mid]eqn:B;try discriminate E.
exists body,ls,rt,v,mid;split;[exists vs;split;[exact Args|split;[exact L|exact Z]]|split;[exact B|]].
cbn beta iota in E;repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E;injection E as<-;reflexivity.
Qed.
Theorem YmjD {F} (start b:state 64 F):mapped start ->reached QG.entry_call start Ysa b ->exists i v mid,reached QG.entry_call start init_body i/\ evaluate(init_body,i)=(Some(panSem.Return v),mid) /\(has_heap mid ->room b<=room mid/\has_heap b).
Proof.
intros M R;destruct YmjA as(U&U1&Ch&Fl).
destruct(YeW _ _ _ _ start b U(proj1 M)R)as(z&Z&q&y&Q&Edge&Rest).
pose proof(path_mapped _ _ _ _ M Z)as Mz.
rewrite(proj1 Ykla)in Q,Edge,Z;injection Q as<-.
assert(Run:evaluate(init_call,z)=(None,y)).
{ inversion Edge;subst;first[assumption|exfalso;match goal with H:_=_|-_=>vm_compute in H;discriminate H end]. }
rewrite(proj2 Ykla)in Run.
destruct(YmjC _ _ _ _ Run)as(body&ls&rt&v&mid&En&E&G).
destruct YmjB as(ps&D);destruct En as(vs&Args&L&Nz).
pose proof(Yak z _ _ _ _ _ _ _ _(proj1 Mz)D L)as ->.
exists(set_locals ls(dec_clock z)),v,mid;split;[|split;[exact E|]].
{ assert(Q:reached QG.entry_call start init_call z)by(eapply reached_child;[exact Z|apply seq_left_run]).
rewrite(proj2 Ykla)in Q;eapply reached_child;[exact Q|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|exact Nz]]. }
intros H.
assert(Hy:has_heap y)by(unfold has_heap;rewrite G;exact H).
pose proof(YI _ _ _ _ Run Mz)as My.
destruct(prefix_room _ _ _ _ _ _ U1 Ch Fl My Hy Rest)as(Le&Hb).
split;[|exact Hb];unfold room in*;rewrite G in Le;exact Le.
Qed.
Lemma YmjE {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaO b ->exists w e,reached QG.entry_call start Ysa w/\reached QG.entry_call start YyW e/\globals e=globals w.
Proof.
intros M R;destruct Ylb3 as(B&S&T).
destruct(YeW _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0075.Qb1u.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeW _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylb2 as(U&Ch&Fl).
destruct(YeW _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct count_validation_path as(_&U2&_).
destruct(YeW _ _ _ _ _ _ U2(proj1 M)Visit)as(w&Rw&Steps);pose proof(path_mapped _ _ _ _ M Rw)as Mw.
destruct Steps as(q2&c2& [= <-] &Bound&_).
destruct(Yl0[seq_second;seq_second;seq_second] (YkZ "validate_header")_ _ _ _ _ Yny w c2 U2(proj1 Mw)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run&_).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak w _ _ _ _ _ _ _ _(proj1 Mw)Fn Look)as ->.
exists w,(set_locals ls(dec_clock w));split;[exact Rw|split;[|reflexivity]].
eapply reached_child;[exact Rw|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]YcqP)w YyW(set_locals ls(dec_clock w))).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
  Theorem YmjF {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaO b ->exists e rv mid i v last,reached QG.entry_call start YyW e/\evaluate(YyW,e)=(Some(panSem.Return rv),mid) /\(has_heap mid ->room b<=room mid) /\ reached QG.entry_call start init_body i/\evaluate(init_body,i)=(Some(panSem.Return v),last) /\(has_heap last ->room e<=room last).
Proof.
intros M R.
destruct(Ylb4 start b M R)as(e&rv&mid&Re&Ee&Le).
destruct(YmjE start b M R)as(w&e2&Rw&R2&Gw).
pose proof(Ylay _ _ _(proj1 M)R2 Re)as ->.
destruct(YmjD start w M Rw)as(i&v&last&Ri&Ei&Li).
exists e,rv,mid,i,v,last;repeat(split;[assumption|]).
intros H;destruct(Li H)as(X&_);unfold room in*;rewrite Gw;exact X.
Qed.
End Qenb.
Module Qenc.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT Qav QkC Qac QaEx Qh5 Qab Qaw QcE Qb7 Qai Qfy.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork.
Import Qva Qa3 Qe4 QcK QcL Qdk QdIm.
Import string.
Import QSV QdIs QdIt Qgf QdJ4.
Import QsC Qad Qci Qar Qc6 QcM Qs1 Qpi.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW3 Qa4y.
  Import Qdof Qb8 Qdog Qdok.
Import Qena Qenb QdYD Qav QIS QaW QJk QbY.
Local Abbreviation init_body:=(Yh guestFn_state_init).
  Example init_unique_check:forallb(YaF YXE Ynv)(functions guestAst)=true/\ QaW.YeM(fun p=>negb(separated YXE Ynv p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YmjG {F}(start s t:state 64 F):panSem.code start=Yi ->reached QG.entry_call start init_body s ->reached QG.entry_call start init_body t ->s=t.
Proof.
intros C A B;destruct init_unique_check as[Closed Static].
exact(YdZK _ _ Closed QG.entry_call start init_body s t C Static eq_refl A B).
Qed.
Theorem YmjH {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start init_body u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yli YXE start u init_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h)in Low;change(w2n h<=2952790016)in High.
rewrite(Yvq u h Ph High);change(w2n Yy)with 2952790016;lia.
Qed.
  Definition YmjI:N:=Eval vm_compute in Ymir+Qeld.YmfM.
Definition early_price cap:=YmjI+witness_rate*(234880961-cap).
Print YmjI.
Local Opaque Ymir Qeld.YmfM.
Theorem YmjJ cap:covered_starts(fun _ _ s0 k=> ~limited(set_clock k s0)cap ->exists si vh,si+vh<=early_price cap/\ YbY QG.entry_call(set_clock k s0)init_body si/\ YbY QG.entry_call(set_clock k s0)YyW vh).
Proof.
refine(Ybk _ _ _(Yad _ _ Ymiu(Yad _ _ Ygd Ycw))).
intros input ctxt s0 k(Credit&D&Facts)Many.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(classic(exists b,reached QG.entry_call(set_clock k s0)YaO b/\cap<room b))as[(b&Visit&Plenty)|No].
2:{ exfalso;apply Many;intros b R;apply N.le_ngt;intro G;apply No;exists b;auto. }
destruct(YmjF _ b M Visit)as(e&rv&mid&i&v&last&Re&Ee&Le&Ri&Ei&Li).
destruct(YmjH _ i M B U P Ri)as[Hi Ci].
pose proof(path_mapped _ _ _ _ M Ri)as Mi.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(YaB YE init_body i)as[ki Ki].
destruct(YaB YE YyW e)as[ke Ke].
destruct(Credit i Ri Mi Hi v last ki Ei Ki)as[Xi Hl].
specialize(Li Hl).
destruct(Qeld.YmfN input ctxt s0 k e D U P M Re _ _ _ Ee ltac:(discriminate)Ke)as[Xe He].
specialize(Le(He eq_refl)).
change(ke+Qelc.scan_rate*room mid<=Qeld.YmfM+Qelc.scan_rate*room e)in Xe.
destruct(Qdli.hashes_heap _ e M B U P Re)as[Hh _].
pose proof(proj1(Yew YyW e mid _ ltac:(vm_compute;reflexivity)Me Hh Ee eq_refl))as Fall.
exists ki,ke;split;[|split].
- unfold early_price;change YmjI with(Ymir+Qeld.YmfM).
change witness_rate with 1600000000000 in*;change Qelc.scan_rate with 76590653138 in Xe;unfold Ymio in Xi.
clear -Xi Xe Li Le Ci Plenty Fall;lia.
- intros u r z j At _ E _ W;pose proof(YmjG _ _ _(proj1 M)At Ri)as ->.
rewrite Ki in W;injection W as<-;apply N.le_refl.
- intros u r z j At _ E _ W;pose proof(Ylay _ _ _(proj1 M)At Re)as ->.
rewrite Ke in W;injection W as<-;apply N.le_refl.
Qed.
End Qenc.
Module Qene.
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
Import QG QgV QfS QyN QN QT QQ QJ Qah Qa3f QbY Qr8 QeH QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qgf.
Import Classical_Prop.
Import Qdfx QdpP.
Import Qdok Qa4y QbY Qdq2.
Import Qenc.
  Definition full(p:prices)early block:=QenG.scan_rest+early+p Header+block.
Definition cost(p:prices)hashes block:=1+(p Main+QenB.thin_merkle+(full p hashes block+119)).
  Fixpoint intervals(p:prices) (cuts:list(N*N))hashes block:=match cuts with|nil=>cost p hashes block| (cap,small)::rest=>N.max(cost p hashes small) (intervals p rest(early_price cap)block)end.
Definition YmjK p cuts block:=N.max(p Oversized) (intervals p cuts(p Init+Qeld.length_price)block).
Definition early_ok(start:state 64 HostMemory)n:=exists si vh,si+vh<=n/\ YbY QG.entry_call start(Yh guestFn_state_init)si/\ YbY QG.entry_call start YyW vh.
Theorem YmjL p cuts n:YK7 p ->List.Forall(fun row=>YldE p(fst row)(snd row))cuts ->YlQ1 p n ->Yhxy(YmjK p cuts n).
Proof.
unfold YmjK;intros H Low BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808(YyM input))as[Big|Fits].
{ apply(Yhxz input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
eapply Yhxz;[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Use:Yc9u input=true ->forall Q,covered_starts Q ->Q input ctxt s0 k).
{ intros Allowed.
unfold Yc9u in Allowed;apply andb_true_iff in Allowed as(Hdr&S);apply andb_true_iff in Hdr as(A&P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YTk input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome). }
assert(Both:forall hashes block, (Yc9u input=true ->early_ok(set_clock k s0)hashes) -> (Yc9u input=true ->Yao2 QG.entry_call(set_clock k s0)(Y3f p) ->YbY QG.entry_call(set_clock k s0)Yi8 block) ->j<=cost p hashes block).
{ intros hashes block Hash Bk.
assert(Try:YbY QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (full p hashes block)).
{ destruct(Yc9u input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(Yc9v input ctxt s0 k u D Path);congruence. }
specialize(Use eq_refl).
intros a x z l Reach M Ev Ok W.
destruct(Hash eq_refl)as(si&vh&Sum&Si&Vh).
refine(N.le_trans _(QenG.scan_rest+vh+si+p Header+block)_ _ _);[|unfold full;lia].
refine(QenG.Ymik _ _ _ _ _ _(QenF.length_price input ctxt s0 k D) (Qemp.Ymho input ctxt s0 k D Gas)Vh Si(Use _(H Header))_ a x z l Reach M Ev Ok W).
apply(Bk eq_refl).
- exact(Yhy7(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests)) (Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _(QenB.path_merkle_phase input ctxt s0 k D) (Yajj _ _ _ Try))as Whole.
exact(Yhy8(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work). }
assert(First:Yc9u input=true ->early_ok(set_clock k s0) (p Init+Qeld.length_price)).
{ intros A;exists(p Init),Qeld.length_price;split;[apply N.le_refl|split;[exact(Use A _(H Init))|exact(Use A _ Qeld.YmfO)]]. }
revert First;generalize(p Init+Qeld.length_price).
induction Low as[|[cap small]rest Low More IH];intros hashes Hash.
- apply Both;[exact Hash|intros A;exact(Use A _ BlockReady)].
- cbn[intervals]. destruct(classic(limited(set_clock k s0)cap))as[L|L].
+eapply N.le_trans;[|apply N.le_max_l]. apply Both;[exact Hash|intros A;exact(Use A _ Low L)].
+eapply N.le_trans;[|apply N.le_max_r]. apply IH;intros A;exact(Use A _(YmjJ cap)L).
Qed.
End Qene.
Module Qenf.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=if bool_decide(f=strlit "bswap64")then 1%nat else if bool_decide(f=strlit "st_le32")then 1%nat else if bool_decide(f=strlit "st_be32")then 1%nat else if bool_decide(f=strlit "u256_from_word")then 1%nat else if bool_decide(f=strlit "u256_is_zero")then 1%nat else if bool_decide(f=strlit "u256_bit")then 0%nat else if bool_decide(f=strlit "u256_add_carry")then 1%nat else if bool_decide(f=strlit "u256_add")then 1%nat else if bool_decide(f=strlit "u256_sub")then 2%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "u256_mul")then 2%nat else if bool_decide(f=strlit "u256_mul_full")then 4%nat else if bool_decide(f=strlit "u256_divmod")then 1%nat else if bool_decide(f=strlit "u256_div")then 1%nat else if bool_decide(f=strlit "u256_to_be32")then 1%nat else if bool_decide(f=strlit "sha256_block")then 66%nat else if bool_decide(f=strlit "sha256_pair")then 107%nat else if bool_decide(f=strlit "keccak_f1600")then 220%nat else if bool_decide(f=strlit "htab_item")then 1%nat else if bool_decide(f=strlit "fp_mul")then 20%nat else if bool_decide(f=strlit "fp_sqr")then 13%nat else if bool_decide(f=strlit "mod_half")then 1%nat else if bool_decide(f=strlit "ec_double")then 1%nat else if bool_decide(f=strlit "ec_add_affine")then 1%nat else if bool_decide(f=strlit "lst_push")then 1%nat else if bool_decide(f=strlit "stack_pop")then 1%nat else if bool_decide(f=strlit "rmd_f")then 2%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 19%nat else if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else if bool_decide(f=strlit "p256_ec_double")then 1%nat else if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else if bool_decide(f=strlit "fq_mul")then 35%nat else if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_add")then 1%nat else if bool_decide(f=strlit "bls_fp_sub")then 1%nat else if bool_decide(f=strlit "bls_fp_mul")then 22%nat else if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else if bool_decide(f=strlit "fp2_set_one")then 1%nat else if bool_decide(f=strlit "fp2_add")then 2%nat else if bool_decide(f=strlit "fp2_mul")then 1%nat else if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else if bool_decide(f=strlit "fp2_scale")then 1%nat else if bool_decide(f=strlit "fp6_sub")then 1%nat else if bool_decide(f=strlit "g1_add")then 1%nat else if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else if bool_decide(f=strlit "fn_mul")then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else if bool_decide(f=strlit "u256_sub")then 1%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "sha256_block")then 49%nat else if bool_decide(f=strlit "sha256_pair")then 79%nat else if bool_decide(f=strlit "keccak_f1600")then 137%nat else if bool_decide(f=strlit "fp_mul")then 15%nat else if bool_decide(f=strlit "fp_sqr")then 11%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 13%nat else if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else if bool_decide(f=strlit "fq_mul")then 27%nat else if bool_decide(f=strlit "op_dispatch")then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "compute_jumpdests")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition cheap(q:prog 64):bool:=match q with|Seq(Assign _ x _)_=>bool_decide(x=strlit "again") |Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q") |Dec x _ _ _=>bool_decide(x=strlit "left") |_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with|If _ p r=>short_go p||short_go r|Assign _ x _=>bool_decide(x=strlit "go") |_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with|If e p r=>If e(delay p)(delay r) |Assign _ _ _=>q|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t) |_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with|Dec x _ _ _=>bool_decide(x=strlit "mid") |Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) || (bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b)) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(sparse(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qenf.
Module Qeng.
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
Import Qap Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qenf QdOb.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YE p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import QemA.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Import SourceDeclarations.
Local Open Scope Z_scope.
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions sourceDeclarations))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOb.guest_allow f,QdOb.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 10 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 10 a5.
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
Hypothesis OK:List.forallb(ok 10 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof. exact(checked_lookup fs 10 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End Qeng.
Module Qenh.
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
Import Qap Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qenf QdOb.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YE p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import QemA.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOb.guest_allow f,QdOb.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 14.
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
End Qenh.
Module Qeni.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenf Qenh QbZ.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with|Seq x y=>front x+N.of_nat(settle x)+front y|If _ x y=>N.max(front x)(front y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with|Tick=>false|Seq x y|If _ x y=>plain x&&plain y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q|While _ q=>plain q&& (front q<=?128) |_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:lookup_code orig_table name vs=Some(p,(ls,sh)) -> (plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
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
End Qeni.
Module Qenj.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenf Qenh QbZ.
Local Open Scope fmap_scope.
Import Qeni.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\ source_work bare(mark n p)(painted s k)=source_work YE p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YE p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:N.of_nat n<=k ->evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\ source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite YaR;cbn[work_layer];rewrite T,<-YaR,B.
change(YiK 0(YnW(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qenj.
Module Qenk.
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
Import Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenf Qenh QbZ.
Local Open Scope fmap_scope.
Import Qeni Qenj.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\ source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !YaR;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !YaR;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaR,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaR,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\ source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\ source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaR;cbn[work_layer].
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
Lemma many_run n p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\ source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\ source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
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
End Qenk.
Module Qenl.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenf Qenh QbZ.
Local Open Scope fmap_scope.
Import Qenk Qeni Qenj.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F): (n<=5)%nat ->advances n p(dec_clock s) -> (forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaR;cbn[work_layer];unfold Yan;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!YaR.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[Ykp];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qenl.
Module Qenm.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenf Qenh QbZ.
Local Open Scope fmap_scope.
Import Qeni Qenj.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !YaR;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End Qenm.
Module Qenn.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenf Qenh QbZ.
Local Open Scope fmap_scope.
Import Qeni Qenj.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaR;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!YaR,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!YaR,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaR,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaR,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F): (forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!YaR,W]].
Qed.
End Marked.
End Qenn.
Module Qeno.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenf Qenh QbZ.
Local Open Scope fmap_scope.
Import Qeni Qenj Qenl.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];unfold YgT;rewrite H,painted_eval.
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
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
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
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaR;cbn[work_layer];unfold YgT;rewrite H,painted_eval.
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
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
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
End Qeno.
Module Qenp.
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
Import Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qenh QbZ.
Local Open Scope fmap_scope.
Import Qeni Qenj Qenl Qenm Qenn Qeno.
Local Opaque orig_table shadow_table bare YE evaluate source_work.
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
End Qenp.
Module Qenq.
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
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I Qenf.
Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:evaluate(entry_call,set_clock k s)=(r,t) ->YWi r out ->semantics s(strlit "main") <>Fail.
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
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact YalF|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qenq.
Module Qenr.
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
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I Qenf.
Import panProps.
Import Qenq.
Theorem early_entry input s0 k r t:evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\ evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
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
Definition shadow_run input out events cap:=exists s0 res t,evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\ evaluate(entry_call,set_clock cap s0)=(res,t) /\ YWi res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->Yal6 k(sourceInitialState input) (strlit "main")early=Yal6(SUC k) (YalD input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(YalC k _ _ _ _(bytes_in_word*n2w globalsWords)%w(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists ctx s r t,decs_stcnames[]later=Some ctx/\ evaluate_decls(set_structs ctx(YalD input mem ls))later=Some s/\ evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YWi r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:Yal6 cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold Yal6;rewrite early_context,D. unfold Yal5;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(YalH _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End Qenr.
Module Qens.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Import QemA Qeng QO8.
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
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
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
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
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
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 10 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 10 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 10 q else 0 else 0|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with|Seq x _=>bonus x st|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 10 q+second e q st else 0|_=>0 end|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->credit 10 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as<-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 10 p1+ (if doubles x p1 then 3*award 10 p1 else 0) <=award 10 p1+second(guard x)p1(set_locals(locals st|+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 10 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 10 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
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
change(3*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 10 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End Qens.
Module Qent.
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
Import Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Import Qeng.
Local Opaque evaluate.
Import Qens.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->let balance:=(Z.of_N k+10*Z.of_N(clock(snd out))-10*Z.of_N(clock st)-bonus p st)%Z in(fst(fst(flows 10 a5 p))<=balance)%Z/\ (fst out=None -> (snd(fst(flows 10 a5 p))<=balance)%Z) /\ (forall v,fst out=Some(panSem.Return v) -> (snd(flows 10 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=repeat multimatch goal with H:paid ?p ?s _ _|- _=>match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T; [try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end; (split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YFc q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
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
- apply Z.leb_le in V1. unfold Yan in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 10 p=0%Z \/ (r=None/\ (award 10 p<=snd(fst(flows 10 a5 p))-10)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)10);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Ykp]in W;try solve[injection W as<-;assert(award 10 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YgT in W.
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
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YgT in W.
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
assert(H:forall d p,priced_run(Ybr charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qent.
Module Qenu.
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
Import Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qeng.
Import SourceDeclarations.
Lemma allowance_ok:List.forallb(ok 10 a5)(functions sourceDeclarations)=true/\ fst(a5(strlit "main"))= (-5)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Definition unmarked_ok:=proj1 allowance_ok.
End Qenu.
Module Qenv.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3h QkF Qaz Qap QG QmJ.
Open Scope N_scope.
Import ZArith.
Import QdO3 Qgf QdOb QdOc.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import Qenf Qeni Qeng Qent Qenu.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 10 a5 entry_call))=(-14)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+14)/10.
Lemma dominates p:bare p<=YE p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:Yajs input out budget ->Yko0 input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaB YE entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qent.priced_work_clock _ unmarked_ok YE dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold Qent.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qens.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
End Qenv.
Module Qenw.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import loopLang pan_common.
Import loopSem pan_commonProps.
Open Scope N_scope.
Import loopProps.
  Section Clock2.
Context {a:N} {ffi_t:Type}.
Implicit Types s t:state a ffi_t.
Lemma YmjM l r s q s' ck:cut_res l(r,s) = (q,s') ->q<>SOME TimeOut ->ck<=clock s' ->cut_res l(r,set_clock(clock s - ck)s) = (q,set_clock(clock s' - ck)s').
Proof.
unfold cut_res;destruct(IS_SOME r); [intros H _;inversion H;reflexivity|].
rewrite cut_state_set_clock. destruct(cut_state l s)as[s0|]eqn:E;cbn[OPTION_MAP]; [|intros H _;inversion H;reflexivity].
pose proof(cut_state_clock _ _ _ E)as Hc.
destruct(N.eqb_spec(clock s0)0)as[Z|Z];intros H Hq L;inversion H;subst;cbn[clock dec_clock set_clock]in L; [congruence|].
cbn[clock set_clock]. destruct(N.eqb_spec(clock s - ck)0); [lia|].
f_equal. unfold dec_clock,set_clock;cbn[clock]. f_equal. lia.
Qed.
Ltac state_eq:=unfold dec_clock,call_env,set_var,set_vars,set_globals,set_clock,set_locals,set_memory,set_ffi;cbn[clock locals globals memory mdomain sh_mdomain code be ffi base_addr top_addr];f_equal;lia.
Ltac rnt:=first[discriminate|assumption|congruence|match goal with E:cut_res _(?r,_) = (?q,_) |- ?r<>_=>eapply cut_res_not_timeout; [exact E|assumption]end].
Theorem YmjN:forall(p:prog a)t res st ck,evaluate(p,t) = (res,st) /\ res<>SOME TimeOut ->ck<=clock st ->evaluate(p,set_clock(clock t - ck)t) = (res,set_clock(clock st - ck)st).
Proof.
enough(G:forall x:prog a*state a ffi_t,forall res st ck,evaluate x= (res,st) ->res<>SOME TimeOut ->ck<=clock st ->evaluate(fst x,set_clock(clock(snd x) - ck) (snd x)) = (res,set_clock(clock st - ck)st))by(intros p t res st ck[H1 H2];exact(G(p,t)res st ck H1 H2)).
intros x;induction x as[[p t]IH]using(well_founded_induction eval_lt_wf).
intros res st ck H Hres Left;cbn[fst snd]in*.
destruct p;unfold_eval_in H;unfold_eval.
all:repeat first[rewrite fix_clock_evaluate in H|split_nonrec H|match type of H with|evaluate _=_=>fail 1|context[evaluate ?x] =>let r:=fresh "r" in let t:=fresh "t" in let E:=fresh "Ev" in destruct(evaluate x)as[r t]eqn:E;cbn beta iota zeta in H end].
all:try match type of H with(_,_) = (_,_) =>injection H as<- <- end.
all:unfold exit_loop in Hres;cbn beta iota in Hres.
all:try(exfalso;apply Hres;reflexivity).
all:repeat match goal with|E: (?k=? 0)%N=false|- _=>let c:=fresh "C" in pose proof(proj1(N.eqb_neq _ _)E)as c;revert E end;intros.
all:repeat match goal with|E:loop_arith _ _=SOME _|- _=>let c:=fresh "C" in pose proof(loop_arith_clock _ _ _ E)as c;revert E|E:mem_store _ _ _=SOME _|- _=>let c:=fresh "C" in pose proof(mem_store_clock _ _ _ _ E)as c;revert E|E:cut_state _ _=SOME _|- _=>let c:=fresh "C" in pose proof(cut_state_clock _ _ _ E)as c;revert E|E:sh_mem_op _ _ _ _= (_,_) |- _=>let c:=fresh "C" in pose proof(sh_mem_op_clock _ _ _ _ _ _ E)as c;revert E end;intros.
all:repeat match goal with|E:evaluate _= (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E);revert E|E:cut_res _(_,_) = (_,_) |- _=>pose proof(cut_res_clock _ _ _ _ _ E);revert E end;intros.
all:cbn[dec_clock call_env set_clock set_locals set_var set_vars set_globals set_memory set_ffi clock]in Left.
all:repeat first[progress(autorewrite with clk) |progress(cbn beta iota zeta) |rewrite fix_clock_evaluate|progress(unfold exit_loop) |progress(cbn[option_map fst snd]) |match goal with|E: ?x=_|- context[?x] =>tryif is_var x then fail else lazymatch x with evaluate _=>fail|cut_res _ _=>fail|_=>rewrite E end end|match goal with| |- context[(?k - ?c=? 0)%N] =>rewrite(proj2(N.eqb_neq(k - c)0))by(state_cbn;lia)end|match goal with| |- context[evaluate(?c, ?X)] =>match goal with|Ev:evaluate(c, ?s') = (?r, ?s'') |- _=>replace X with(set_clock(clock s' - ck)s')by state_eq;let HH:=fresh "HH" in pose proof(IH(c,s')ltac:(prove_lt)r s'' ck Ev ltac:(rnt)ltac:(state_cbn;lia))as HH;cbn[fst snd]in HH;rewrite HH;clear HH end end|match goal with| |- context[cut_res ?l(?r, ?X)] =>match goal with|E:cut_res l(r, ?Y) = (?q, ?Y') |- _=>replace X with(set_clock(clock Y - ck)Y)by state_eq;rewrite(YmjM _ _ _ _ _ ck E ltac:(rnt)ltac:(state_cbn;lia))end end].
all:try solve[first[reflexivity|f_equal;state_eq]].
Qed.
End Clock2.
End Qenw.
Module Qenx.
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
Import Qa4F Qa4J.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QdO3 QdO4 Qdes QelH Qdfp Qder QelK QelN.
Lemma simplified_billed:billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap YlOt).
Proof.
apply fmap_ext;intro f;unfold billed,YlOt;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem YmjO input mem target_mem out events cap pad(base:N) : (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YEZ input mem)) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->let k:=SUC cap+pad in exists ck r u,ck<=guest_entry_grade input mem k/\ evaluate(loopLang.Call None(Some first_name) []None,set_clock(SUC cap+ck) (metered_initial input mem base target_mem))=(r,u) /\ YalS r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Yko3 input mem out events cap source_mem priced src)as(r&u0&E0&O&obs).
assert(Nt:r<>Some crepSem.TimeOut)by(intros ->;exact O).
pose proof(crepProps.evaluate_add_clock_eq _ _ _ _ pad(conj E0 Nt))as E.
set(u:=crepSem.set_clock(crepSem.clock u0+pad)u0)in*.
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YEZ input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YKb s)=(r,YKb u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R:rels(YKb s)t YalO LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel YalO(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YEZ input mem)))) (fromAList YlOu)).
rewrite YalM,simplified_billed;exact Ymdr.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,YalP in run.
assert(Z:pad<=clock final).
{ rewrite<-(proj1(proj2(proj2 S)));change(pad<=crepSem.clock u0+pad);lia. }
assert(NT:nc_res r<>Some loopSem.TimeOut)by(clear - Nt;destruct r as[[]|];first[discriminate|exfalso;apply Nt;reflexivity]).
pose proof(Qenw.YmjN _ _ _ _ pad(conj run NT)Z)as Short.
exists ck,(nc_res r),(set_clock(clock final-pad)final);split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m n,set_clock(clock(set_clock(clock(set_clock j z)+m)(set_clock j z))-n) (set_clock(clock(set_clock j z)+m)(set_clock j z))=set_clock(j+m-n)z)by reflexivity.
unfold t in Short;rewrite reset in Short.
replace(k+ck-pad)with(SUC cap+ck)in Short by(unfold k;lia);exact Short. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End Qenx.
Module Qeny.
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
Import Qdfp Qem8.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import QmJ Qa4o QelU.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ymg3 input Y5Q))=(q,v) /\ q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4o QelU Qenx.
Definition tight cap large:=SUC cap+5*SUC large.
Lemma charged_inputs cap large:cap<=large ->covered_clock cap ->local_runs large ->YlPu(tight cap large).
Proof.
intros Small P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ymg9 _ _ _ _ _ E O Nt)as grade.
destruct(YmjO input Y5Q target_mem out events cap(large-cap)base Yam9 T price src)as(extra&r&u&bound&run&outcome&trace).
cbn zeta in bound.
replace(SUC cap+(large-cap))with(SUC large)in bound by lia.
unfold tight. exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
End Qeny.
Module Qenz.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmJ Qgf QdOY QdSG QdQd QdST QdSU QdSv QdTI QG8 Qkw FrameIterationWork QJ QcL Qdk QeT.
Open Scope N_scope.
Import QuU QdVs QdWX QdWY QdPR QdJj QdWc.
Import QdXA QdXU QdXY QdXi QdXj QdXF QdXG.
Section StorageScans.
Hypothesis Ready:QdeC.YlOA.
Import Qdfp Qdfo Qdfv Qdfw Qdfx Qds8 Qdl2 QcM QfH QdkF Qei4 Qej4 Qej9 Qb8 QmF.
Import Ast.
Import QT.
Definition YmjP:N:=1724000000000.
Hypothesis Ordinary:Qekk.Ymdf.
Lemma ExitFrames:Qej4.frame_input.
Proof.
exact(QegR.joint_frames_hold Qdtf.first_heads_database(Ykst YlAy Yl2B)sharp_blob_price).
Qed.
Lemma LiveFrames:Qekk.frame_input.
Proof. exact(Qekl.Ymdg(Ykst YlAy Yl2B)sharp_blob_price). Qed.
Definition YmjQ:=Qeko.Ymdk.
Lemma SystemFrames:Yjy YDS YDp ->YI3 ->Yx9 1600000000000(Yh guestFn_run_frames)YmjQ.
Proof. exact(Qeko.Ymdl Qdtf.first_heads_database). Qed.
Definition priced_rows:=Eval vm_compute in match Qejq.Ymcx YmjQ with Some l=>l|None=>nil end.
Lemma YmjR:Qejq.Ymcx YmjQ=Some priced_rows.
Proof. vm_cast_no_check(eq_refl(Some priced_rows)). Qed.
Definition fixed_cost:=Eval vm_compute in match Qejq.Ymcz priced_rows with Some n=>n|None=>0 end.
Lemma YmjS:QdPQ.YYm(Qejq.Ymcz priced_rows)fixed_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YmjT:=Eval vm_compute in Qejq.system_flat fixed_cost.
Definition YmjU:=Eval vm_compute in match Qekt.Ymdn YmjT with Some k=>k|None=>0 end.
Definition YmjV:=Eval vm_compute in match QdJj.YkZM YmjU with Some k=>k|None=>0 end.
Print YmjU.
Print YmjV.
Lemma check_ok:Qekt.Ymdn YmjT=Some YmjU.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_ok:QdJj.YkZM YmjU=Some YmjV.
Proof. vm_compute;reflexivity. Qed.
Definition request_fee:=200+QdWW.receipt_extra+YmjV.
Lemma YmjW:Yx9 YmjP YvI YmjT.
Proof.
refine(Qejq.system_paid YmjQ priced_rows YmjR SystemFrames fixed_cost YmjS YmjP _(Ykst YlAy Yl2B)sharp_blob_price YlBy).
vm_compute;discriminate.
Qed.
Lemma YmjX:Yx9 YmjP request_program request_fee.
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ QdIu.covered_table Qekt.Ymdm) (Yad _ _ YmjW QdWX.YlAv))).
intros input ctxt s0 k((Env&Recent) &Sys&Scan).
exact(QdWY.requests_paid YmjP _ _ Env YmjU YmjV Scan(Qekt.checked_paid YmjP _ _ Recent YmjT YmjU Sys check_ok)tail_ok).
Qed.
Definition YmjY:=replaced(replaced YlBp SystemCall(YmjT+YmjP*251658241))Requests(request_fee+YmjP*251658241).
Lemma YmjZ:YK7 YmjY.
Proof.
refine(YEd _ _ _ _(QdXj.YlBz _ _ YmjX)).
exact(YEd _ _ _ YlBq(QdXj.YlC0 _ _ YmjW)).
Qed.
Import Qekv Qeku.
Definition Ymja:=replaced YmjY Withdrawals Qeku.withdrawal_cost.
Lemma Ymjb:YK7 Ymja.
Proof. refine(YEd _ _ _ _(Qekv.withdrawal_phase Ycw YeF)). exact YmjZ. Qed.
Import Qel7.
Definition union_phases:=replaced(replaced Ymja StateRoot Qel7.Ymdo)AccessList QdVr.Yl90.
Lemma union_phases_ok:YK7 union_phases.
Proof. exact(YEd _ _ _(YEd _ _ _ Ymjb Qel7.state_root_low)QdVr.Yl91). Qed.
Import QelG.
Definition Ymjc:=replaced union_phases Merkle thin_merkle.
Lemma Ymjd:YK7 Ymjc.
Proof. exact(YEd _ _ _ union_phases_ok QelG.thin_merkle_phase). Qed.
Import QdnN.
Definition Ymje:=replaced Ymjc Attempt(fast_attempt_rest+Qeld.length_price).
Lemma Ymjf:YK7 Ymje.
Proof. exact(YEd _ _ _ Ymjd(YlYc _ Qeld.YmfO)). Qed.
Import Qdfu.
Definition Ymjg:=replaced Ymje Init Qelq.capped_state_init.
Lemma init_ok:YK7 Ymjg.
Proof. exact(YEd _ _ _ Ymjf Qelq.init_capped). Qed.
Definition Ymjh:=replaced Ymjg Main(Qeli.short_price+Qelh.main_tail_fixed).
Lemma Ymji:YK7 Ymjh.
Proof. exact(YEd _ _ _ init_ok(proj2 Qeli.startup_phases)). Qed.
Definition Ymjj:=replaced Ymjh Block Qdfu.log_block_price.
Lemma Ymjk:YK7 Ymjj.
Proof. exact(YEd _ _ _ Ymji Qdfu.log_block_closed). Qed.
Import Qem9 QemP QemQ Qa4o Qdnb QemR.
Definition Ymjl:=replaced(replaced Ymjj Header QemR.YmgM)PayloadTrie Qdnb.YlZT.
Lemma Ymjm:YK7 Ymjl.
Proof. exact(YEd _ _ _(YEd _ _ _ Ymjk QemR.YmgO)Qdnb.YlZV). Qed.
Definition live_loop:=Eval vm_compute in(4+calm_price both_iteration_flat Qekk.row_fee).
Definition pooled:=Qds7.pool(Qds8.last Ymjl)Qds3.withdrawal_cost(Y3f Ymjl)YmjT live_loop request_fee 15%nat YaO.
Definition allowance:=Eval vm_compute in match pooled with Some n=>n|None=>0 end.
Print allowance.
Lemma Ymjn:Qds7.pool(Qds8.last Ymjl)Qds3.withdrawal_cost(Y3f Ymjl)YmjT live_loop request_fee 15%nat YaO=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition spent:=Eval vm_compute in allowance+YmjP*234880305.
Lemma small_ok:allowance+YmjP*234880305<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Definition Ymjo:=Eval vm_compute in match pre_quote spent with Some n=>n|None=>0 end.
Print Ymjo.
Lemma Ymjp:region_quote(from_beacon spent)silent Qdfu.block_known QbY.Yi8=Some Ymjo.
Proof. vm_cast_no_check(eq_refl(Some Ymjo)). Qed.
Lemma offset_ok:1000<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Theorem Ymjq:YlQ1 Ymjl Ymjo.
Proof.
apply Qds8.Ylhs.
refine(Qds8.Ylhq Ready Ymjl 234880305 YmjP YmjT live_loop request_fee allowance spent Ymjo Qdo3.YlaG ltac:(vm_compute;discriminate)YmjW(Qej9.priced_live_loop both_rate both_iteration_flat Qekk.row_fee(Qej4.warm_tx_paid ExitFrames(Ykst YlAy Yl2B)sharp_blob_price)(Qekk.warm_tx_paid Ordinary LiveFrames(Ykst YlAy Yl2B)sharp_blob_price))YmjX Ymjn small_ok offset_ok Ymjp).
Qed.
Import Qdq2.
Import Qene.
Import ListNotations.
Definition Ymjr cap:=allowance+YmjP*cap.
Definition cuts:=Eval vm_compute in List.map(fun c:N=>(c,match pre_quote(Ymjr c)with Some n=>n|None=>0 end)) [126448545;134283890;141555672;148304425;154567769;160380618;165775373;170782106;175428726;179741135;183743370;187457741;190904954;194104223;197073382;199828982;202386384;204759843;206962589;209006901;210904174;212664984;214299147;215815771;217223311;218529612;219741957;220867103;221911322;222880435;223779844;224614562;225389242;226108203;226775452;227394709;227969425;228502804;228997819;229457230;229883598;230279299;230646539;230987365;231303677;231597238;231869684;232122534;232357198;232574983;232777104;232964687;233138778;233300348;233450296;233589459;233718613;233838477;233949720;234052962;234148778;234237703;234320232;234396825;234467909;234533880;234595106;234651928;234704663;234753605;234799027;234841182].
Print cuts.
Definition Ymjs(x:option N) (v:N):bool:=match x with Some n=>N.eqb n v|None=>false end.
Definition Ymjt(row:N*N):bool:=let amount:=Ymjr(fst row)in andb(N.leb 1000 amount) (Ymjs(pre_quote amount) (snd row)).
Lemma Ymju:List.forallb Ymjt cuts=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ymjv(v:N) (x:option N) (price:N):andb(N.leb 1000 v) (match x with Some n=>N.eqb n price|None=>false end)=true ->1000<=v/\ x=Some price.
Proof. destruct x as[n|];rewrite Bool.andb_true_iff,N.leb_le;intros[A B];[apply N.eqb_eq in B;subst;auto|discriminate]. Qed.
Local Opaque region_quote.
Lemma Ymjw:List.Forall(fun row=>YldE Ymjl(fst row)(snd row))cuts.
Proof.
apply List.Forall_forall;intros[cap small]InCut.
pose proof Ymju as Valid. rewrite List.forallb_forall in Valid.
specialize(Valid _ InCut).
destruct(Ymjv(Ymjr cap) (pre_quote(Ymjr cap))small Valid)as(Gap&Eq).
unfold pre_quote,Ymjr in Eq;unfold Ymjr in Gap.
change(YldE Ymjl cap small).
apply Qds8.Ylhr.
refine(Qds8.Ylhq Ready Ymjl cap YmjP YmjT live_loop request_fee allowance(allowance+YmjP*cap)small Qdo3.YlaG ltac:(vm_compute;discriminate)YmjW(Qej9.priced_live_loop both_rate both_iteration_flat Qekk.row_fee(Qej4.warm_tx_paid ExitFrames(Ykst YlAy Yl2B)sharp_blob_price)(Qekk.warm_tx_paid Ordinary LiveFrames(Ykst YlAy Yl2B)sharp_blob_price))YmjX Ymjn(N.le_refl _)Gap Eq).
Qed.
Lemma Ymjx n:Qenv.budget_ticks n<=QemP.budget_ticks n.
Proof. unfold Qenv.budget_ticks,QemP.budget_ticks;lia. Qed.
Definition union_quote:=Qdfo.YlPr(Qeny.tight(Qenv.budget_ticks(Qene.YmjK Ymjl cuts Ymjo))(QemP.budget_ticks(Qene.YmjK Ymjl cuts Ymjo))).
Definition lowered_bound:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YWt baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;apply Qdfo.YlPs,Qdfp.clock_word_inputs,Qeny.charged_inputs.
- apply Ymjx.
- intros input gas out events src ok.
apply Qenv.work_clock;intros c st k r t n D I E O W.
exact(Qene.YmjL _ _ _ Ymjm Ymjw Ymjq input gas out events src ok c st k r t n D I E O W).
- intros input gas out events src ok.
pose proof(QemP.YmgC input out events _ src(Qene.YmjL _ _ _ Ymjm Ymjw Ymjq input gas out events src ok))as Run.
destruct(YmgF input Y5Q out events _ Yam9 Run)as(r&u&E&O&_).
exists r,u;split;[exact E|split;intros ->;exact O].
Qed.
Print lowered_bound.
Eval vm_compute in Qene.YmjK Ymjl cuts Ymjo.
Print both_iteration_flat.
Print YmjP.
End StorageScans.
Check lowered_literal_certificate.
End Qenz.
Module IRMoraineTorLiteral.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Ast.
Import QmJ QcK QcL Qenz QT QtK Qtg QG8 QdWc QdSG QdQd.
Open Scope N_scope.
Lemma late:QdeC.YlOA.
Proof.
refine(Ybk _ _ _ QdbY.YlKw).
intros input ctxt s0 k H _ en u Re At;exact(H en u Re At).
Qed.
Lemma Ymjy:Qekk.Ymdf.
Proof.
exact(Qek0.YmdJ(YkiP(Y9E(Yh guestFn_set_delegation)_ _(Ykst YlAy Yl2B))sharp_blob_price)).
Qed.
Definition Ymjz:N:=5633425181765282458613.
Theorem phase_literal_certificate:Certificate(YWt baselineSubmission Ymjz) (finite Ymjz).
Proof. exact(lowered_literal_certificate late Ymjy). Qed.
End IRMoraineTorLiteral.
