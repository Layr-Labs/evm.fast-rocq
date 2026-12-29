From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0059 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0023 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0010 ProofBatch0045 ProofBatch0058 ProofBatch0034 ProofBatch0005 ProofBatch0032 ProofBatch0063 ProofBatch0029 ProofBatch0049 ProofBatch0001 ProofBatch0043 ProofBatch0050 ProofBatch0030 ProofBatch0044 ProofBatch0033 ProofBatch0026 ProofBatch0039 ProofBatch0031 ProofBatch0040 ProofBatch0017 ProofBatch0020 ProofBatch0051 ProofBatch0009 ProofBatch0027 ProofBatch0052 ProofBatch0046 ProofBatch0042 ProofBatch0041 ProofBatch0038 ProofBatch0060 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QyS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Section QTracker.
Variable tgt:funname.
Variables dpos spos:nat.
Definition Ydiq(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt)then match nth_error args dpos,nth_error args spos with
|Some(Var Local x),Some(Const c)=>cmem x(w2n c)env|_,_=>false end else true.
Fixpoint qb(env:list(varname*N))(p:prog 64):bool:=match p with
|Seq a b=>qb env a&&qb(ck(fun k=>keeps_local k a)env)b
|If _ a b=>qb env a&&qb env b
|While _ b=>qb(ck(fun k=>keeps_local k b)env)b
|Dec y _ _ b=>qb(ck(neqv y)env)b
|DecCall y _ f args b=>Ydiq env f args&&qb(cbdc y f args env)b
|panLang.Call o f args=>Ydiq env f args&&match o with Some(_,Some(_,(key,h)))=>qb(ck(neqv key)env)h|_=>true end
|_=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End QTracker.
 




 
End QyS.

Module Qoa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition SP {F}(s t:state 64 F):=forall key v,FLOOKUP(locals s)key=Some v ->exists w,FLOOKUP(locals t)key=Some w/\shape_of w=shape_of v.
Lemma SP_refl {F}(s:state 64 F):SP s s.
Proof. intros k v L;exists v;auto. Qed.
Lemma SP_trans {F}(s t u:state 64 F):SP s t ->SP t u ->SP s u.
Proof. intros A B k v L;destruct(A k v L)as(w&Lw&Sw);destruct(B k w Lw)as(w' &Lw' &Sw');exists w';split;[exact Lw'|congruence]. Qed.
Lemma SP_set {F}(s:state 64 F)x v:(forall w,FLOOKUP(locals s)x=Some w ->shape_of v=shape_of w) ->SP s(set_var x v s).
Proof.
intros H k w L;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[<-|N];[exists v;split;[reflexivity|exact(H w L)]|exists w;auto].
Qed.
Lemma SP_valid {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->SP s(set_var x v s).
Proof. intro V;apply SP_set;intros w L;destruct(valid_local s x v V)as(w' &L' &S);rewrite L in L';injection L' as<-;exact S. Qed.
Lemma SP_locals {F}(s t:state 64 F):locals t=locals s ->SP s t.
Proof. intros E k v L;exists v;rewrite E;auto. Qed.
 
Lemma SP_restore {F}(s u:state 64 F)x val:SP(set_var x val s)u ->SP s(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros H k v L;cbn[set_locals locals];rewrite YcLP;destruct(decide(x=k))as[<-|N];[exists v;auto|].
apply H;rewrite Ygt by exact N;exact L.
Qed.
Lemma SP_call {F}(s z:state 64 F):SP s(set_locals(locals s)z).
Proof. apply SP_locals;reflexivity. Qed.
Theorem YEW {F}(x:prog 64*state 64 F):forall r t,evaluate x=(r,t) ->Y7F r ->SP(snd x)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros r t E N.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->Y7F rr ->SP u v).
{ intros q u Step rr v Ev Nv;exact(IH(q,u)(YL9 _ _ _ _ Step)rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D]].
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
apply SP_restore with(val:=val);exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B N).
-   destruct(eval st e);[|injection E as<- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as<- <-;[|apply SP_refl].
destruct vk;[exact(SP_valid _ _ _ Vv)|apply SP_locals;reflexivity].
-   destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;apply SP_refl];destruct(pan_primop _ _);[|injection E as<- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as<- <-;[exact(SP_valid _ _ _ Vv)|apply SP_refl].
-   destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as<- <-;exact(Desc _ _(seq_left_run p1 p2 st)_ _ L N).
+exact(SP_trans _ _ _(Desc _ _(seq_left_run p1 p2 st)_ _ L(or_introl eq_refl))(Desc _ _(seq_right_run _ _ _ _ L)_ _ E N)).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;apply SP_refl].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E N).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;apply SP_refl].
destruct(negb _)eqn:Z;[|injection E as<- <-;apply SP_refl].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
assert(Dc:SP st(dec_clock st))by(apply SP_locals;reflexivity).
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+destruct res;
try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as<- <-;exact(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_introl eq_refl))))];
try solve[exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_intror eq_refl))))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))_ _ E N))].
+exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_introl eq_refl)))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))_ _ E N)).
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
+destruct(negb _)in E;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;first[apply SP_call|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as<- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|apply SP_call].
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st name val Valid)as(w' &L' &S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as<-;exact S'.
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V].
refine(SP_trans _ _ _ _(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh(proj1(bool_decide_spec _)T)V)_ _ E N)).
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st binding exn V)as(w' &L' &S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as<-;exact S'.
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Shp;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail N)as Dt.
apply SP_restore with(val:=val);refine(SP_trans _ _ _(SP_locals _ _ eq_refl)Dt).
-   destruct vk.
+destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;apply SP_refl].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lo;try solve[injection E as<- <-;apply SP_refl].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as<- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D|
(apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity)|
(eapply SP_trans;[apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity|apply SP_locals;reflexivity])].
+repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
End Qoa.

Module QEO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx QqL Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma Ydir {F}(s:state 64 F)i(b iv g:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Cmp asm.Lower(Var Local i)(Const b))=Some(ValWord g) ->g<>n2w 0 ->w2n iv<w2n b.
Proof.
intros Li G Nz;cbn[eval]in G;rewrite Li in G;injection G as G;cbn[asm.word_cmp]in G.
destruct(word_lo iv b)eqn:Lo;[exact(proj1(WORD_LO iv b)Lo)|subst g;contradiction Nz;reflexivity].
Qed.
Lemma Ydis {F}(s:state 64 F)i(iv k:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Panop Mul[Var Local i;Const k])=Some(ValWord(iv*k)%w) /\eval s(Panop Mul[Const k;Var Local i])=Some(ValWord(k*iv)%w).
Proof. intro L;split;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma YWR(a k:word 64):w2n a*w2n k<dimword 64 ->w2n(a*k)%w=w2n a*w2n k.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
 
Theorem Ydit {F}(s:state 64 F)x i(p iv k a:word 64)b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->w2n p+b*w2n k<=H ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->w2n a+n<=H.
Proof.
intros Hd Lx Li Lt Ln Room E;destruct(Ydis s i iv k Li)as(M1&M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YIb _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as<-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as<-.
- rewrite wadd by(rewrite YWR by exact Mk;nia);rewrite YWR by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite YWR by exact Mk;nia);rewrite YWR by exact Mk;nia.
Qed.
 
End QEO.

Module QiA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QEO.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition renv:=list(varname*N).
Definition senv:=list(varname*shape).
Definition okH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+c<=H.
Fixpoint sget(se:senv)(x:varname):option shape:=match se with[]=>None|(y,sh)::r=>if bool_decide(y=x)then Some sh else sget r x end.
Definition sok {F}(se:senv)(s:state 64 F):=forall x sh,sget se x=Some sh ->exists v,FLOOKUP(locals s)x=Some v/\shape_of v=sh.
Fixpoint aget(env:renv)(x:varname):option N:=match env with[]=>None|(y,c)::r=>if bool_decide(y=x)then Some c else aget r x end.
Lemma Ydiu env x c:aget env x=Some c ->In(x,c)env.
Proof. induction env as[|[y d]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
 
Fixpoint cval(e:exp 64):option(word 64):=match e with
|Const w=>Some w
|Op asm.Add[a;b]=>match cval a,cval b with Some x,Some y=>Some(x+y)%w|_,_=>None end
|Panop Mul[a;b]=>match cval a,cval b with Some x,Some y=>Some(x*y)%w|_,_=>None end
|_=>None end.
Lemma Ydiv {F}(s:state 64 F):forall e w,cval e=Some w ->eval s e=Some(ValWord w).
Proof.
fix IH 1;intros e w0 Cv;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[cval]in Cv;try discriminate Cv.
- injection Cv as<-;reflexivity.
- destruct bop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as<-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct pop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as<-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);reflexivity.
Qed.
Fixpoint pform(e:exp 64):option(varname*N):=match e with
|Var Local x=>Some(x,0)
|Op asm.Add[e1;e2]=>match pform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
|Op asm.Add[e1;e2;e3]=>match pform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
|_=>None end.
Lemma Ydiw {F}(s:state 64 F):forall e x c a,pform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[pform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as<- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as<- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(Ydiv s e2 w C2),(Ydiv s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as<-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as<- <-.
destruct(YIb _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->.
rewrite(Ydiv s e2 w C2)in B1;injection B1 as<-.
destruct(IH e1 x1 c1 aa P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
Definition ptr_ok(env:renv)(e:exp 64)(n:N):bool:=match pform e with Some(x,c)=>cmem x(c+n)env|None=>false end.
Lemma Ydix x n env:cmem x n env=true ->exists c,In(x,c)env/\n<=c.
Proof.
unfold cmem;intro Q;apply existsb_exists in Q as([x' c'] &I&Q);apply andb_true_iff in Q as(Q1&Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x';exists c';auto.
Qed.
Lemma Ydiy {F} H env(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ydix _ _ _ P)as(r&I&Le);destruct(Ydiw s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
 
Fixpoint gform(e:exp 64):option(varname*N):=match e with
|Var Global g=>Some(g,0)
|Op asm.Add[e1;e2]=>match gform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
|Op asm.Add[e1;e2;e3]=>match gform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
|_=>None end.
Lemma Ydiz {F}(s:state 64 F):forall e x c a,gform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(globals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[gform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as<- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as<- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(Ydiv s e2 w C2),(Ydiv s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as<-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as<- <-.
destruct(YIb _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->.
rewrite(Ydiv s e2 w C2)in B1;injection B1 as<-.
destruct(IH e1 x1 c1 aa P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
 
Definition okG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->w2n p+c<=H.
Definition Ydj0(stat:renv)(e:exp 64)(n:N):bool:=match gform e with Some(g,c)=>cmem g(c+n)stat|None=>false end.
Lemma Ydj1 {F} H stat(s:state 64 F)e n a:H<dimword 64 ->okG H stat s ->Ydj0 stat e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold Ydj0 in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ydix _ _ _ P)as(r&I&Le);destruct(Ydiz s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
 
Definition is_const(e:exp 64):bool:=match e with Const _=>true|_=>false end.
Definition vsize(se:senv)(e:exp 64):option N:=match e with
|Const _=>Some 1
|Var Local x=>match sget se x with Some sh=>if is_wf_shape_nil sh then Some(size_of_shape sh)else None|None=>None end
|panLang.RStruct es=>if forallb is_const es then Some(N.of_nat(length es))else None
|panLang.Load sh _=>if is_wf_shape_nil sh then Some(size_of_shape sh)else None
|Op _ _|Panop _ _|Cmp _ _ _|Shift _ _ _|LoadByte _|Load32 _=>Some 1
|_=>None end.
Lemma Ydj2 {F}(s:state 64 F)es vs:forallb is_const es=true ->extra.OPT_MMAP(eval s)es=Some vs ->LENGTH(FLAT(MAP flatten vs))=N.of_nat(length es).
Proof.
revert vs;induction es as[|e0 es IH];intros vs A M;cbn[extra.OPT_MMAP]in M.
- injection M as<-;reflexivity.
- cbn[forallb]in A;apply andb_true_iff in A as(A0&A1);destruct e0;try discriminate A0.
cbn[eval]in M;destruct(extra.OPT_MMAP(eval s)es)as[vs'|]eqn:M';[|discriminate M];cbn in M;injection M as<-.
pose proof(IH vs' A1 eq_refl)as I;simpl;rewrite I;lia.
Qed.
Lemma Ydj3 {F} se(s:state 64 F)e vv n:sok se s ->eval s e=Some vv ->vsize se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[c|vk x|es| | | |sh e1| | | | | | | | |];try discriminate V;
try solve[cbn[vsize]in V;injection V as<-;cbn[eval]in E;
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);
try discriminate E;
repeat match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[|discriminate E]end;
injection E as<-;reflexivity].
- destruct vk;try discriminate V;cbn[vsize]in V.
destruct(sget se x)as[sh|]eqn:G;[|discriminate V];destruct(is_wf_shape_nil sh)eqn:Wf;[|discriminate V];injection V as<-.
destruct(So _ _ G)as(w&L&Sw);cbn[eval]in E;rewrite L in E;injection E as ->.
rewrite length_flatten_eq_size_of_shape by(rewrite Sw;exact Wf);rewrite Sw;reflexivity.
- cbn[vsize]in V;destruct(forallb is_const es)eqn:A;[injection V as<-|discriminate V].
cbn[eval]in E;destruct(extra.OPT_MMAP(eval s)es)as[vs|]eqn:M;[|discriminate E];injection E as<-.
cbn[flatten];exact(Ydj2 s es vs A M).
- cbn[vsize]in V;destruct(is_wf_shape_nil sh)eqn:Wf;[injection V as<-|discriminate V].
cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e1)as[[[w]| |]|];try discriminate E.
pose proof(mem_load_some_shape_eq _ _ _ _ _ _ E)as Sh.
rewrite length_flatten_eq_size_of_shape by(rewrite Sh;exact Wf);rewrite Sh;reflexivity.
Qed.
Lemma YXF(a dst:word 64)ws:w2n dst+8*LENGTH ws<=w2n a ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le;cbn[misses_words];[exact I|].
cbn[LENGTH]in Le;pose proof(w2n_lt a)as La;change(dimword 64)with 18446744073709551616 in La.
split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia);
change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Definition cbdc2(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end|_=>e' end else e'.
 
Section Prov.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
 
Definition okIx {F}(ix:renv)(s:state 64 F):=forall i b iv,In(i,b)ix ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b.
Lemma okIx_keep {F} ix pr(s u:state 64 F):okIx ix s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okIx(ck pr ix)u.
Proof. intros O K x c p I L;destruct(ck_sub pr ix x c I)as(I' &Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Definition ipat(e:exp 64):option(varname*varname*word 64*bool):=match e with
|Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]=>Some(x,i,k,true)
|Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]=>Some(x,i,k,false)
|_=>None end.
Lemma Ydj4 e x i k o:ipat e=Some(x,i,k,o) ->
e=(if o then Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]else Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]).
Proof.
unfold ipat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);
injection P as<- <- <- <-;reflexivity.
Qed.
Definition Ydj5(env ix:renv)(e:exp 64)(n:N):bool:=match ipat e with
|Some(x,i,k,_)=>(n<=?w2n k) &&existsb(fun ib=>bool_decide(fst ib=i) &&cmem x(snd ib*w2n k)env)ix|None=>false end.
Definition YOH(env ix:renv)(e:exp 64)(n:N):bool:=ptr_ok env e n||Ydj5 env ix e n||Ydj0 stat e n.
Lemma Ydj6 {F} H env ix(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okIx ix s ->okG H stat s ->YOH env ix e n=true ->
eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(Ydj1 H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(Ydiy H env s e n a Hd O P E)|].
unfold Ydj5 in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln&Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] &Ib&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(Ydix _ _ _ Q2)as(r&Ir&Le).
pose proof(Ydj4 e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YIb _ _ _ _ E)as(aa&bb&A1&B1&_);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p&iv&Lx&Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(Ydit s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(nia)_).
destruct o;[left|right];exact E.
Qed.
Definition gpat(g:exp 64):option(varname*word 64):=match g with Cmp asm.Lower(Var Local i)(Const c)=>Some(i,c) |_=>None end.
Lemma Ydj7 g i c:gpat g=Some(i,c) ->g=Cmp asm.Lower(Var Local i)(Const c).
Proof. unfold gpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <-;reflexivity. Qed.
Definition ixadd(g:exp 64)(ix:renv):renv:=match gpat g with Some(i,c)=>(i,w2n c)::ix|None=>ix end.
Lemma Ydj8 {F} g ix(s:state 64 F)w:okIx ix s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->okIx(ixadd g ix)s.
Proof.
intros O G Nz;unfold ixadd;destruct(gpat g)as[[i c]|]eqn:Gp;[|exact O].
pose proof(Ydj7 g i c Gp)as ->.
intros i' b iv[Eq|I]L;[injection Eq as<- <-;exact(Ydir s i c iv w L G Nz)|exact(O _ _ _ I L)].
Qed.
Definition callok(env ix:renv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreq f args with Some rs=>forallb(fun r=>YOH env ix(fst r)(snd r))rs|None=>false end
else inS f&&forallb(fun jr=>match nth_error args(fst jr)with Some e=>YOH env ix e(snd jr) |None=>false end)(spec f).
Definition decenv(y:varname)(e:exp 64)(env:renv):renv:=let e':=ck(neqv y)env in
match pform e with Some(x,c)=>match aget env x with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end
|None=>match gform e with Some(g,c)=>match aget stat g with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end|None=>e' end end.
Definition srem(k:varname)(se:senv):senv:=filter(fun p=>negb(bool_decide(fst p=k)))se.
Fixpoint chk(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
|Seq a b=>chk se env ix a&&chk se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
|If _ a b=>chk se env ix a&&chk se env ix b
|While g b=>chk se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
|Dec y sh e b=>chk((y,sh)::se)(decenv y e env)(ck(neqv y)ix)b
|DecCall y sh f args b=>callok env ix f args&&chk((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
|panLang.Call o f args=>callok env ix f args&&match o with Some(_,Some(_,(key,h)))=>chk(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>true end
|panLang.Store de dv=>match Yjn de with Some _=>true|None=>match vsize se dv with Some n=>YOH env ix de(8*n) |None=>false end end
|StoreByte de _=>YOH env ix de 1
|_=>true end.
Lemma okH_keep {F} H env pr(s u:state 64 F):okH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma sok_SP {F} se(s u:state 64 F):sok se s ->SP s u ->sok se u.
Proof. intros So Sp x sh G;destruct(So x sh G)as(v&L&Sv);destruct(Sp x v L)as(w&Lw&Sw);exists w;split;[exact Lw|congruence]. Qed.
Lemma YEp {F} se(s:state 64 F)y sh val:sok se s ->shape_of val=sh ->sok((y,sh)::se)(set_var y val s).
Proof.
intros So Sv x sh' G;cbn[sget]in G;destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst x;injection G as<-;exists val;split;[exact(YnF _ _ _)|exact Sv].
- assert(N:y<>x)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in B;discriminate B).
destruct(So x sh' G)as(v&L&Sv');exists v;split;[rewrite Ys4 by exact N;exact L|exact Sv'].
Qed.
Lemma Ydj9 k se x:sget(srem k se)x=if bool_decide(k=x)then None else sget se x.
Proof.
unfold srem;induction se as[|[y sh]r IH];[cbn;destruct(bool_decide(k=x));reflexivity|].
cbn[filter fst];destruct(bool_decide(y=k))eqn:Byk;cbn[negb].
- apply bool_decide_spec in Byk;subst y;rewrite IH;destruct(bool_decide(k=x))eqn:B;[reflexivity|];cbn[sget];rewrite B;reflexivity.
- cbn[sget];destruct(bool_decide(y=x))eqn:Byx.
+apply bool_decide_spec in Byx;subst y;destruct(bool_decide(k=x))eqn:B;[|reflexivity].
apply bool_decide_spec in B;subst k;rewrite bool_decide_eq_true_2 in Byk by reflexivity;discriminate Byk.
+rewrite IH;reflexivity.
Qed.
Lemma Y8m {F} se(s u:state 64 F)k:sok se s ->(forall x,x<>k ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->sok(srem k se)u.
Proof.
intros So K x sh G;rewrite Ydj9 in G;destruct(bool_decide(k=x))eqn:B;[discriminate G|].
assert(N:x<>k)by(intro Q;subst;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B).
rewrite(K x N);exact(So x sh G).
Qed.
Lemma YdjA {F} H env(s:state 64 F)x e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->eval s e0=Some val ->okH H(decenv x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:okH H(ck(neqv x)env)(set_var x val s))by(apply(okH_keep H env _ s _ O);intros k K;apply Ygt;exact(YrS x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YnF;intro Q;injection Q as ->.
destruct(Ydiw s e0 y c p0 Pf Ev)as(p&Lp&Wa);pose proof(O _ _ _(Ydiu _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YnF;intro Q;injection Q as ->.
destruct(Ydiz s e0 g c p0 Gf Ev)as(p&Lp&Wa);pose proof(Og _ _ _(Ydiu _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
Qed.
Section Act.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma YdjB se env ix p(s:state 64 F)q u:lreach b e p s ->chk se env ix p=true ->okH H env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk se' env' ix' q=true/\okH H env' u/\okIx ix' u/\sok se' u.
Proof.
intros At A O Oi So L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[chk]in A;repeat rewrite andb_true_iff in A.
-   exists((x,sh)::se),(decenv x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|exact(YEp se s x sh val So(eq_sym H1))]]].
+exact(YdjA H env s x e0 val Hd O(HG _ _ At)H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Ygt;exact(YrS x k K).
- exists se,env,ix;split;[tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeG k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeG k(p,s)K None u H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YEW(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(Ydj8 g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !YdP9;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:Y7F r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(YeG k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(YeG k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(YEW(p,dec_clock s)r u Ev NE))]]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+apply(Y8m se s _ key So);intros x N;rewrite Ygt by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|split;[|split]].
3:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YEp se _ key sh val So' Hs)end. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(Ydiv s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(YdOI s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YnF;intro Q;injection Q as<-;lia.
Qed.
Theorem YdjC se env ix q(u:state 64 F):chk se env ix b=true ->okH H env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk se' env' ix' q=true/\okH H env' u/\okIx ix' u/\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ix;auto|].
destruct IH as(se' &env' &ix' &A' &O' &Oi' &S');exact(YdjB se' env' ix' p s q u R A' O' Oi' S' L).
Qed.
End Act.
 
Lemma YdjD {F} H se env ix de dv(s:state 64 F)dst v:H<dimword 64 ->chk se env ix(panLang.Store de dv)=true ->Yjn de=None ->okH H env s ->okIx ix s ->okG H stat s ->sok se s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Og So D V;cbn[chk]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydj3 se s dv v n So V Vs);exact(Ydj6 H env ix s de(8*n)dst Hd O Oi Og A D).
Qed.
Lemma YdjE {F} H se env ix de dv(s:state 64 F)dst:H<dimword 64 ->chk se env ix(StoreByte de dv)=true ->okH H env s ->okIx ix s ->okG H stat s ->
eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Og D;cbn[chk]in A;exact(Ydj6 H env ix s de 1 dst Hd O Oi Og A D). Qed.
Lemma YdjF se env ix q f args:chk se env ix q=true ->YN q f args ->callok env ix f args=true.
Proof. intros A Here;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[chk]in A;apply andb_true_iff in A;tauto. Qed.
Lemma YdjG {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=true ->okH H env s ->okIx ix s ->okG H stat s ->
exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(Ydj6 H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma YdjH {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=false ->okH H env s ->okIx ix s ->okG H stat s ->
inS f=true/\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si&A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Ydj6 H env ix s x r a Hd O Oi Og P E).
Qed.
 
Definition params(f:funname):list(varname*shape):=match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end.
Definition pname(f:funname)(j:nat):varname:=match nth_error(params f)j with Some(x,_)=>x|None=>strlit "" end.
Definition env0(f:funname):renv:=map(fun jr=>(pname f(fst jr),snd jr))(spec f).
Definition fcheck(f:funname):bool:=match FLOOKUP Yi f with
|Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) &&chk ps(env0 f)[]bd|None=>false end.
End Prov.
Lemma YdjI(fm:fmap varname(v 64))ks vs k:~In k ks ->FLOOKUP(fm|++ZIP(ks,vs))k=FLOOKUP fm k.
Proof.
revert fm vs;induction ks as[|k0 ks IH];intros fm vs N;[reflexivity|];destruct vs as[|v0 vs];[reflexivity|].
change(FLOOKUP((fm|+ (k0,v0)) |++ZIP(ks,vs))k=FLOOKUP fm k).
rewrite IH by(intro I;exact(N(or_intror I)));rewrite FLOOKUP_UPDATE;destruct(decide(k0=k))as[<-|_];[contradiction(N(or_introl eq_refl))|reflexivity].
Qed.
Lemma YdjJ(fm:fmap varname(v 64))ks vs j k:NoDup ks ->length ks=length vs ->nth_error ks j=Some k ->FLOOKUP(fm|++ZIP(ks,vs))k=nth_error vs j.
Proof.
revert fm vs j;induction ks as[|k0 ks IH];intros fm vs j Nd Ln Nj;[destruct j;discriminate Nj|].
destruct vs as[|v0 vs];[discriminate Ln|];cbn in Ln;injection Ln as Ln;inversion Nd as[|? ? Nin Nd'];subst.
change(FLOOKUP((fm|+ (k0,v0)) |++ZIP(ks,vs))k=nth_error(v0::vs)j).
destruct j as[|j];cbn in Nj;cbn[nth_error].
- injection Nj as<-;rewrite YdjI by exact Nin;rewrite FLOOKUP_UPDATE;destruct(decide(k0=k0))as[_|Q];[reflexivity|contradiction Q;reflexivity].
- exact(IH _ vs j Nd' Ln Nj).
Qed.
Lemma YdjK se x sh:sget se x=Some sh ->exists j,nth_error se j=Some(x,sh).
Proof.
induction se as[|[y sh0]r IH];cbn[sget];[discriminate|];destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst;intro E;injection E as ->;exists O;reflexivity.
- intro G;destruct(IH G)as(j&Nj);exists(S j);exact Nj.
Qed.
Lemma YdjL(ps:list(varname*shape))(vs:list(v 64))j p v:LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->
nth_error ps j=Some p ->nth_error vs j=Some v ->snd p=shape_of v.
Proof.
intro R;revert j;induction R as[|p0 v0 ps0 vs0 Hd Tl IH];intros j Np Nv;[destruct j;discriminate Np|].
destruct j;cbn in Np,Nv;[injection Np as<-;injection Nv as<-;exact Hd|exact(IH j Np Nv)].
Qed.
Lemma YOK(ps:list(varname*shape))(vs:list(v 64)):LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->length ps=length vs.
Proof. induction 1;cbn;congruence. Qed.
Lemma YdjM {A B}(f:A->option B)xs ys k y:extra.OPT_MMAP f xs=Some ys ->nth_error ys k=Some y ->exists x,nth_error xs k=Some x/\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;cbn[extra.OPT_MMAP]in M;[injection M as<-;destruct k;discriminate N|].
destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as<-.
destruct k as[|k];cbn in N|-*;[injection N as<-;exists x0;auto|exact(IH ys' k eq_refl N)].
Qed.
Section Entry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_ok {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
chk isW wreq spec inS stat(params f)(env0 spec f)[]bd=true/\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs&Av&L&_)Fc Sp;unfold lookup_code in L;rewrite C in L.
unfold fcheck,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YOK _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdjJ;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split.
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YdjM _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(YdjK ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdjL _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YOK _ _ Rel);lia.
Qed.
End Entry.

 
Section Global.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
 
Inductive act:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
|act0 q u:lreach rb start q u ->act rb start q u
|act1 b0 e0 p s f args bd ls rt q u:act b0 e0 p s ->YN p f args ->isW f=false ->entry_call s f args bd ls rt ->
lreach bd(set_locals ls(dec_clock s))q u ->act bd(set_locals ls(dec_clock s))q u.
Lemma YdjN p(s:state 64 F)q u:reached rb start p s ->lreach p s q u ->reached rb start q u.
Proof. intros Rp R;induction R as[|p0 s0 q0 u0 R IH L];[exact Rp|exact(reached_child _ _ _ _ _ _ IH(Yvb _ _ _ _ L))]. Qed.
Lemma call_child p(s:state 64 F)f args bd ls rt:YN p f args ->entry_call s f args bd ls rt ->child_run p s bd(set_locals ls(dec_clock s)).
Proof. intros Here En;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
Lemma YjR b0 e0 q(u:state 64 F):act b0 e0 q u ->reached rb start q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here _ En R].
- exact(YdjN rb start q u(reached_root _ _)R).
- exact(YdjN _ _ q u(reached_child _ _ _ _ _ _ IH(call_child p s f args bd ls rt Here En))R).
Qed.
Lemma act_step b0 e0 p(s:state 64 F)q u:act b0 e0 p s ->lchild p s q u ->act b0 e0 q u.
Proof.
intros A L;destruct A as[q0 u0 R|b1 e1 p0 s0 f args bd ls rt q0 u0 A0 Here Wf En R];
[apply act0;exact(lrs _ _ _ _ _ _ R L)|exact(act1 _ _ _ _ _ _ _ _ _ _ _ A0 Here Wf En(lrs _ _ _ _ _ _ R L))].
Qed.
Lemma okIx_nil {G}(x:state 64 G):okIx[]x.
Proof. intros i b iv I;destruct I. Qed.
Theorem YdjO b0 e0 q(u:state 64 F):act b0 e0 q u ->exists se env ix,chk isW wreq spec inS stat se env ix q=true/\okH H env u/\okIx ix u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(YdjC isW wreq spec inS stat H rb start C Hd HS _ _ se0 en0[]q u Root Ro(okIx_nil _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdjN rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdjN rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&Ap&Op&Oip&Sp).
pose proof(YdjF isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
destruct(YdjH isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s(YjR _ _ _ _ A)))as(Si&Bds).
pose proof(YP _ _ C _ _(YjR _ _ _ _ A))as Cs.
destruct(entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab&Ob&Sb).
refine(YdjC isW wreq spec inS stat H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]q u Ab Ob(okIx_nil _)Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YjR _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YjR _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
 
Theorem reached_split q(u:state 64 F):reached rb start q u ->(exists b0 e0,act b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act b0 e0 p s/\YN p f args/\isW f=true/\entry_call s f args bd ls rt/\
reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step].
- left;exists rb,start;apply act0,lr0.
- destruct IH as[(b0&e0&A)|(b0&e0&p0&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rw)].
+destruct(YdOJ p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)];[left;exists b0,e0;exact(act_step _ _ _ _ _ _ A L)|].
destruct(isW f)eqn:Wf;[right;exists b0,e0,p,s,f,args,q,ls,rt;repeat split;try assumption;apply reached_root|].
left;exists q,(set_locals ls(dec_clock s));exact(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En(lr0 _ _)).
+right;exists b0,e0,p0,s0,f,args,bd,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ Rw Step).
Qed.
 
Theorem Y8O b0 e0 de dv(s:state 64 F)dst v:act b0 e0(panLang.Store de dv)s ->Yjn de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof. intros A K D V;destruct(YdjO _ _ _ _ A)as(se&env&ix&Ap&Op&Oip&Sp);exact(YdjD isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(YjR _ _ _ _ A))Sp D V). Qed.
Theorem YdjP b0 e0 de dv(s:state 64 F)dst:act b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros A D;destruct(YdjO _ _ _ _ A)as(se&env&ix&Ap&Op&Oip&Sp);exact(YdjE isW wreq spec inS stat H se env ix de dv s dst Hd Ap Op Oip(HGall _ _(YjR _ _ _ _ A))D). Qed.
Theorem YdjQ b0 e0 q(s:state 64 F)f args:act b0 e0 q s ->YN q f args ->isW f=true ->
exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(YdjO _ _ _ _ A)as(se&env&ix&Ap&Op&Oip&Sp).
exact(YdjG isW wreq spec inS stat H env ix f args s Hd(YdjF isW wreq spec inS stat se env ix q f args Ap Here)Wf Op Oip(HGall _ _(YjR _ _ _ _ A))).
Qed.
 


End Global.
End QiA.

Module QCw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma okG_transfer {F} H stat(s u:state 64 F):okG H stat s ->(forall g c,In(g,c)stat ->FLOOKUP(globals u)g=FLOOKUP(globals s)g) ->okG H stat u.
Proof. intros O K g c p I L;rewrite(K g c I)in L;exact(O g c p I L). Qed.
 


Definition gapat(a:prog 64):option(varname*exp 64):=match a with
|panLang.Call(Some(Some(Global,g),None))f[x]=>if bool_decide(f=strlit "alloc")then Some(g,x)else None|_=>None end.
Lemma YdjR a g x:gapat a=Some(g,x) ->a=panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x].
Proof.
unfold gapat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz eqn:?;try discriminate P end).
all:try(injection P as<- <-;match goal with B:bool_decide _=true|- _=>apply bool_decide_spec in B;subst;reflexivity end).
Qed.
Definition gk(d:nat)(k:varname)(p:prog 64):bool:=call_global_check k(preserves_key k d)p.
Definition gpost(d:nat)(a:prog 64)(env:renv):renv:=match gapat a with
|Some(g,x)=>let e':=ck(fun k=>negb(bool_decide(k=g)) &&preserves_key k d(strlit "alloc"))env in
match cval x with Some c=>(g,w2n c)::e' |None=>e' end
|None=>ck(fun k=>gk d k a)env end.
Fixpoint gtrack(d:nat)(env:renv)(p:prog 64):bool:=match p with
|Seq a b=>gtrack d env a&&gtrack d(gpost d a env)b
|If _ a b=>gtrack d env a&&gtrack d env b
|While _ b=>gtrack d(ck(fun k=>gk d k b)env)b
|Dec _ _ _ b=>gtrack d env b
|DecCall _ _ f _ b=>gtrack d(ck(fun k=>preserves_key k d f)env)b
|panLang.Call o f _=>match o with Some(_,Some(_,(_,h)))=>gtrack d(ck(fun k=>preserves_key k d f)env)h|_=>true end
|panLang.Store de dv=>match Yjn de with Some _=>true|None=>match gform de,vsize[]dv with Some(g,c),Some n=>cmem g(c+8*n)env|_,_=>false end end
|StoreByte de _=>match gform de with Some(g,c)=>cmem g(c+1)env|None=>false end
|_=>true end.


Section GT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.








End GT.


 
End QCw.

Module QqO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL Qah QCw.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition statT:renv:=[(strlit "u256_ws",640);(strlit "sha_pad",128);(strlit "pre_hdr_buf",96);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition YdjS(g:varname):list funname:=
if bool_decide(g=strlit "u256_ws")then[strlit "u256_ws_init"]
else if bool_decide(g=strlit "sha_pad")then[strlit "sha256_init"]
else if bool_decide(g=strlit "pre_hdr_buf")then[strlit "evm_init"]
else if bool_decide(g=strlit "b2_v")then[strlit "blake2_init"]
else[strlit "ripemd160_init"].
Definition sallow(g:varname)(f:funname):bool:=negb(memb f(strlit "main"::YdjS g)).
 
Example stat_closed:forallb(fun gc=>forallb(entry_ok(fst gc)(sallow(fst gc)))(functions guestAst))statT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YGn g c:In(g,c)statT ->forallb(entry_ok g(sallow g))(functions guestAst)=true.
Proof. intro I;pose proof stat_closed as A;rewrite forallb_forall in A;exact(A(g,c)I). Qed.
 
Definition root_keeps(rb:prog 64):bool:=forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))rb)statT.
Theorem okG_reached {F} H rb(start:state 64 F):code start=Yi ->root_keeps rb=true ->okG H statT start ->
forall q u,reached rb start q u ->okG H statT u.
Proof.
intros C K O q u R;apply(okG_transfer H statT start u O);intros g c I.
assert(Kg:keeps_key g(sallow g)rb=true)by(unfold root_keeps in K;rewrite forallb_forall in K;exact(K(g,c)I)).
exact(proj2(Yak g(sallow g)(YGn g c I)rb start q u C Kg R)).
Qed.
End QqO.

Module Qt9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL Qah QCw.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition ienv:=list(varname*(N*N)).
Fixpoint iget(ie:ienv)(x:varname):option(N*N):=match ie with[]=>None|(y,b)::r=>if bool_decide(y=x)then Some b else iget r x end.
Definition iok {F}(ie:ienv)(s:state 64 F):=forall x lo hi,In(x,(lo,hi))ie ->exists w,FLOOKUP(locals s)x=Some(ValWord w) /\lo<=w2n w<=hi.
Lemma YdjT ie x b:iget ie x=Some b ->In(x,b)ie.
Proof. induction ie as[|[y c]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
 
Definition rok {F}(rl:list(varname*varname))(s:state 64 F):=forall x y wx wy,In(x,y)rl ->
FLOOKUP(locals s)x=Some(ValWord wx) ->FLOOKUP(locals s)y=Some(ValWord wy) ->w2n wy<=w2n wx.
Definition W64:N:=18446744073709551616.
Definition W63:N:=9223372036854775808.
Fixpoint aev(ie:ienv)(rl:list(varname*varname))(e:exp 64):option(N*N):=match e with
|Const c=>Some(w2n c,w2n c)
|Var Local x=>iget ie x
|Op asm.Add[a;b]=>match aev ie rl a,aev ie rl b with Some(la,ha),Some(lb,hb)=>if ha+hb<?W64 then Some(la+lb,ha+hb)else None|_,_=>None end
|Op asm.Sub[a;b]=>match aev ie rl a,aev ie rl b with
|Some(la,ha),Some(lb,hb)=>if hb<=?la then Some(la-hb,ha-lb)else
match a,b with Var Local x,Var Local y=>if existsb(fun p=>bool_decide(fst p=x) &&bool_decide(snd p=y))rl then Some(0,ha-lb)else None|_,_=>None end
|_,_=>None end
|Panop Mul[a;Const k]=>match aev ie rl a with Some(la,ha)=>if ha*w2n k<?W64 then Some(la*w2n k,ha*w2n k)else None|None=>None end
|_=>None end.
Lemma Y8R {F} ie rl(s:state 64 F):iok ie s ->rok rl s ->forall e lo hi v,aev ie rl e=Some(lo,hi) ->eval s e=Some v ->
exists w,v=ValWord w/\lo<=w2n w<=hi.
Proof.
intros O R;fix IH 1;intros e lo hi v A E;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[aev]in A;try discriminate A.
- injection A as<- <-;cbn[eval]in E;injection E as<-;exists c;split;[reflexivity|lia].
- destruct vk;try discriminate A;destruct(O x lo hi(YdjT _ _ _ A))as(w&L&B);cbn[eval]in E;rewrite L in E;injection E as<-;exists w;auto.
- destruct bop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
+destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
destruct(ha+hb<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as<- <-.
destruct(YIb _ _ _ _ E)as(wa&wb&Ea&Eb& ->).
destruct(IH a la ha _ Aa Ea)as(xa&Qa&Ba);injection Qa as<-;destruct(IH b lb hb _ Ab Eb)as(xb&Qb&Bb);injection Qb as<-.
exists(wa+wb)%w;split;[reflexivity|];rewrite wadd by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;lia);lia.
+destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa& -> &Ba);destruct(IH b lb hb _ Ab Eb)as(xb& -> &Bb).
cbn in E;injection E as<-.
assert(Sub:forall lo' hi',lo'<=w2n xa-w2n xb<=hi' ->w2n xb<=w2n xa ->exists w,ValWord(word_sub xa xb)=ValWord w/\lo'<=w2n w<=hi').
{ intros lo' hi' Bd Le;exists(word_sub xa xb);split;[reflexivity|];rewrite word_sub_w2n;[lia|apply WORD_LS;exact Le]. }
destruct(hb<=?la)eqn:Hl;[apply N.leb_le in Hl;injection A as<- <-;apply Sub;lia|].
destruct a as[ |vka xa'| | | | | | | | | | | | | |];try discriminate A;destruct vka;try discriminate A;
destruct b as[ |vkb xb'| | | | | | | | | | | | | |];try discriminate A;destruct vkb;try discriminate A.
destruct(existsb _ rl)eqn:Ex;[|discriminate A];injection A as<- <-.
apply existsb_exists in Ex as([x0 y0] &I&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1,Q2;cbn in Q1,Q2;subst.
cbn[eval]in Ea,Eb;pose proof(R _ _ _ _ I Ea Eb)as Le;apply Sub;lia.
- destruct pop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
2:{ destruct b;discriminate A. }
destruct b as[k| | | | | | | | | | | | | | |];try discriminate A.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(ha*w2n k<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as<- <-.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa& -> &Ba);cbn in E;injection E as<-.
exists(xa*k)%w;split;[reflexivity|];rewrite YWR by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
 
Definition ikill(x:varname)(ie:ienv):ienv:=filter(fun p=>negb(bool_decide(fst p=x)))ie.
Definition iset(ie:ienv)(x:varname)(b:N*N):ienv:=(x,b)::ikill x ie.
Definition iassign(ie:ienv)(rl:list(varname*varname))(x:varname)(e:exp 64):ienv:=
match aev ie rl e with Some b=>iset ie x b|None=>ikill x ie end.
Definition ijoin(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with Some(l2,h2)=>[(fst p,(N.min(fst(snd p))l2,N.max(snd(snd p))h2))] |None=>[]end)a.
Definition isub(a b:ienv):bool:=forallb(fun p=>match iget a(fst p)with Some(l,h)=>(fst(snd p)<=?l) && (h<=?snd(snd p)) |None=>false end)b.
Definition ikeep(pr:varname->bool)(ie:ienv):ienv:=filter(fun p=>pr(fst p))ie.
Lemma YdjU {F} pr ie(s u:state 64 F):iok ie s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikeep pr ie)u.
Proof. intros O K x lo hi I;unfold ikeep in I;apply filter_In in I as(I&P);cbn in P;rewrite(K x P);exact(O x lo hi I). Qed.
Lemma Y23 {F} x ie(s u:state 64 F):iok ie s ->(forall k,k<>x ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikill x ie)u.
Proof.
intros O K y lo hi I;unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(N:y<>x)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite(K y N);exact(O y lo hi I).
Qed.
Lemma YdjV {F} x b ie(s:state 64 F)w:iok ie s ->fst b<=w2n w<=snd b ->iok(iset ie x b)(set_var x(ValWord w)s).
Proof.
intros O B y lo hi[Eq|I].
- injection Eq as<- Eb;subst b;exists w;split;[exact(YnF _ _ _)|exact B].
- unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(N:x<>y)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite Ys4 by exact N;exact(O y lo hi I).
Qed.
Lemma YdjW {F} a b(s:state 64 F):iok a s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] &Ia&Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as<- <- <-.
destruct(O y l1 h1 Ia)as(w&L&B);exists w;split;[exact L|lia].
Qed.
Lemma YdjX {F} a b(s:state 64 F):iok b s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] &Ia&Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|]eqn:G;[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as<- <- <-.
destruct(O y l2 h2(YdjT _ _ _ G))as(w&L&B);exists w;split;[exact L|lia].
Qed.
Lemma YdjY {F} a b(s:state 64 F):isub a b=true ->iok a s ->iok b s.
Proof.
intros Sb O x lo hi I;unfold isub in Sb;rewrite forallb_forall in Sb;pose proof(Sb _ I)as P;cbn in P.
destruct(iget a x)as[[l h]|]eqn:G;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(O x l h(YdjT _ _ _ G))as(w&L&B);exists w;split;[exact L|lia].
Qed.
 
Section Post.
Variable rl:list(varname*varname).
Definition refT(g:exp 64)(ie:ienv):ienv:=match g with
|Cmp asm.Lower a b=>
let ie1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy)else ie|_,_=>ie end|_=>ie end in
match a with Var Local x=>match aev ie rl b,iget ie1 x with Some(_,hb),Some(lx,hx)=>if(1<=?hb) && (lx<=?hb-1)then iset ie1 x(lx,N.min hx(hb-1))else ie1|_,_=>ie1 end|_=>ie1 end
|Cmp asm.Less(Var Local x)b=>match aev ie rl b,iget ie x with
|Some(_,hb),Some(lx,hx)=>if(hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1)then iset ie x(lx,N.min hx(hb-1))else ie|_,_=>ie end
|_=>ie end.
Lemma lower_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Lower a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\w2n va<w2n vb.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lo va vb)eqn:Lo;[exact(proj1(WORD_LO va vb)Lo)|subst w;contradiction Nz;reflexivity].
Qed.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Lemma lt_small(va vb:word 64):word_lt va vb=true ->w2n va<W63 ->w2n vb<W63 ->w2n va<w2n vb.
Proof.
intros Lt A B;rewrite word_lt_Zs in Lt;unfold Zs in Lt;change(INT_MIN 64)with W63 in Lt;unfold W63 in*.
destruct(N.leb_spec 9223372036854775808(w2n va));[lia|];destruct(N.leb_spec 9223372036854775808(w2n vb));[lia|].
apply Z.ltb_lt in Lt;lia.
Qed.
Lemma refT_ok {F} g ie(s:state 64 F)w:iok ie s ->rok rl s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->iok(refT g ie)s.
Proof.
intros O R G Nz;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
2:{ destruct(less_true s a b w G Nz)as(va&vb&Ea&Eb&Lt).
cbn[refT];destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O].
destruct((hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1))eqn:Cond;[|exact O].
repeat rewrite andb_true_iff in Cond;destruct Cond as(((C1&C2) &_) &_);apply N.ltb_lt in C1,C2.
destruct(Y8R ie rl s O R b lb hb _ Ab Eb)as(xb&Qb&Bb);injection Qb as<-.
destruct(O x lx hx(YdjT _ _ _ Gx))as(wx&Lx&Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
pose proof(lt_small va vb Lt ltac:(lia)ltac:(lia))as Ltn.
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O z lo hi I). }
destruct(lower_true s a b w G Nz)as(va&vb&Ea&Eb&Lt).
cbn[refT].
set(I1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy)else ie|_,_=>ie end|_=>ie end).
assert(O1:iok I1 s).
{ unfold I1;destruct b as[ |vk y| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|exact O];destruct(iget ie y)as[[ly hy]|]eqn:Gy;[|exact O];destruct(la+1<=?hy)eqn:Le;[|exact O].
apply N.leb_le in Le;destruct(Y8R ie rl s O R a la ha _ Aa Ea)as(xa&Qa&Ba);injection Qa as<-.
destruct(O y ly hy(YdjT _ _ _ Gy))as(wy&Ly&By);cbn[eval]in Eb;rewrite Ly in Eb;injection Eb as ->.
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists vb;split;[exact Ly|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O z lo hi I). }
clearbody I1.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O1;destruct vk;try exact O1.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O1].
destruct(iget I1 x)as[[lx hx]|]eqn:Gx;[|exact O1];destruct((1<=?hb) && (lx<=?hb-1))eqn:C;[|exact O1].
apply andb_true_iff in C as(_&C);apply N.leb_le in C.
destruct(Y8R ie rl s O R b lb hb _ Ab Eb)as(xb&Qb&Bb);injection Qb as<-.
destruct(O1 x lx hx(YdjT _ _ _ Gx))as(wx&Lx&Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O1 z lo hi I).
Qed.
 
Definition refF(g:exp 64)(ie:ienv):ienv:=match g with
|Cmp asm.Equal(Var Local x)(Const c)=>match iget ie x with Some(lx,hx)=>if(lx=?w2n c) && (lx+1<=?hx)then iset ie x(lx+1,hx)else ie|None=>ie end
|_=>ie end.
Lemma refF_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refF g ie)s.
Proof.
intros O G;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O;destruct b as[c| | | | | | | | | | | | | | |];try exact O.
cbn[refF];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O];destruct((lx=?w2n c) && (lx+1<=?hx))eqn:C;[|exact O].
apply andb_true_iff in C as(C1&C2);apply N.eqb_eq in C1;apply N.leb_le in C2.
destruct(O x lx hx(YdjT _ _ _ Gx))as(wx&Lx&Bx).
cbn[eval]in G;rewrite Lx in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Ne:wx<>c)by(intro Q;subst;rewrite bool_decide_eq_true_2 in G by reflexivity;vm_compute in G;discriminate G).
assert(Nw:w2n wx<>w2n c)by(intro Q;apply Ne;apply w2n_11;exact Q).
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists wx;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O z lo hi I).
Qed.
End Post.
 
 
Definition iwiden(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with
|Some(l2,h2)=>[(fst p,(if l2<?fst(snd p)then 0 else fst(snd p),if snd(snd p)<?h2 then(if h2<?W63 then W63-1 else W64-1)else snd(snd p)))] |None=>[]end)a.
Lemma YdjZ {F} a b(s:state 64 F):iok a s ->iok(iwiden a b)s.
Proof.
intros O x lo hi I;unfold iwiden in I;apply in_flat_map in I as([y[l1 h1]] &Ia&Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as<- <- <-.
destruct(O y l1 h1 Ia)as(w&L&B);exists w;split;[exact L|].
pose proof(w2n_lt w)as Lw;change(dimword 64)with 18446744073709551616 in Lw;unfold W64.
destruct(l2<?l1);destruct(N.ltb_spec h1 h2);try destruct(N.ltb_spec h2 W63);unfold W63 in*;lia.
Qed.
Fixpoint ifix(f:ienv->ienv)(n:nat)(J:ienv):option ienv:=match n with O=>None
|S n=>if isub(f J)J then Some J else ifix f n(iwiden J(f J))end.
Lemma Ydja {F} f n J0 J:ifix f n J0=Some J ->isub(f J)J=true/\forall s:state 64 F,iok J0 s ->iok J s.
Proof.
revert J0;induction n as[|n IH];intros J0 E;cbn in E;[discriminate E|].
destruct(isub(f J0)J0)eqn:Sb;[injection E as<-;split;[exact Sb|auto]|].
destruct(IH _ E)as(C&M);split;[exact C|intros s O;apply M,YdjZ,O].
Qed.
Lemma Ydjb f n J:isub(f J)J=true ->ifix f(S n)J=Some J.
Proof. intro C;cbn;rewrite C;reflexivity. Qed.
Section PostDef.
Variable rl:list(varname*varname).
Fixpoint post(p:prog 64)(ie:ienv){struct p}:ienv:=match p with
|Assign Local x e=>iassign ie rl x e
|Seq a b=>ijoin(post a ie)(post b(post a ie))
|Dec y _ e b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(iassign ie rl y e))
|If _ a b=>ijoin(post a ie)(post b ie)
|While g b=>match ifix(fun J0=>post b(refT rl g J0))8 ie with Some J1=>J1|None=>ikeep(fun k=>keeps_local k p)ie end
|DecCall y _ _ _ b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(ikill y ie))
|_=>ikeep(fun k=>keeps_local k p)ie end.
Definition rlkeep(p:prog 64):bool:=forallb(fun xy=>keeps_local(fst xy)p&&keeps_local(snd xy)p&&nobind(fst xy)p&&nobind(snd xy)p)rl.
End PostDef.
Lemma Ydjc rl a b:rlkeep rl(Seq a b)=true ->rlkeep rl a=true/\rlkeep rl b=true.
Proof.
unfold rlkeep;rewrite !forallb_forall;intro H;split;intros xy I;pose proof(H xy I)as P;cbn[keeps_local nobind]in P;
repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
Qed.
Lemma Ydjd {F} rl p(s t:state 64 F)r:rlkeep rl p=true ->rok rl s ->evaluate(p,s)=(r,t) ->Y7F r ->rok rl t.
Proof.
intros K R E N x y wx wy I Lx Ly;unfold rlkeep in K;rewrite forallb_forall in K;pose proof(K(x,y)I)as P;cbn[fst snd]in P.
repeat rewrite andb_true_iff in P;destruct P as(((Kx&Ky) &_) &_).
rewrite(YeG x(p,s)Kx r t E N)in Lx;rewrite(YeG y(p,s)Ky r t E N)in Ly;exact(R x y wx wy I Lx Ly).
Qed.
Lemma Ydje {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) ->Y7F r ->
exists val u last,child_run(DecCall k sh f args q)s q(set_var k val(set_locals(locals s)u)) /\
evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(clock s=?0)eqn:C;[injection E as<- _;destruct Nr as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r0|]z]eqn:Run;[destruct r0|];
try solve[injection E as<- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- _;destruct Nr as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r' last]eqn:Body;injection E as<- <-.
exists v,z,last;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|reflexivity]].
Qed.
Theorem Ydjf {F} rl(x:prog 64*state 64 F):forall ie r t,rlkeep rl(fst x)=true ->iok ie(snd x) ->rok rl(snd x) ->
evaluate x=(r,t) ->Y7F r ->iok(post rl(fst x)ie)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ie r t K O R E N.
assert(Desc:forall q u,child_run p st q u ->forall ie' rr v,rlkeep rl q=true ->iok ie' u ->rok rl u ->evaluate(q,u)=(rr,v) ->Y7F rr ->iok(post rl q ie')v).
{ intros q u Step ie' rr v Kq Oq Rq Ev Nv;exact(IH(q,u)(YL9 _ _ _ _ Step)ie' rr v Kq Oq Rq Ev Nv). }
assert(Dflt:iok(ikeep(fun k=>keeps_local k p)ie)t).
{ apply(YdjU _ ie st t O);intros k Kk;exact(YeG k(p,st)Kk r t E N). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
try exact Dflt.
-   cbn[post].
pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
assert(Kd:rlkeep rl p=true/\forall xy,In xy rl ->fst xy<>x/\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_&_) & (N1&_)) & (N2&_));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp&Nx).
assert(Oi:iok(iassign ie rl x e)(set_var x val st)).
{ unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
- destruct(Y8R ie rl st O R e lo hi val A V)as(w& -> &Bw);exact(YdjV x(lo,hi)ie st w O Bw).
- apply(Y23 x ie st _ O);intros k Nk;apply Ys4;intro Q;exact(Nk(eq_sym Q)). }
assert(Ri:rok rl(set_var x val st)).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na&Nb);cbn in Na,Nb.
rewrite Ys4 in La by(intro Q;exact(Na(eq_sym Q)));rewrite Ys4 in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ _ Kp Oi Ri B N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+apply filter_In in I as(I&P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L,FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
-   destruct vk;[|exact Dflt];cbn[post].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|destruct N as[D|[D|D]];discriminate D].
unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
+destruct(Y8R ie rl st O R e lo hi v A V)as(w& -> &Bw);exact(YdjV x(lo,hi)ie st w O Bw).
+apply(Y23 x ie st _ O);intros k Nk;apply Ys4;intro Q;exact(Nk(eq_sym Q)).
-   cbn[post];destruct(Ydjc rl p1 p2 K)as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as<- <-;apply YdjW;exact(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L N).
+apply YdjX.
pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L(or_introl eq_refl))as O1.
exact(Desc _ _(seq_right_run _ _ _ _ L)_ _ _ K2 O1(Ydjd rl p1 st u None K1 R L(or_introl eq_refl))E N).
-   cbn[post].
assert(K12:rlkeep rl p1=true/\rlkeep rl p2=true).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K;split;rewrite forallb_forall;intros xy I;pose proof(K xy I)as P;
cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _).
+apply YdjW;exact(Desc _ _ Step _ _ _(proj1 K12)O R E N).
+apply YdjX;exact(Desc _ _ Step _ _ _(proj2 K12)O R E N).
-   cbn[post].
destruct(ifix(fun J0=>post rl p(refT rl e J0))8 ie)as[J|]eqn:Fx;[|exact Dflt].
destruct(Ydja(F:=F)_ _ _ _ Fx)as(Cl&Mono);pose proof(Mono st O)as OJ.
assert(Kb:rlkeep rl p=true)by(unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;exact P).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact OJ].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
assert(Or:iok(refT rl e J)(dec_clock st))by exact(refT_ok rl e J st w OJ R G Nz).
assert(Rd:rok rl(dec_clock st))by exact R.
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
assert(BodyOk:forall rr,o=rr ->Y7F rr ->iok J u).
{ intros rr ->Nr;exact(YdjY _ _ u Cl(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ _ Kb Or Rd B Nr)). }
destruct o as[res|].
+destruct res;
try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as<- <-;exact(BodyOk _ eq_refl(or_intror(or_introl eq_refl)))].
pose proof(BodyOk _ eq_refl(or_intror(or_intror eq_refl)))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))J _ _ K Ou
(Ydjd rl p(dec_clock st)u _ Kb Rd B(or_intror(or_intror eq_refl)))E N)as Fin.
cbn[post]in Fin;rewrite(Ydjb _ 7 J Cl)in Fin;exact Fin.
+pose proof(BodyOk _ eq_refl(or_introl eq_refl))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))J _ _ K Ou
(Ydjd rl p(dec_clock st)u _ Kb Rd B(or_introl eq_refl))E N)as Fin.
cbn[post]in Fin;rewrite(Ydjb _ 7 J Cl)in Fin;exact Fin.
-   cbn[post].
destruct(Ydje _ _ _ _ _ _ _ _ E N)as(val&u&last&Child&Ev& ->).
assert(Kd:rlkeep rl p=true/\forall xy,In xy rl ->fst xy<>x/\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_&_) & (N1&_)) & (N2&_));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp&Nx).
assert(Oi:iok(ikill x ie)(set_var x val(set_locals(locals st)u))).
{ apply(Y23 x ie st _ O);intros k Nk;rewrite Ys4 by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
assert(Ri:rok rl(set_var x val(set_locals(locals st)u))).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na&Nb);cbn in Na,Nb.
rewrite Ys4 in La by(intro Q;exact(Na(eq_sym Q)));rewrite Ys4 in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _ Child _ _ _ Kp Oi Ri Ev N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+apply filter_In in I as(I&P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L;cbn[res_var];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
Qed.
 
Definition vsz(se:senv)(e:exp 64):option N:=match e with
|RField _(Var Local x)=>match sget se x with Some(Comb shs)=>if forallb(fun sh=>match sh with One=>true|_=>false end)shs then Some 1 else None|_=>None end
|_=>vsize se e end.
Lemma Ydjg {F} se(s:state 64 F)e vv n:sok se s ->eval s e=Some vv ->vsz se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[ | |es|i e1| | | | | | | | | | | |];try exact(Ydj3 se s _ vv n So E V).
cbn[vsz]in V;destruct e1 as[ |vk x| | | | | | | | | | | | | |];try discriminate V;destruct vk;try discriminate V.
destruct(sget se x)as[[|shs|nm]|]eqn:G;try discriminate V;destruct(forallb _ shs)eqn:A;[injection V as<-|discriminate V].
destruct(So x _ G)as(w&L&Sw);cbn[eval]in E;rewrite L in E.
destruct w as[wv|vs|nm fs];cbn in Sw;try discriminate Sw;injection Sw as Sw.
destruct(i<?LENGTH vs)eqn:Li;[injection E as<-|discriminate E];apply N.ltb_lt in Li.
assert(Iv:In(EL i vs)vs).
{ assert(LL:forall l:list(panSem.v 64),LENGTH l=N.of_nat(length l))by(clear;induction l as[|a r IH];cbn[LENGTH length];[reflexivity|rewrite IH;lia]).
rewrite EL_nth by exact Li;apply nth_In;rewrite LL in Li;lia. }
rewrite forallb_forall in A;pose proof(A(shape_of(EL i vs)))as P.
rewrite<-Sw in P;specialize(P(in_map _ _ _ Iv)).
destruct(EL i vs)as[wv| |];cbn in P;try discriminate P;reflexivity.
Qed.
Section Track.
Variable rl:list(varname*varname).
Variable stat:renv.
Definition ipat2(e:exp 64):option(varname*exp 64*word 64):=match e with
|Op asm.Add[Var Local b;Panop Mul[E;Const k]]=>Some(b,E,k) |_=>None end.
Lemma Ydjh e b E k:ipat2 e=Some(b,E,k) ->e=Op asm.Add[Var Local b;Panop Mul[E;Const k]].
Proof. unfold ipat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <- <-;reflexivity. Qed.
Definition gpat2(e:exp 64):option(varname*exp 64*word 64):=match e with
|Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(g,E,k) |_=>None end.
Lemma Ydji e g E k:gpat2 e=Some(g,E,k) ->e=Op asm.Add[Var Global g;Panop Mul[E;Const k]].
Proof. unfold gpat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <- <-;reflexivity. Qed.
 
Definition iptr(env:renv)(ie:ienv)(e:exp 64)(n:N):bool:=match ipat2 e with
|Some(b,E,k)=>match aev ie rl E with Some(_,h)=>cmem b(h*w2n k+n)env|None=>ptr_ok env e n end
|None=>match gpat2 e with
|Some(g,E,k)=>match aev ie rl E,aget stat g with Some(_,h),Some r=>(h*w2n k+n<=?r) |_,_=>ptr_ok env e n end
|None=>ptr_ok env e n end end.
Lemma Ydjj {F} H env ie(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->rok rl s ->iptr env ie e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(Ydiy H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Ydiy H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(Ydiy H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(Ydji e g E0 k Gp)as ->.
destruct(YIb _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(Ydiu _ _ _ Ag)Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y8R ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YWR by exact Mk';lia);rewrite YWR by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Ydiy H env s _ n a Hd O P E)].
pose proof(Ydjh e b E0 k Ip)as ->.
destruct(Ydix _ _ _ P)as(r&Ir&Le).
destruct(YIb _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y8R ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YWR by exact Mk';lia);rewrite YWR by exact Mk';lia.
Qed.
Fixpoint itrk(se:senv)(env:renv)(ie:ienv)(p:prog 64):bool:=match p with
|Seq a b=>rlkeep rl a&&itrk se env ie a&&itrk se(ck(fun k=>keeps_local k a)env)(post rl a ie)b
|If g a b=>itrk se env(refT rl g ie)a&&itrk se env(refF g ie)b
|While g b=>rlkeep rl b&&match ifix(fun J0=>post rl b(refT rl g J0))8 ie with
|Some J=>itrk se(ck(fun k=>keeps_local k b)env)(refT rl g J)b|None=>false end
|Dec y sh e b=>itrk((y,sh)::se)(decenv stat y e env)(iassign ie rl y e)b
|DecCall y sh _ _ b=>itrk((y,sh)::se)(ck(neqv y)env)(ikill y ie)b
|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>itrk(srem key se)(ck(neqv key)env)(ikill key ie)h|_=>true end
|panLang.Store de dv=>match Yjn de with Some _=>true|None=>match vsz se dv with Some n=>iptr env ie de(8*n) |None=>false end end
|StoreByte de _=>iptr env ie de 1
|_=>true end.
Section TA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis Hd:H<dimword 64.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis RK:forall p(s:state 64 F),lreach b e p s ->rok rl s.
Lemma Ydjk(s:state 64 F)x e0 val ie:iok ie s ->rok rl s ->eval s e0=Some val ->iok(iassign ie rl x e0)(set_var x val s).
Proof.
intros O R V;unfold iassign;destruct(aev ie rl e0)as[[lo hi]|]eqn:A.
- destruct(Y8R ie rl s O R e0 lo hi val A V)as(w& -> &Bw);exact(YdjV x(lo,hi)ie s w O Bw).
- apply(Y23 x ie s _ O);intros k Nk;apply Ys4;intro Q;exact(Nk(eq_sym Q)).
Qed.
Lemma Ydjl se env ie p(s:state 64 F)q u:lreach b e p s ->itrk se env ie p=true ->okH H env s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ie',itrk se' env' ie' q=true/\okH H env' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi So L;pose proof(RK _ _ At)as R.
destruct L;cbn[itrk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(iassign ie rl x e0);split;[exact A|split;[|split]].
+exact(YdjA(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env s x e0 val Hd O(HG _ _ At)H0).
+exact(Ydjk s x e0 val ie Oi R H0).
+exact(YEp se s x sh val So(eq_sym H1)).
- exists se,env,ie;split;[tauto|split;[|split];assumption].
- destruct A as((Ka&_) &Ab);exists se,(ck(fun k=>keeps_local k p)env),(post rl p ie);split;[exact Ab|split;[|split]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeG k(p,s)K None u H0(or_introl eq_refl)).
+exact(Ydjf rl(p,s)ie None u Ka Oi R H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YEW(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+exists se,env,(refT rl g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_true_iff in Z;exact(refT_ok rl g ie s w Oi R H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+exists se,env,(refF g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Oi H0).
- destruct A as(Kb&A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydja(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(refT rl g J);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+lazymatch goal with G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s))end.
+intros x sh G;exact(So x sh G).
- destruct A as(Kb&A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydja(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>
assert(NE:Y7F r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),J;split;[cbn[itrk];rewrite Kb,(Ydjb _ 7 J Cl),YdP9;exact A|split;[|split]];
[apply(okH_keep H env _ s u O);intros k K;exact(YeG k(p,dec_clock s)K r u Ev NE)
|refine(YdjY _ _ u Cl(Ydjf rl(p,dec_clock s)(refT rl g J)r u Kb _ R Ev NE));exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEW(p,dec_clock s)r u Ev NE))]end.
- exists(srem key se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+apply(Y23 key ie s _ Oi);intros k Nk;rewrite Ygt by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Y8m se s _ key So);intros x N;rewrite Ygt by(intro Q;exact(N(eq_sym Q)));reflexivity.
- exists((key,sh)::se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+apply(Y23 key ie s _ Oi);intros k Nk;rewrite Ygt by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exact(YEp se _ key sh val So' H2).
Qed.
Theorem Ydjm se env ie q(u:state 64 F):itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ie',itrk se' env' ie' q=true/\okH H env' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ie;auto|].
destruct IH as(se' &env' &ie' &A' &O' &Oi' &S');exact(Ydjl se' env' ie' p s q u R A' O' Oi' S' L).
Qed.
Theorem Ydjn se env ie de dv(s:state 64 F)dst v:itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->
lreach b e(panLang.Store de dv)s ->Yjn de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A O Oi So R K D V;destruct(Ydjm se env ie _ s A O Oi So R)as(se' &env' &ie' &A' &O' &Oi' &S').
cbn[itrk]in A';rewrite K in A';destruct(vsz se' dv)as[n|]eqn:Vs;[|discriminate A'].
rewrite(Ydjg se' s dv v n S' V Vs);exact(Ydjj H env' ie' s de(8*n)dst Hd O'(HG _ _ R)Oi'(RK _ _ R)A' D).
Qed.
End TA.
End Track.
End Qt9.

Module QIY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QbX Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL Qah QCw QqO Qt9 QdZ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YYQ:=Yh guestFn_divmnu.
Definition dv_ps:=params(strlit "divmnu").
Definition dv_rl:=[(strlit "m",strlit "n")].
Definition dv_env:renv:=[(strlit "q",128);(strlit "r",64)].
Definition dv_ie:ienv:=[(strlit "m",(1,16));(strlit "n",(1,8))].
Example dv_checked:itrk dv_rl statT dv_ps dv_env dv_ie YYQ=true/\
(keeps_local(strlit "m")YYQ&&nobind(strlit "m")YYQ&&keeps_local(strlit "n")YYQ&&nobind(strlit "n")YYQ)=true/\
root_keeps YYQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydjo {F}(e s:state 64 F)H de dv dst v:code e=Yi ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
lreach YYQ e(panLang.Store de dv)s ->Yjn de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So G Rs K D V.
destruct dv_checked as(A&Kmn&Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km&Nm) &Kn) &Nn).
assert(HG:forall p(x:state 64 F),lreach YYQ e p x ->okG H statT x).
{ intros p x Rx;exact(okG_reached H YYQ e C Rk G p x(Yac _ _ _ _ Rx)). }
assert(RK:forall p(x:state 64 F),lreach YYQ e p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as<- <-.
rewrite(YiH _ _ e p x(proj2(andb_true_iff _ _)(conj Km Nm))Rx)in La.
rewrite(YiH _ _ e p x(proj2(andb_true_iff _ _)(conj Kn Nn))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
exact(Ydjn dv_rl statT H YYQ e Hd HG RK dv_ps dv_env dv_ie de dv s dst v A O Oi So Rs K D V).
Qed.
End QIY.

Module Qci.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QbX Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL Qah QCw QqO Qt9 QdZ QIY Qa2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Fixpoint subs(p:prog 64):list(prog 64):=p::match p with
|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>subs b
|Seq a b|If _ a b=>subs a++subs b
|panLang.Call(Some(_,Some(_,(_,h))))_ _=>subs h
|_=>[]end.
Lemma Ydjp p:In p(subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma Ydjq:forall p q r,In q(subs p) ->In r(subs q) ->In r(subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;
try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;
first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma lchild_sub {F} p(s:state 64 F)q u:lchild p s q u ->In q(subs p).
Proof.
destruct 1;cbn[subs];try(right;apply Ydjp);try(right;apply in_app_iff;left;apply Ydjp);try(right;apply in_app_iff;right;apply Ydjp).
- destruct(negb _);right;apply in_app_iff;[left|right];apply Ydjp.
- left;reflexivity.
Qed.
Lemma lreach_sub {F} root(e:state 64 F)q u:lreach root e q u ->In q(subs root).
Proof. induction 1 as[|p s q u R IH L];[apply Ydjp|exact(Ydjq _ _ _ IH(lchild_sub _ _ _ _ L))]. Qed.
Fixpoint callees(p:prog 64):list funname:=match p with
|Dec _ _ _ b|While _ b=>callees b
|Seq a b|If _ a b=>callees a++callees b
|DecCall _ _ g _ b=>g::callees b
|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h|_=>[]end
|_=>[]end.
Lemma YJU:forall p q f args,In q(subs p) ->YN q f args ->In f(callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[subs]in Iq;cbn[callees];destruct Iq as[<-|Iq];
try(cbn[YN]in Here;try contradiction;destruct Here as[->_];left;reflexivity);
try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;
first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq
|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition bodyof(f:funname):prog 64:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma entry_body {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->b=bodyof f.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold bodyof.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
Section Closure.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:list funname).
Hypothesis Cs:code start=Yi.
Hypothesis Croot:forall f,In f(callees root) ->In f C.
Hypothesis Cclosed:forall g f,In g C ->In f(callees(bodyof g)) ->In f C.
Theorem Ydjr q(u:state 64 F):reached root start q u ->lreach root start q u \/exists g,In g C/\In q(subs(bodyof g)).
Proof.
induction 1 as[|p s q u R IH Step];[left;apply lr0|].
pose proof(YP _ _ Cs _ _ R)as Cp.
destruct(YdOJ p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)].
- destruct IH as[A|(g&Ig&Iq)];[left;exact(lrs _ _ _ _ _ _ A L)|right;exists g;split;[exact Ig|exact(Ydjq _ _ _ Iq(lchild_sub _ _ _ _ L))]].
- right;exists f;rewrite(entry_body s f args q ls rt Cp En);split;[|apply Ydjp].
destruct IH as[A|(g&Ig&Ip)].
+exact(Croot f(YJU _ _ f args(lreach_sub _ _ _ _ A)Here)).
+exact(Cclosed g f Ig(YJU _ _ f args Ip Here)).
Qed.
End Closure.
Definition nostore(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false|_=>true end.
 
Definition dvC:=[strlit "nlz32";strlit "div64by32"].
Example dvC_ok:forallb(fun f=>memb f dvC)(callees YYQ)=true/\
forallb(fun g=>forallb(fun f=>memb f dvC)(callees(bodyof g)))dvC=true/\
forallb(fun g=>forallb nostore(subs(bodyof g)))dvC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem Ydjs {G}(e s:state 64 G)H de dv dst v:code e=Yi ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
reached YYQ e(panLang.Store de dv)s ->Yjn de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So Gk Rs K D V.
destruct dvC_ok as(A1&A2&A3).
destruct(Ydjr YYQ e dvC C
(fun f I=>Yri f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>Yri f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))_ _ Rs)as[L|(g&Ig&Iq)].
- exact(Ydjo e s H de dv dst v C Hd O Oi R So Gk L K D V).
- exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
Qed.
End Qci.

Module Qal2.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QpJ QcX QaT QaVH QaSj QaDb QaKx QaSx QaSo Qaet Qaeu QaKF QaCu QaSf QaSg QaSh Qa8G QB7 QaWC QrC Qo9 QaWD QDP Q0r QaWH Qa78 Qa17 Qhq Qa14 Qa1D Qa6z Qa1C Qa6 Qa1B Qa1A Qa79 Qa19 Qa16 Qak Qwl QaWI QaG QaK QaWW QaWY QaWU QaWJ QaVc QaVK QN Qc5 Qac QU5 Qay QaWe QaWh QaWm Qa10 Qaw QaWc Qa0Z Qa0n QaP Qbf Qa75 QbL Qa0Y QcK Qa1J Qa0X Q8i QfR QaWd QaWK Qeg Qa0 QaD Qiw Qa18 QaZ Qa7A QaWA Qa11 QaO QaL1 Qoc Qws QaVI QaWB QfD QaWP Qm1 QaWs QaWO QaNI QaNL QaNM QaVb Qav Qae QT QU QQ QyM Qah QaWw.

Import QaWu QaWN Qo4 QaWL QaS Qad QZ QaWE QaWS QaWT QaWZ QaWn QaWo QaWp QaWM QaWx QaWt QaWv QBy.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Example leaf_item_binding:
YaH3=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(YcnU(strlit "arr")1)YcnY.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example leaf_constructor_lookup:
FLOOKUP Yi(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(Yh guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

 
Theorem Ydjt {F}(s t:state 64 F)hp fp sp arr path path_len flag p n lo hi out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->YuF s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(YaH3,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr/\memory t(hp+n2w 56)%w=panSem.Word len/\
lo<=w2n ptr/\w2n ptr+w2n len<=hi/\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(YaH7 s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned&_&_).
rewrite leaf_item_binding in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args&body&ls&rt&val&parsed&last&Args&Look&Parse&Tail& ->).
destruct(YcnW s parsed(strlit "arr")arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)
as(tag&ptr&len&total& -> &Lo&Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QrC.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YXr _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped&Ordered&Pointers&_&_).
unfold YcnY in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)
as(values&leaf&le&sh&result&made&last' &Values&Lookup&Construct&Finish& ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as<-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY|+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:Ya make(strlit "nib")path/\Ya make(strlit "nlen")path_len/\
Ya make(strlit "vptr")ptr/\Ya make(strlit "vlen")len).
{ unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A&B&X&Y).
pose proof(YcnX make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)
as(_&Ptr&Len).
pose proof(YcHr make made hp path path_len ptr len result C
(proj1 Pointers)A B X Y Construct)as Tag.
assert(Sc:YCa(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(YaAQ make made hp result C(proj1 Pointers) (proj1(proj2 Ordered))Sc Construct)
as(-> &_&_&_).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:Ya leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:Ya leaf_entry(strlit "p")p/\Ya leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval&Nval).
destruct(YcO _ _ _ _ _ _ Finish)as(u&First&Next).
destruct(YcO _ _ _ _ _ _ Next)as(v&Second&Return).
destruct(Ybj _ _ _ _ First)as(Lu&_).
assert(Lf:Ya u(strlit "lf")hp)by(unfold Ya;now rewrite Lu).
assert(Nf:Ya u(strlit "n")n)by(unfold Ya;now rewrite Lu).
destruct(YbH leaf_entry u _(Var Local(strlit "p"))_ _(Ybd leaf_entry _ _(n2w 8)Leaf)Pval First)as(_&_&Keep1).
destruct(YbH u v _(Var Local(strlit "n"))_ _(Ybd u _ _(n2w 16)Lf)Nf Second)as(_&Stored2&Keep2).
pose proof(f_equal(@memory _ _) (YbVS _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off[->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite<-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
Qed.
Definition YSQ {F}(s:state 64 F)(live:word 64->Prop)kinds:=
holds(YceI live)(memory s) /\YdR3 s live kinds.
 
Lemma Ydju {F}(s t:state 64 F)hp live kinds:Yj6(w2n hp)live kinds ->YSQ s live kinds ->
YUM s t hp ->YSQ t live kinds.
Proof.
intros Blocks(Cache&Edges)Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Ydl(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
split.
- apply(holds_local(YceI live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YoT(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite Field by(first[exact I|rewrite K;cbn[Ydl];lia]);exact E.
+intros i B;unfold Ynf,slot_address;rewrite Field by(first[exact I|rewrite K;cbn[Ydl];lia]);exact(E i B).
Qed.
 
Lemma Ydjv {F}(s:state 64 F)live kinds base k:YSQ s live kinds ->~live base ->
aligned 3 base ->ordinaryDomain(base+n2w 16)%w ->w2n(theWord(memory s(base+n2w 16)%w))<=heapEnd ->
match k with hashed_block=>True|extension_block=>theWord(memory s(base+n2w 48)%w)<>base
|branch_block=>forall i,i<16 ->Ynf(memory s)base i<>base|leaf_block=>True end ->
YSQ s(fun n=>live n \/n=base)(Yht kinds base k).
Proof.
intros(Cache&Edges)Fresh Al Dom Len Own;split.
- intros n[I| ->];[exact(Cache n I)|exact(conj Al(conj Dom Len))].
- intros n[I| ->].
+unfold Yht;destruct(decide(n=base))as[->|_];[contradiction|exact(Edges n I)].
+unfold Yht;destruct(decide(base=base))as[_|N];[exact Own|contradiction].
Qed.
Lemma fresh_cache_domain(base:word 64):sourceBase<=w2n base ->w2n base+32<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w 16)%w.
Proof.
intros Low High Al;assert(P:w2n(base+n2w 16)%w=w2n base+16)by(apply Yq;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply Y7f;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+16)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al;reflexivity.
Qed.
Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->Yj6 hp live kinds ->Yj6 upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:
Yj6(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\Yht kinds base kind node=kinds node.
Proof.
intros(Fit&_)Grow n In;split;[left;exact In|].
unfold Yht;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Ydl]in Fit;lia.
Qed.
End Qal2.

Module Qal3.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qck QaT QcP QaM Qi0 Qao QqC QHd QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qws QZ QaS QEQ QdE Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn.

Import Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh.

Import QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QaKs.

Import QaKt QaAE QaZ QaB QaN QUh Qa6S Qay Qam QaKv QYm QaKy Q0c QaKx QyM.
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

Import alignment.
Import finite_map alist.
Import panSem.
Import asm.

Import Base.
Import alignment.
Import QaKy QUh QBy Qaeu Qal2 Qoc Qws QaSf QfD QaSj QaKx QBC QfE Qad QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition node_cells(kinds:word 64->trie_block_kind)(live:word 64->Prop)(a:word 64):Prop:=exists n,live n/\w2n n<=w2n a/\w2n a+8<=w2n n+Ydl(kinds n).
Definition Ydjw(m:Yyy)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(m(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->Ynf m n i<>n|leaf_block=>True end.
Definition Ydjx(hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(Ylz kinds live)m/\holds(YdRD hp kinds live)m/\
holds(YceI live)m/\Ydjw m kinds live/\(forall n,live n ->w2n n+Ydl(kinds n)<=w2n hp)|}.
intros m m' Same(G&V&C&E&B).
assert(Field:forall n o,live n ->o+8<=Ydl(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
rewrite P;lia. }
split;[|split;[|split;[|split;[|exact B]]]].
- apply(holds_local _ m m');[|exact G];intros a(n&In&Edge).
pose proof(B n In);pose proof(w2n_lt hp);destruct(YcHx(kinds n)n a ltac:(lia)Edge);apply Same;exists n;split;[exact In|lia].
- apply(holds_local _ m m');[|exact V];intros a Cell;destruct(YceP _ _ _ Cell)as(n&off&In& -> &Fit&_);exact(Field n off In Fit).
- apply(holds_local _ m m');[|exact C];intros a(n&In& ->);apply Field;[exact In|pose proof(YoT(kinds n));lia].
- intros n In;pose proof(E n In)as En;destruct(kinds n)eqn:K;try exact En.
+rewrite Field by(first[exact In|rewrite K;cbn[Ydl];lia]);exact En.
+intros i I;unfold Ynf,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[Ydl];lia]);exact(En i I).
Defined.

Lemma Ydjy {F}(s:state 64 F)hp live kinds:YJW s hp live kinds<->
Yo s hp/\Yj6(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\holds(Ydjx hp kinds live)(memory s).
Proof.
split.
- intros(H&B&G&Fl&V&C&E);split;[exact H|split;[exact B|split;[exact Fl|]]].
exact(conj G(conj V(conj C(conj E(proj1 B))))).
- intros(H&B&Fl&G&V&C&E&_);exact(conj H(conj B(conj G(conj Fl(conj V(conj C E)))))).
Qed.
 
Lemma Ydjz hp kinds live out:Yj6(w2n hp)live kinds ->(forall n,live n ->Ygs out<=w2n n) ->
owned_below(Ydjx hp kinds live)hp/\YxW(Ydjx hp kinds live)Yc8 Yc7 out.
Proof.
intros(Fit&_)Above.
assert(Range:forall a,cells(Ydjx hp kinds live)a ->Ygs out<=w2n a/\w2n a+8<=w2n hp).
{ intros a(n&In&L&U);specialize(Fit n In);specialize(Above n In);lia. }
split;[intros a R;exact(proj2(Range a R))|apply YcFQ;intros a R;exact(proj1(Range a R))].
Qed.
 
Definition Ydk0(m:Yyy)(h:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=
forall n off,live n ->YSw(kinds n)=Some off ->
(n2w 0<+theWord(m(n+n2w(off+8))%w))%w=true ->
YdRB(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))<=w2n h \/w2n h+16<=w2n(byte_align(theWord(m(n+n2w off)%w))).
Definition YMZ(h hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(Ydjx hp kinds live)m/\Ydk0 m h kinds live|}.
intros m m' Same(D&A);split;[exact(holds_local(Ydjx hp kinds live)m m' Same D)|].
destruct D as(_&_&_&_&B).
assert(Field:forall n o,live n ->o+8<=Ydl(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
rewrite P;lia. }
intros n off In Key;assert(Fit:off+16<=Ydl(kinds n))by(destruct(kinds n);cbn[YSw Ydl]in Key|-*;try discriminate;injection Key as<-;lia).
rewrite !Field by(first[exact In|lia]);exact(A n off In Key).
Defined.
Lemma Ydk1 h hp hp' kinds live m:w2n hp<=w2n hp' ->holds(YMZ h hp kinds live)m ->holds(YMZ h hp' kinds live)m.
Proof.
intros G((Gr&V&C&E&B) &A);split;[|exact A].
split;[exact Gr|split;[exact(YdRI hp hp' kinds live m G V)|split;[exact C|split;[exact E|intros n In;pose proof(B n In);lia]]]].
Qed.




 


 
Definition Ydk2 {F}(s:state 64 F)h root:=exists hp out sec live kinds,
Yo s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\
Ygs out<=w2n h/\(forall n,live n ->Ygs out<=w2n n) /\
(forall n,live n ->w2n n+Ydl(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
Yj6(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\
holds(YMZ h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=Word sec/\YgC live root.






 
End Qal3.

Module Qal4.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qck QaT QcP QaM Qi0 Qao QqC QHd QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qws QZ QaS QEQ QdE Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn.

Import Q0r Q1b Q0W QUo Q0H Qaw QaL1 Qa3 Qrh.

Import QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QaKs.

Import QaKt QaAE QaZ QaB QaN QUh Qa6S Qay Qam QaKv QYm QaKy Q0c QaKx QyM.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import QaKy QUh QBy Qaeu Qoc Qws QaSf QfD QaSj QaKx QBC QfE Qad QaO Qal3 QaKH Qcv Qdy Qal2 QB7 Qaw QaWD Qbi.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ydk3(base:word 64)o:sourceBase<=w2n base ->o mod 8=0 ->w2n base+o+8<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w o)%w.
Proof.
intros Low Om High Al;assert(P:w2n(base+n2w o)%w=w2n base+o)by(apply Yq;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply Y7f;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al,Om;reflexivity.
Qed.
 
Definition YzI(hp h:word 64)kinds(live:word 64->Prop)(ptr len:word 64):Prop:=
YdRC hp kinds live ptr len/\((n2w 0<+len)%w=true ->YdRB ptr len<=w2n h \/w2n h+16<=w2n(byte_align ptr)).
 


 
End Qal4.

Module Qal5.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QYm QaKv QyM QaKx QaKy QRm QaLn QaLl.
Import alignment.
Import Q0X QSB Q3g QHs.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygs out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\
holds(Y8z h root sec)(memory s) /\Yj6(w2n hp)live kinds/\holds(Ylz kinds live)(memory s) /\YgC live root/\Yvk s(w2n hp)live kinds/\Ywa s(w2n h+16)live kinds.
Import Qal3 Qal4 QBy QSB Q0X QaLn QaLl QHs QCz Qad.
 
Definition Ymf {F}(s:state 64 F)(h hp out root sec:word 64)live kinds:=
Yo s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\
Ygs out<=w2n h/\(forall n,live n ->Ygs out<=w2n n) /\
(forall n,live n ->w2n n+Ydl(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
Yj6(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\
holds(YMZ h hp kinds live)(memory s) /\holds(Y8z h root sec)(memory s) /\YgC live root/\
Yvk s(w2n hp)live kinds/\Ywa s(Ygs out)live kinds.
Definition Ydk4 {F}(s:state 64 F)(h:word 64):=exists hp out root sec live kinds,Ymf s h hp out root sec live kinds.


 
End Qal5.

Module Qal6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Definition Ydk5 {F}(s:state 64 F)live kinds:footprint:=fun a=>
exists n key len,live n/\Yug(kinds n) /\memory s(n+n2w 32)%w=panSem.Word key/\
memory s(n+n2w 40)%w=panSem.Word len/\YKO key(w2n len)a.

Theorem Ydk6 {F}(s t:state 64 F)h hp next out root sec live kinds p r writes:
Ymf s h hp out root sec live kinds ->Yo t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(r,t) ->YvJ writes(memory s)(memory t) ->
Yij(cells(YMZ h hp kinds live))writes ->
Yij(cells(Y8z h root sec))writes ->
Yij(Ydk5 s live kinds)writes ->
Ymf t h next out root sec live kinds.
Proof.
intros(Hp&Hash&Size&Low&Above&Apart&Blocks&Floor&Mem&Handle&Child&Paths&Keys)
Next Growth HashSlot Run Changed Nodes Header Slices.
assert(Field:forall n,live n ->Yug(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Changed;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[Ydl]in Fit|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Next|split;[now rewrite HashSlot|split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[destruct Blocks as(Fit&Distinct);split;[intros n In;specialize(Fit n In);lia|exact Distinct]|split;[exact Floor|]].
split;[apply(Ydk1 h hp next _ _ _ Growth);exact(Y2Y _ _ _ _ Changed Nodes Mem)|].
split;[exact(Y2Y _ _ _ _ Changed Header Handle)|split;[exact Child|]].
split.
- intros n In Kind;destruct(Paths n In Kind)as(key&len&P&L&Slice&Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Zero|Bytes];[now left|right].
assert(Protected:Yij(YKO key(w2n len))writes).
{ intros a A Hit;refine(Slices a _ Hit);exists n,key,len;auto. }
destruct(YcEz s t p r key len _ writes Run Bytes Changed Protected)as(Fit&Nibs);split;[lia|exact Nibs].
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;
rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End Qal6.

Module Qal7.
Import Base.
Import words.
Import panSem.
Import Qal6 Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.

Open Scope N_scope.

Definition YZT {F}(s:state 64 F)h hp root sec live kinds(writes:footprint):=
Yij(cells(YMZ h hp kinds live))writes/\
Yij(cells(Y8z h root sec))writes/\Yij(Ydk5 s live kinds)writes.

Lemma Ydk7 {F}(s:state 64 F)h hp out root sec live kinds writes:
Ymf s h hp out root sec live kinds ->
(forall a,writes a ->w2n hp<=w2n a) ->
YZT s h hp root sec live kinds writes.
Proof.
intros(_&_&Room&Low&Above&_&Blocks&_&_&_&_&Paths&_)Fresh.
destruct(Ydjz hp kinds live out Blocks Above)as(Nodes&_).
destruct(YcFR h root sec hp out Room Low)as(Handle&_).
split;[intros a Cell Write;specialize(Nodes a Cell);specialize(Fresh a Write);lia|split].
- intros a Cell Write;specialize(Handle a Cell);specialize(Fresh a Write);lia.
- intros a(n&k&l&In&Pb&K&L&Cell)Write.
destruct(Paths n In Pb)as(key&len&P&Size&Slice&_).
rewrite K in P;injection P as<-;rewrite L in Size;injection Size as<-.
destruct Slice as[->|(Fit&_)].
+destruct Cell as(i&Bound&_);change(i<0)in Bound;lia.
+pose proof(YcF0 k l(w2n hp)a Fit(w2n_lt hp)Cell);specialize(Fresh a Write);lia.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import Ast.
Import Qae QN QT Qaf QU.

Theorem Ydk8 {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=Yi ->w2n hp<=w2n Yz ->Ya s(strlit "n")bytes ->
Ymf s h hp out root sec live kinds ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
let next:=Yab hp bytes in
ret=ValWord hp/\w2n hp+w2n bytes<=w2n next/\
Ymf t h next out root sec live kinds/\
YZT t h next root sec live kinds(fun a=>w2n hp<=w2n a).
Proof.
intros C Lim Narg Graph Run next.
destruct(YdT s t bytes ret C Narg Run)as(base&P&Grow&Max&Return&Mem&G).
pose proof(proj1 Graph)as Hp;unfold Yo in Hp;rewrite Hp in P;injection P as<-.
specialize(Grow Lim);fold next in Grow,G.
split;[exact Return|split;[exact Grow|split]].
- refine(Ydk6 s t h hp next out root sec live kinds _ _(fun _=>False)
Graph _ ltac:(lia)_ Run _ _ _ _).
+unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+intros a _;now rewrite Mem.
+intros a _ Void;exact Void.
+intros a _ Void;exact Void.
+intros a _ Void;exact Void.
- destruct(Ydk7 s h hp out root sec live kinds _ Graph(fun a H=>H))as(Nodes&Handle&Slices).
split;[exact Nodes|split;[exact Handle|]].
unfold Ydk5 in*;now rewrite Mem.
Qed.
End Qal7.

Module Qal8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import words alignment.
Import QaLn Qal6 Qal7 Qae.
Lemma Ydk9 {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=Yi ->w2n hp<=w2n Yz ->aligned 3 hp ->Ya s(strlit "n")bytes ->
Ymf s h hp out root sec live kinds ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
YZT t h(Yab hp bytes)root sec live kinds(fun a=>w2n hp<w2n a+8).
Proof.
intros C Lim Al Narg Graph Run.
destruct(YdT s t bytes ret C Narg Run)as(base&P&Grow&Max&Return&Mem&G).
pose proof Graph as(_&_&Room&Low&Above&_&Blocks&_&_&_&_&Paths&_).
destruct(Ydjz hp kinds live out Blocks Above)as(Nodes&_).
destruct(YcFR h root sec hp out Room Low)as(Handle&_).
split;[intros a A Bad;specialize(Nodes a A);lia|split].
- intros a A Bad;specialize(Handle a A);lia.
- intros a(n&key&len&In&Kind&K&L&Cell)Bad;rewrite Mem in K,L.
destruct(Paths n In Kind)as(k&l&Pk&Pl&V&_).
rewrite K in Pk;injection Pk as<-;rewrite L in Pl;injection Pl as<-.
destruct V as[->|Slice].
+destruct Cell as(i&Bound&_);change(i<0)in Bound;lia.
+pose proof(YcJj key len hp a Al(proj1 Slice)Cell);lia.
Qed.
End Qal8.

Module Qxu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Definition g1W:=map strlit["divmnu";"memzero";"memcpy";"st_be64";"st_be32";"u256_to_be32";"buffer_read";"keccak256";"alloc";"heap_mark";"heap_release";"charge_gas"].
Definition isW1 f:=memb f g1W.
Definition cn(e:exp 64):option N:=option_map(fun w=>w2n w)(cval e).
Definition wreq1(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "memzero")then match args with[d;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "memcpy")then match args with[d;_;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "st_be64")then match args with[d;_]=>Some[(d,8)] |_=>None end
else if bool_decide(f=strlit "st_be32")then match args with[d;_]=>Some[(d,4)] |_=>None end
else if bool_decide(f=strlit "u256_to_be32")then match args with[_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "buffer_read")then match args with[_;_;_;n;d]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "keccak256")then match args with[_;_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "divmnu")then match args with[q;r;_;_;_;_]=>Some[(q,128);(r,64)] |_=>None end
else if memb f(map strlit["alloc";"heap_mark";"heap_release";"charge_gas"])then Some[]else None.






 






Definition YdkA:=Yh guestFn_pre_bls_g1_add.
Section G1.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached YdkA start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






 


 




 


End G1.
End Qxu.

Module Qm6.
Import Base Classical.
Import words.
Import finite_map alist.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxu QiA QJ QN QT QdZ QU QbD QbX QAO Qwz QqB.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ydh {F}(s:state 64 F)f args body ls rt
parameters expected expected_rt i key expr:
code s=Yi ->entry_call s f args body ls rt ->
FLOOKUP Yi f=Some(parameters,(expected,expected_rt)) ->
nth_error parameters i=Some(key,One) ->nth_error args i=Some expr ->
exists w,body=expected/\eval s expr=Some(ValWord w) /\
Ya(set_locals ls(dec_clock s))key w.
Proof.
intros Code(vs&Values&Lookup&_)Declaration Param Operand.
unfold lookup_code in Lookup;rewrite Code,Declaration in Lookup.
lazymatch type of Lookup with(if ?check then _ else _)=_=>
destruct check eqn:Shape in Lookup
end;[injection Lookup as<- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(Distinct&Types).
apply ALL_DISTINCT_NoDup_list in Distinct;apply bool_decide_spec in Types.
destruct(mmap_nth(eval s)args vs i expr Values Operand)as(value&At&Read).
pose proof(YdjL _ _ _ _ _ Types Param At)as Kind.
destruct(Ye9 value(eq_sym Kind))as(w& ->).
exists w;split;[reflexivity|split;[exact Read|]].
unfold Ya;cbn[set_locals locals].
assert(Width:length(List.map fst parameters)=length vs)by(rewrite length_map;exact(YOK _ _ Types)).
assert(Name:nth_error(List.map fst parameters)i=Some key)by(rewrite nth_error_map,Param;reflexivity).
rewrite(YdjJ _ _ _ _ _ Distinct Width Name);exact At.
Qed.

Local Lemma YdkB {F}(s:state 64 F)e k:
cn e=Some k ->eval s e=Some(ValWord(n2w k)).
Proof.
unfold cn;destruct(cval e)as[value|]eqn:Compute;cbn[option_map];[|discriminate].
intro Eq;injection Eq as<-.
rewrite n2w_w2n;exact(Ydiv s e value Compute).
Qed.

Local Definition YdkC:=[(strlit "dst",One);(strlit "n",One)].
Local Definition YdkD:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example checked_clear_decl:
FLOOKUP Yi(strlit "memzero")=Some(YdkC,(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example checked_copy_decl:
FLOOKUP Yi(strlit "memcpy")=Some(YdkD,(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YdkE {F}(s:state 64 F)args body ls rt H rs:
code s=Yi ->entry_call s(strlit "memzero")args body ls rt ->
wreq1(strlit "memzero")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->YeW body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|size[|unused more]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as<-|discriminate].
destruct(Ydh s(strlit "memzero")[dst;size]body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_clear_decl eq_refl eq_refl)
as(base& -> &Addr&Base).
destruct(Ydh s(strlit "memzero")[dst;size]_ ls rt _
_ _ 1%nat(strlit "n")size Code Enter checked_clear_decl eq_refl eq_refl)
as(count&_&Actual&Count).
pose proof(YdkB s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as<-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(YcNt _ base n a Base Count ltac:(lia)ltac:(lia)).
Qed.

Theorem YdkF {F}(s:state 64 F)args body ls rt H rs:
code s=Yi ->entry_call s(strlit "memcpy")args body ls rt ->
wreq1(strlit "memcpy")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->YeW body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|src[|size[|unused more]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as<-|discriminate].
destruct(Ydh s(strlit "memcpy")[dst;src;size]body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_copy_decl eq_refl eq_refl)
as(base& -> &Addr&Base).
destruct(Ydh s(strlit "memcpy")[dst;src;size]_ ls rt _
_ _ 2%nat(strlit "n")size Code Enter checked_copy_decl eq_refl eq_refl)
as(count&_&Actual&Count).
pose proof(YdkB s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as<-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(YbeK _ base n a Base Count ltac:(lia)ltac:(lia)).
Qed.

Local Definition YdkG:=
[(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)].

Local Example checked_buffer_read_decl:
FLOOKUP Yi(strlit "buffer_read")=
Some(YdkG,(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YdkH {F}(s t:state 64 F)args body ls rt ret H rs:
code s=Yi ->entry_call s(strlit "buffer_read")args body ls rt ->
wreq1(strlit "buffer_read")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros Code Enter Dst Fits Narrow Run.
destruct args as[|buf[|len[|start[|size[|dst[|extra more]]]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as<-|discriminate].
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;dst]body ls rt
_ _ _ 4%nat(strlit "out")dst Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(base& -> &Addr&Base).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(count&_&Actual&Count).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(length&_&_&Length).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(offset&_&_&Offset).
pose proof(YdkB s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as<-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
assert(Width:w2n(n2w n:word 64)=n).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|lia]. }
destruct(YbVG(set_locals ls(dec_clock s))t base(n2w n)length offset ret
Code Base Count Length Offset ltac:(rewrite Width;lia)ltac:(rewrite Width;lia)Run)
as(Globals&Outside).
split;[exact Globals|].
intros a Above;change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;rewrite Width;lia.
Qed.
End Qm6.

Module Qal9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import words.
Import Qal7 Qal6 Qal5 Qbc QPr Qul QjO Q0X.

Definition Y1Q base size:footprint:=
fun a=>base<w2n a+8/\w2n a<base+size.

Theorem YdkI {F}(s t:state 64 F)h hp out root sec live kinds base size dst len p r:
Ymf s h hp out root sec live kinds ->
YZT s h hp root sec live kinds(Y1Q base size) ->
base<=dst ->dst+len<=base+size ->globals t=globals s ->
YdH s t dst len ->evaluate(p,s)=(r,t) ->
Ymf t h hp out root sec live kinds/\
YZT t h hp root sec live kinds(Y1Q base size).
Proof.
intros Graph(Nodes&Handle&Slices)Lo Hi Gl Words Run.
assert(Write:YvJ(Y1Q base size)(memory s)(memory t)).
{ intros a Safe;unfold Y1Q in Safe;apply Words;lia. }
assert(Head:forall n,live n ->Yug(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In K off O;apply Write;intro W;refine(Nodes _ _ W);exists n;split;[exact In|].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;
cbn[Ydl]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Ydk6 s t h hp hp out root sec live kinds p r _ Graph _(N.le_refl _)_ Run Write Nodes Handle Slices).
+unfold Yo;rewrite Gl;exact(proj1 Graph).
+now rewrite Gl.
- split;[exact Nodes|split;[exact Handle|]].
intros a(n&key&l&In&K&P&L&A)W;refine(Slices a _ W).
rewrite(Head n In K 32(or_introl eq_refl))in P;rewrite(Head n In K 40(or_intror eq_refl))in L.
exists n,key,l;auto.
Qed.
End Qal9.

Module QalA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Import alignment.
Import SourceSemantics Parameters.
Import Qal4 Qal7 Qal8 Qal6 Qal9 QB7 Qan Qo0 Qae Qaf QN QT QU.
Import Ast.
Import QAH.

Lemma YdkJ {F}(s t:state 64 F)h hp out root sec live kinds bytes val len:
code s=Yi ->w2n hp<=w2n Yz ->aligned 3 hp ->Ya s(strlit "n")bytes ->
Ymf s h hp out root sec live kinds ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return val),t) ->
w2n len<=w2n bytes ->YzI(Yab hp bytes)h kinds live hp len.
Proof.
intros C Lim Al Narg Graph Run Size.
destruct(YdT s t bytes val C Narg Run)as(base&P&Grow&Max&R&Mem&G).
destruct Graph as(Hp&Hash&Room&Low&Above&_&Blocks&_).
unfold Yo in Hp;rewrite Hp in P;injection P as<-;specialize(Grow Lim).
pose proof(N.le_max_l(w2n YG)(w2n out+40))as Floor;fold(Ygs out)in Floor.
assert(Ba:byte_align hp=hp)by(change(align 3 hp=hp);exact(proj1(bool_decide_spec _)Al)).
split.
- split;[assert(w2n Yz<=heapEnd)by(vm_compute;discriminate);lia|].
intros Pos;pose proof(YdRF _ Pos)as Nonempty;rewrite Ba;split.
+apply Y7f;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Floor;lia|change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia|exact Al].
+split;[lia|split].
*apply YdRH;[lia|]. assert(A:aligned 3(Yab hp bytes))by(apply aligned_align);apply aligned_w2n in A;exact A.
*intros n In;right;exact(proj1 Blocks n In).
- intros Pos;right;rewrite Ba;lia.
Qed.
End QalA.

Module QalB.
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
Import QU Qhu Qt9 Qab QbL Qag QN.

Open Scope N_scope.
Local Opaque evaluate.

Definition YdkK:exp 64:=
Cmp Lower(Var Local(strlit "z"))(Const(n2w 32)).

Definition YdkL:prog 64:=
Seq(If(Cmp NotEqual
(LoadByte(Op Add[Var Global(strlit "mpt_hash_scratch");Var Local(strlit "z")]))
(Const(n2w 0)))panLang.Break Skip)
(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)])).

Definition YdkM:=While YdkK YdkL.

Local Lemma YdkN {F}(s t:state 64 F)r:
evaluate(YdkL,s)=(r,t) ->
(r=Some panSem.Break/\ t=s) \/
evaluate(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)]),s)=(r,t) \/
(r=Some Error/\ t=s).
Proof.
unfold YdkL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with|-context[eval s ?e]=>destruct(eval s e)as[[[w]| |]|]end;
try solve[intros[= <- <-];right;right;split;reflexivity].
destruct(negb _).
- rewrite(evaluate_eqn panLang.Break);cbn[evaluate_body];intros[= <- <-];left;split;reflexivity.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];intro Run;right;left;exact Run.
Qed.

Theorem YdkO {F}(s t:state 64 F)z:
z<=32 ->Ya s(strlit "z")(n2w z) ->
evaluate(YdkM,s)=(None,t) ->
exists last,last<=32/\Ya t(strlit "z")(n2w last) /\Yy t=Yy s.
Proof.
remember(clock s)as fuel;revert s Heqfuel z.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->z Limit Z Run.
unfold YdkM at 1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s YdkK)as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exists z;auto].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(lower_true s _ _ w Guard Nz)as(left&right&X&Y&Less).
change(eval s(Var Local(strlit "z"))=Some(ValWord(n2w z)))in Z.
rewrite Z in X;injection X as<-.
change(Some(ValWord(n2w 32))=Some(ValWord right))in Y;injection Y as<-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;lia).
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(YdkL,dec_clock s))as[r u]eqn:Step in Run.
destruct(YdkN _ _ _ Step)as[(-> & ->)|[Assign|(-> & ->)]].
- injection Run as<-;exists z;split;[exact Limit|exact(conj Z eq_refl)].
- destruct r as[res|];[destruct res;try discriminate Run|].
all:try solve[rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign;
destruct(eval _ _)in Assign;try discriminate Assign;destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign].
destruct(YcX _ _ _ _ Assign)as(value&Value& ->).
change(Ya(dec_clock s)(strlit "z")(n2w z))in Z.
cbn[eval OPT_MMAP]in Value;rewrite Z in Value.
change(Some(ValWord((n2w z+(n2w 1+n2w 0))%w))=Some value)in Value.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Value;injection Value as<-.
lazymatch type of Run with evaluate(_,?next)=_=>set(u:=next)in*end.
assert(Hnext:Ya u(strlit "z")(n2w(z+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Time:clock u<clock s)by(unfold u;cbn[set_var set_locals dec_clock set_clock clock];lia).
exact(IH(clock u)Time u eq_refl(z+1)ltac:(lia)Hnext Run).
- discriminate Run.
Qed.

Lemma YdkP {F}(s t:state 64 F)ret:
evaluate(YdkM,s)<>(Some(panSem.Return ret),t).
Proof.
unfold YdkM.
refine((@YaMj F(fun _=>False)YdkK YdkL _)s t ret).
intros src dst value Run.
destruct(YdkN _ _ _ Run)as[(Impossible&_)|[Assign|(Impossible&_)]];try discriminate Impossible.
rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign.
destruct(eval _ _)in Assign;try discriminate Assign.
destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign.
Qed.
End QalB.

Module QalC.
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
Import QhP QaB Qm6 QT QU QaP Qbc QaD QbL QJ Qfo QN QPr.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition loc x:=Var Local(strlit x):exp 64.

Definition YdkQ:=Op Add[loc "out";loc "off"].

Definition YdkR key:=Assign Local(strlit "off")(Op Add[loc "off";Var Local key]).

Lemma YdkS {F}(s:state 64 F)x y(a b:word 64):
Ya s x a ->Ya s y b ->
eval s(Op Add[Var Local x;Var Local y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn[eval OPT_MMAP];rewrite X,Y.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Lemma YdkT {F} key f args tail(s t:state 64 F)ret:
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists body ls rt value mid last,entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
evaluate(tail,set_var key value(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\
t=YcQ s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
exists b,ls,rt,v,z,last;split;[exists vs;auto|auto].
Qed.

Local Definition YdkU:=[(strlit "dst",One);(strlit "w",One)].
Local Definition YdkV:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example account_field_code:
FLOOKUP Yi(strlit "rlp_encode_word")=Some(YdkU,(Yh guestFn_rlp_encode_word,One)) /\
FLOOKUP Yi(strlit "rlp_encode_bytes")=Some(YdkV,(Yh guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;split;reflexivity. Qed.

Definition YdkW {F}(s:state 64 F)f args(dst:word 64) (width:N):Prop:=
forall body ls rt ret t,entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists n,1<=n<=width/\ret=ValWord(n2w n) /\YN0 s t(w2n dst)n.

Lemma YdkX {F}(s:state 64 F)dst src:
code s=Yi ->eval s YdkQ=Some(ValWord dst) ->
w2n dst+9<=dimword 64 ->
YdkW s(strlit "rlp_encode_word")[YdkQ;src]dst 9.
Proof.
intros Code Destination Fit body ls rt ret t Enter Run.
destruct(Ydh s(strlit "rlp_encode_word")[YdkQ;src]
body ls rt _ _ _ 0%nat(strlit "dst")YdkQ Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(out& -> &Eval&Out).
rewrite Destination in Eval;injection Eval as<-.
destruct(Ydh s(strlit "rlp_encode_word")[YdkQ;src]
_ ls rt _ _ _ 1%nat(strlit "w")src Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(nonce&_&_&Nonce).
exact(YbDm(set_locals ls(dec_clock s))t dst nonce ret Code Out Nonce Fit Run).
Qed.

Lemma YdkY {F}(s:state 64 F)dst src len maxlen:
code s=Yi ->eval s YdkQ=Some(ValWord dst) ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=maxlen) ->
maxlen<=55 ->w2n dst+56<=dimword 64 ->
YdkW s(strlit "rlp_encode_bytes")[YdkQ;src;len]dst(1+maxlen).
Proof.
intros Code Destination Length Max Fit body ls rt ret t Enter Run.
destruct(Ydh s(strlit "rlp_encode_bytes")[YdkQ;src;len]
body ls rt _ _ _ 0%nat(strlit "dst")YdkQ Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(out& -> &Eval&Out).
rewrite Destination in Eval;injection Eval as<-.
destruct(Ydh s(strlit "rlp_encode_bytes")[YdkQ;src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(count&_&Count&Size).
pose proof(Length count Count)as Small.
destruct(YbEI(set_locals ls(dec_clock s))t dst count ret Code Out Size ltac:(lia)Fit Run)
as(n&Width&Value&Globals&Writes).
exists n;split;[lia|exact(conj Value(conj Globals Writes))].
Qed.

Lemma YdkZ {F}(s t:state 64 F)f args dst out off width key tail ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->
key<>strlit "out" ->key<>strlit "off" ->
w2n dst=w2n out+off ->YdkW s f args dst width ->
evaluate(DecCall key One f args(Seq(YdkR key)tail),s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=width/\code u=Yi/\
Ya u(strlit "out")out/\Ya u(strlit "off")(n2w(off+n)) /\
(forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) /\
YN0 s u(w2n out) (off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last/\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Destination Effect Run.
destruct(YdkT _ _ _ _ _ _ _ Run)as(body&ls&rt&value&mid&last&Enter&Body&Rest& ->).
destruct(Effect body ls rt value mid Enter Body)as(n&Size& -> &Globals&Writes).
lazymatch type of Rest with evaluate(_,?ready)=_=>set(z:=ready)in*end.
destruct(YaD(YdkR key)tail z last ret eq_refl Rest)as(u&Advance&Tail).
destruct(YcX _ _ _ _ Advance)as(new&Value& ->).
assert(Old:Ya z(strlit "off")(n2w off)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Width:Ya z key(n2w n)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
change(eval z(Op Add[Var Local(strlit "off");Var Local key])=Some new)in Value.
rewrite(YdkS z _ _ _ _ Old Width),word_add_n2w in Value;injection Value as<-.
set(u:=set_var(strlit "off")(ValWord(n2w(off+n)))z)in*.
assert(Keep:forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x).
{ intros x A B;unfold u,z;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);congruence. }
exists u,last,n;split;[exact Size|].
split;[unfold u,z;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact Code|].
split;[unfold Ya;rewrite Keep;[exact Out|discriminate|congruence]|].
split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Keep|split;[|exact(conj Tail(conj eq_refl eq_refl))]].
split;[exact Globals|].
intros a Around;change(memory mid a=memory s a);apply Writes;rewrite Destination;lia.
Qed.
End QalC.

Module QalD.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QalC QhP QU QZ Qbc QN.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.

Definition Ydka:prog 64:=
Seq(StoreByte(loc "out")(Const(n2w 248)))
(Seq(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))
(panLang.Return(loc "off"))).

Definition Ydkb key src len tail:prog 64:=
DecCall(strlit key)One(strlit "rlp_encode_bytes")[YdkQ;src;len]
(Seq(YdkR(strlit key))tail).

Definition Ydkc:=Ydkb "wc" (loc "code_hash")(Const(n2w 32))Ydka.
Definition Ydkd:=Ydkb "wsl" (loc "storage_root")(Const(n2w 32))Ydkc.
Definition Ydke:=Op Sub[Const(n2w 32);loc "z"].
Definition Ydkf:=Ydkb "wb"
(Op Add[Var Global(strlit "mpt_hash_scratch");loc "z"])Ydke Ydkd.

Local Lemma Ydkg {F}(s t:state 64 F)out n m:
n<=m ->YN0 s t out n ->YN0 s t out m.
Proof. intros Fits(G&W);split;[exact G|intros a Around;apply W;lia]. Qed.

Local Lemma Ydkh {F}(s u last t:state 64 F)out used:
used<=110 ->YN0 s u out used ->YN0 u last out 110 ->
globals t=globals last ->memory t=memory last ->YN0 s t out 110.
Proof.
intros Fits W Tail Globals Memory.
destruct(YaeW _ _ _ _ _(Ydkg s u _ _ _ Fits W)Tail)as(G&M).
split;[congruence|intros a Around;rewrite Memory;exact(M a Around)].
Qed.

Local Lemma Ydki {F}(s t:state 64 F)out ret:
Ya s(strlit "out")out ->w2n out+110<=dimword 64 ->
evaluate(Ydka,s)=(Some(panSem.Return ret),t) ->
YN0 s t(w2n out)110.
Proof.
unfold Ydka;intros Out Fit Run.
refine(YaeR s t(strlit "out")0 out _ _ _ ret(w2n out)110 eq_refl Out
ltac:(lia)ltac:(lia)_ Run).
intros u U Tail.
refine(YaeR u t(strlit "out")1 out _ _ _ ret(w2n out)110 eq_refl U
ltac:(lia)ltac:(lia)_ Tail).
intros z _ End;exact(YaeS z t _ ret _ _ End).
Qed.

Local Lemma Ydkj {F}(s t:state 64 F)out off key src len tail ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->
strlit key<>strlit "out" ->strlit key<>strlit "off" ->
w2n out+off+56<=dimword 64 ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=32) ->
evaluate(Ydkb key src len tail,s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=33/\code u=Yi/\
Ya u(strlit "out")out/\Ya u(strlit "off")(n2w(off+n)) /\
YN0 s u(w2n out)(off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last/\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Room Length Run.
set(dst:=(out+n2w off)%w).
assert(Place:w2n dst=w2n out+off)by(unfold dst;apply Yq;lia).
pose proof(YdkS s _ _ _ _ Out Off)as Dst.
change(eval s YdkQ=Some(ValWord dst))in Dst.
pose proof(YdkY s dst src len 32 Code Dst Length ltac:(lia)ltac:(lia))as Effect.
destruct(YdkZ s t _ _ dst out off 33 _ tail ret Code Out Off KeyOut KeyOff Place Effect Run)
as(u&last&n&Bound&Cu&Ou&Fu&_&Writes&Tail&G&M).
exists u,last,n;auto 10.
Qed.

Local Lemma Ydkk {F}(s:state 64 F)n:
eval s(Const(n2w 32))=Some(ValWord n) ->w2n n<=32.
Proof. intros[= <-];change(32<=32);lia. Qed.

Local Lemma Ydkl {F}(s:state 64 F)z n:
z<=32 ->Ya s(strlit "z")(n2w z) ->
eval s Ydke=Some(ValWord n) ->w2n n<=32.
Proof.
intros Small Z Run;cbn[Ydke loc eval OPT_MMAP]in Run;rewrite Z in Run.
change(Some(ValWord((n2w 32-n2w z)%w))=Some(ValWord n))in Run.
pose proof(f_equal(fun v=>match v with Some(Val(Word p))=>p|_=>n2w 0 end)Run)as Equal.
change((n2w 32-n2w z)%w=n)in Equal.
rewrite<-(@n2w_sub 64 32 z Small)in Equal.
rewrite<-Equal.
assert(Fit:32-z<dimword 64)by(change(32-z<18446744073709551616);lia).
assert(Value:w2n(n2w(32-z):word 64)=32-z)by(rewrite w2n_n2w;apply N.mod_small;exact Fit).
rewrite Value;lia.
Qed.

Import Qay QzH QcH Qfo.
Local Lemma Ydkm {F}(s t:state 64 F)off ret:
Ya s(strlit "off")(n2w off) ->evaluate(Ydka,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w off).
Proof.
intros Off Run.
destruct(Ydq(StoreByte(loc "out")(Const(n2w 248)))_ s t ret(fun a b v R=>Y0D(StoreByte(loc "out")(Const(n2w 248)))eq_refl a b _ R)Run)as(u&First&Rest).
destruct(Ydq(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))_ u t ret(fun a b v R=>Y0D(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))eq_refl a b _ R)Rest)as(v&Second&End).
assert(V:eval v(loc "off")=Some(ValWord(n2w off))).
2:{ exact(proj1(YlZ v t _(n2w off)ret V End)). }
change(Ya v(strlit "off")(n2w off));unfold Ya.
pose proof(YeG(strlit "off")((StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])),u)eq_refl None v Second(or_introl eq_refl))as K2.
pose proof(YeG(strlit "off")((StoreByte(loc "out")(Const(n2w 248))),s)eq_refl None u First(or_introl eq_refl))as K1;exact(eq_trans K2(eq_trans K1 Off)).
Qed.

Theorem Ydkn {F}(s t:state 64 F)out off z ret:
code s=Yi ->w2n out+134<=dimword 64 ->
off<=11 ->z<=32 ->Ya s(strlit "z")(n2w z) ->
Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->
evaluate(Ydkf,s)=(Some(panSem.Return ret),t) ->
YN0 s t(w2n out)110/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros Code Room Off Z Balance Out Cursor Run.
destruct(Ydkj s t out off "wb" _ _ Ydkd ret
Code Out Cursor ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun n=>Ydkl s z n Z Balance)Run)
as(b&tb&nb&NB&Cb&Ob&Fb&Wb&Rb&Gb&Mb).
destruct(Ydkj b tb out(off+nb) "wsl" _ _ Ydkc ret
Cb Ob Fb ltac:(discriminate)ltac:(discriminate)ltac:(lia)(Ydkk b)Rb)
as(r&tr&nr&NR&Cr&Or&Fr&Wr&Rr&Gr&Mr).
destruct(Ydkj r tr out(off+nb+nr) "wc" _ _ Ydka ret
Cr Or Fr ltac:(discriminate)ltac:(discriminate)ltac:(lia)(Ydkk r)Rr)
as(c&tc&nc&NC&Cc&Oc&Fc&Wc&Rc&Gc&Mc).
split.
2:{ exists(off+nb+nr+nc);split;[lia|exact(Ydkm c tc _ ret Fc Rc)]. }
refine(Ydkh s b tb t(w2n out)(off+nb)ltac:(lia)Wb _ Gb Mb).
refine(Ydkh b r tr tb(w2n out)(off+nb+nr)ltac:(lia)Wr _ Gr Mr).
refine(Ydkh r c tc tr(w2n out)(off+nb+nr+nc)ltac:(lia)Wc _ Gc Mc).
exact(Ydki c tc out ret Oc ltac:(lia)Rc).
Qed.
End QalD.

Module QalE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalB QalC QalD QhP QaB Qm6 QT QU Qhw QZ Qak QcH Qbc QJ QN QaZ Qay.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition Ydko:=strlit "mpt_hash_scratch".

Local Definition Ydkp off:exp 64:=
if off=?0 then Var Global Ydko else Yfn Ydko off.
Local Definition Ydkq lane off:prog 64:=
Call(Some(None,None))(strlit "st_be64")[Ydkp off;RField lane(loc "balance")].
Local Definition Ydkr:=[(3,0);(2,8);(1,16);(0,24)].
Local Definition Ydks fields tail:prog 64:=
List.fold_right(fun '(lane,off)rest=>Seq(Ydkq lane off)rest)tail fields.

Local Definition Ydkt:prog 64:=
Dec(strlit "z")One(Const(n2w 0))(Seq YdkM Ydkf).

Local Definition Ydku:prog 64:=
Dec(strlit "off")One(Const(n2w 2))
(DecCall(strlit "w")One(strlit "rlp_encode_word")[YdkQ;loc "nonce"]
(Seq(YdkR(strlit "w"))(Ydks Ydkr Ydkt))).

Local Example account_encoder_checked:
Yh guestFn_encode_account=Ydku.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Ydkv {F}(s:state 64 F)hash off:
FLOOKUP(globals s)Ydko=Some(ValWord hash) ->
eval s(Ydkp off)=Some(ValWord(hash+n2w off)%w).
Proof.
intro Hash;unfold Ydkp;destruct(N.eqb_spec off 0)as[->|Nonzero].
- rewrite(proj1 WORD_ADD_0);exact Hash.
- exact(Ydx s Ydko hash off Hash).
Qed.

Local Example balance_st_be64_decl:
FLOOKUP Yi(strlit "st_be64")=
Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma Ydkw {F}(s t:state 64 F)fields tail hash ret:
Forall(fun field=>snd field+8<=32)fields ->
code s=Yi ->FLOOKUP(globals s)Ydko=Some(ValWord hash) ->
w2n hash+32<=dimword 64 ->
evaluate(Ydks fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,code u=Yi/\locals u=locals s/\YN0 s u(w2n hash)32/\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Layout;revert s;induction Layout as[|[lane off]fields Off Layout IH].
- intros s Code Hash Fit Run;exists s;repeat split;try assumption;intros;reflexivity.
- intros s Code Hash Fit Run;cbn[Ydks List.fold_right Ydkq]in Run;cbn[snd]in Off.
assert(Address:w2n(hash+n2w off)%w=w2n hash+off)by(apply Yq;lia).
destruct(YaeV _ _ s t _ _ _ ret(hash+n2w off)%w(w2n hash)32 balance_st_be64_decl Code
(Ydkv s hash off Hash)
(fun a b value C H R=>st_be64_writes a b(hash+n2w off)%w value(w2n hash)32 C H
ltac:(lia)ltac:(lia)ltac:(lia)R)Run)as(u&Local&CodeU&Prefix&Rest).
assert(HashU:FLOOKUP(globals u)Ydko=Some(ValWord hash))by(rewrite(proj1 Prefix);exact Hash).
destruct(IH u CodeU HashU Fit Rest)as(next&CodeN&LocalN&Suffix&End).
exists next;split;[exact CodeN|split;[congruence|split;[|exact End]]].
exact(YaeW _ _ _ _ _ Prefix Suffix).
Qed.

Local Lemma Ydkx {F}(s t:state 64 F)out off ret:
code s=Yi ->w2n out+134<=dimword 64 ->
off<=11 ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->
evaluate(Ydkt,s)=(Some(panSem.Return ret),t) ->YN0 s t(w2n out)110/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros Code Room Off Out Cursor Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value&last& [= <-] &Body& ->).
set(z:=set_var(strlit "z")(ValWord(n2w 0))s)in*.
destruct(Ydq YdkM Ydkf z last ret
YdkP Body)as(u&Scan&Tail).
assert(Zero:Ya z(strlit "z")(n2w 0)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YdkO z u 0 ltac:(lia)Zero Scan)as(n&Small&Count&Data).
assert(OutU:Ya u(strlit "out")out).
{ unfold Ya;rewrite(YeG(strlit "out")(YdkM,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Out. }
assert(OffU:Ya u(strlit "off")(n2w off)).
{ unfold Ya;rewrite(YeG(strlit "off")(YdkM,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Cursor. }
assert(CodeU:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Scan);exact Code).
destruct(Ydkn u last out off n ret CodeU Room Off Small Count OutU OffU Tail)as((G&W) &Width).
assert(Gu:globals u=globals s)by exact(f_equal snd Data).
split;[|exact Width].
split;[change(globals last=globals s);rewrite G,Gu;reflexivity|].
intros a Around;change(memory last a=memory s a);rewrite W by exact Around.
exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.

Definition Ydky {F}(s t:state 64 F)(out scratch:word 64):=
globals t=globals s/\
forall a,
(w2n a+8<=w2n out \/w2n out+110<=w2n a) ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
memory t a=memory s a.

Theorem Ydkz {F}(s t:state 64 F)out ret:
code s=Yi ->Ya s(strlit "out")out ->w2n out+134<=dimword 64 ->
(forall scratch,FLOOKUP(globals s)Ydko=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->
evaluate(Yh guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
exists scratch,FLOOKUP(globals s)Ydko=Some(ValWord scratch) /\Ydky s t out scratch/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros Code Out Room ScratchFits Run;rewrite account_encoder_checked in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value&last& [= <-] &Body& ->).
set(z:=set_var(strlit "off")(ValWord(n2w 2))s)in*.
assert(Off:Ya z(strlit "off")(n2w 2)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(OutZ:Ya z(strlit "out")out).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
set(dst:=(out+n2w 2)%w).
assert(Destination:w2n dst=w2n out+2)by(unfold dst;apply Yq;lia).
pose proof(YdkS z _ _ _ _ OutZ Off)as Address.
change(eval z YdkQ=Some(ValWord dst))in Address.
pose proof(YdkX z dst(loc "nonce")Code Address ltac:(lia))as Nonce.
destruct(YdkZ z last _ _ dst out 2 9(strlit "w")_ ret
Code OutZ Off ltac:(discriminate)ltac:(discriminate)Destination Nonce Body)
as(a&fin&n&N&Ca&Oa&Fa&_& (Ga&Wa) &Words&Gl&Ml).
assert(First:evaluate(Seq(Ydkq 3 0)(Ydks(List.tl Ydkr)Ydkt),a)=
(Some(panSem.Return ret),fin))by exact Words.
destruct(YaD(Ydkq 3 0)_ a fin ret eq_refl First)as(after&Call&_).
destruct(call_none _ _ _ _ Call)as(body&ls&rt&value&last_call&Enter&_&_).
destruct(Ydh a(strlit "st_be64")_ body ls rt _ _ _
0%nat(strlit "p")(Var Global Ydko)Ca Enter balance_st_be64_decl eq_refl eq_refl)
as(scratch&_&Ha&_).
change(FLOOKUP(globals a)Ydko=Some(ValWord scratch))in Ha.
assert(Hash:FLOOKUP(globals s)Ydko=Some(ValWord scratch))by(rewrite Ga in Ha;exact Ha).
pose proof(ScratchFits scratch Hash)as Fit.
destruct(Ydkw a fin Ydkr Ydkt scratch ret
ltac:(repeat constructor;cbn;lia)Ca Ha Fit Words)
as(b&Cb&Lb& (Gb&Wb) &Scan).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite Lb;exact Oa).
assert(Fb:Ya b(strlit "off")(n2w(2+n)))by(unfold Ya;rewrite Lb;exact Fa).
destruct(Ydkx b fin out(2+n)ret Cb Room ltac:(lia)Ob Fb Scan)as((Gf&Wf) &Width).
exists scratch;split;[exact Hash|split;[|exact Width]].
split;[change(globals last=globals s);rewrite Gl,Gf,Gb,Ga;reflexivity|].
intros cell Output Scratch;change(memory last cell=memory s cell).
rewrite Ml,Wf by exact Output;rewrite Wb by exact Scratch;apply Wa;lia.
Qed.

Theorem Ydl0 {F}(s t:state 64 F)out ret:
code s=Yi ->Ya s(strlit "out")out ->w2n out+134<=dimword 64 ->
(forall scratch,FLOOKUP(globals s)Ydko=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->
evaluate(Yh guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
exists scratch,FLOOKUP(globals s)Ydko=Some(ValWord scratch) /\Ydky s t out scratch.
Proof.
intros Code Out Room ScratchFits Run.
destruct(Ydkz s t out ret Code Out Room ScratchFits Run)as(scratch&H&Frame&_).
exists scratch;auto.
Qed.
End QalE.

Module QalF.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaWi Q4Z QaWf Qa0w QaWa QaWM QZ QT Qa1E QU Qa0 QfR Qav Qae QQ Qwl QyM Qo4 QaVI QaO.

Open Scope N_scope.
Local Opaque evaluate.

Import QfR QaWM QZ Qak QbL QyM Qo4 QaVI QaO QU Qa0 QaWa Qa0v Qa0G QaWf Qa0w QaWj.
Theorem Ydl1 {F}(s t:state 64 F)key(node top:word 64):
Ya s key node ->Ya s YbJ top ->(top+n2w 56)%w<>(node+n2w 8)%w ->
evaluate(YaFJ key,s)=(None,t) ->
memory t(node+n2w 16)%w=memory s(top+n2w 56)%w.
Proof.
intros Node Top Apart Run.
unfold YaFJ in Run.
destruct(Ya4 _ _ _ _ Run)as(u&PutPtr&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&PutLen&Tail).
destruct(YaFK key 8 48 s u node top Node Top PutPtr)
as(Lu&Gu&_&KeepU).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Tu:Ya u YbJ top)by(unfold Ya;rewrite Lu;exact Top).
destruct(YaFK key 16 56 u v node top Nu Tu PutLen)
as(_&Gv&Len&KeepV).
unfold YaFG,Ya74 in Tail.
destruct(Ya4 _ _ _ _ Tail)as(last&SetTop&SetResult).
destruct(YcX _ _ _ _ SetTop)as(next&_& ->).
destruct(YcX _ _ _ _ SetResult)as(result&_& ->).
change(memory v(node+n2w 16)%w=memory s(top+n2w 56)%w);rewrite Len,KeepU;[reflexivity|exact Apart].
Qed.
Local Lemma branch_fields_suffix:
exists guard,YcpC=
Seq(If guard(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 9)])Skip)
(YaFJ YxB).
Proof. eexists;reflexivity. Qed.

Theorem Ydl2 {F}(s t:state 64 F)hp fp sp arr branch top lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr2")arr ->YuF s arr 17 lo hi ->hi<dimword 64 ->
Ya s YxB branch ->Ya s YbJ top ->
live branch ->kinds branch=branch_block ->
YnY s hp lo hi kinds live ->
evaluate(YcpB,s)=(None,t) ->
YnY t hp lo hi kinds live/\
(forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->Ya t YbJ prev) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->
a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a) /\
(w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind(Layout&Graph&Values)Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_&Low&High&_);change(w2n Yz)with scratchStart in Low;lia. }
assert(Span:YckX lo hi 160
(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(YcpD s t hp fp sp arr branch lo hi M Arena Order
Arr Rows Hi Br ltac:(lia)Span Run)
as(written&last&Value&Node&Code&Finish&Mem&Leave&Locals&Keep).
assert(New:YnY written hp lo hi kinds live).
{ split;[exact Layout|].
refine(Ycoo(memory s)(memory written)(w2n hp)kinds live
branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard&Suffix);rewrite Suffix in Finish.
destruct(Ya4 _ _ _ _ Finish)as(u&Valid&End).
pose proof(YMt _ _ written u Code Valid)as ->.
assert(T:Ya written YbJ top)by exact(Locals YbJ top ltac:(discriminate)ltac:(discriminate)Top).
destruct(Ycp4 written last YxB hp branch top lo hi
kinds live Node T Live New End)as(Forest&_&Fields).
split;[unfold YnY;rewrite Mem;exact Forest|].
split;[|split].
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_&Heap&Fp&Sp&_);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(YaHi YxB written last top branch prev(w2n sp)
Node T LinkW ltac:(lia)Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
- intros Low High.
assert(Space:w2n branch+176<=w2n sp)by(destruct Order as(_&Heap&Fp&Sp&_);lia).
assert(A56:w2n(top+n2w 56)%w=w2n top+56)by(apply Yq;lia).
rewrite Mem,(Ydl1 written last YxB branch top Node T).
+rewrite Keep;[reflexivity|right;lia| |];intro E;apply(f_equal w2n)in E;rewrite A56,Yq in E by(pose proof(w2n_lt sp);lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite A56,Yq in E by(pose proof(w2n_lt sp);lia);lia.
+exact End.
Qed.
End QalF.

Module QalG.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QpJ QcX QaT QaVH QaSj QaDb QaKx QaSx QaSo Qaet Qaeu QaKF QaCu QaSf QaSg QaSh Qa8G QB7 QaWC QrC Qo9 QaWD QDP Q0r QaWH Qa78 Qa17 Qhq Qa14 Qa1D Qa6z Qa1C Qa6 Qa1B Qa1A Qa79 Qa19 Qa16 Qak Qwl QaWI QaG QaK QaWW QaWY QaWU QaWJ QaVc QaVK QN Qc5 Qac QU5 Qay QaWe QaWh QaWm Qa10 Qaw QaWc Qa0Z Qa0n QaP Qbf Qa75 QbL Qa0Y QcK Qa1J Qa0X QfR QaWd QaWK Qeg Qa0 QaD Qiw Qa18 QaZ Qa7A QaWA Qa11 QaO QaL1 QaVI QaWB QfD QaWP Qm1 QaWs QaWO QaNI QaNL QaNM QaVb Qav Qae QT QU QQ QyM Qah QaWw.

Import QaWu QaWN Qo4 QaWL QaS Qad QZ QaWE QaWS QaWT QaWZ QaWn QaWo QaWp QaWM QaWx QaWt QaWv QBy Qal2 Q8i QaWl Qws Qoc.
Open Scope N_scope.
Local Opaque evaluate.
 
Fixpoint record_extras(m:Yyy)(top:word64)(frames:list witness_frame)(hi:N):Prop:=
match frames with[]=>True|_::rest=>(exists w,m(top+n2w 56)%w=panSem.Word w/\w2n w<=hi) /\
record_extras m(theWord(m top))rest hi end.
Fixpoint record_brs(m:Yyy)(top:word64)(frames:list witness_frame):list word64:=
match frames with[]=>[] |f::rest=>match f with ExtensionFrame=>[] |BranchFrame _=>[theWord(m(top+n2w 16)%w)]end++
record_brs m(theWord(m top))rest end.
Fixpoint chain_cells_keep(m m':Yyy)(top:word64)(frames:list witness_frame):Prop:=
match frames with[]=>True|_::rest=>m' top=m top/\m'(top+n2w 16)%w=m(top+n2w 16)%w/\m'(top+n2w 56)%w=m(top+n2w 56)%w/\
chain_cells_keep m m'(theWord(m top))rest end.
Lemma Ydl3 m m' top frames hi:chain_cells_keep m m' top frames ->
record_extras m top frames hi ->record_extras m' top frames hi/\record_brs m' top frames=record_brs m top frames.
Proof.
revert top;induction frames as[|f rest IH];intros top K R;[split;[exact Logic.I|reflexivity]|].
destruct K as(K0&K16&K56&Kr);destruct R as(W&Rr).
destruct(IH _ Kr Rr)as(Rr' &Br).
split;[split;[rewrite K56;exact W|rewrite K0;exact Rr']|].
cbn[record_brs];rewrite K0,Br;destruct f;[reflexivity|rewrite K16;reflexivity].
Qed.
 
Lemma Ydl4 m m' lo top frames:witness_chain m lo scratchEnd top frames ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->m' a=m a) ->
chain_cells_keep m m' top frames.
Proof.
destruct frames as[|f rest];intros Ch Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P D E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Ne0:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
split;[apply Keep;[lia|apply Ne0;lia|apply Ne0;lia|apply Ne0;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
assert(Deep:forall a,w2n top+88<=w2n a ->m' a=m a).
{ intros a A;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia. }
rewrite Link;cbn[theWord].
clear Keep Link;revert prev Tail Deep;generalize(w2n top+88)as low;intros low prev Tail Deep;revert prev low Tail Deep;induction rest as[|g more IH];intros prev low Tail Deep;[exact Logic.I|].
destruct Tail as(_&Lo' &Hi' &_&prev' &Link' &Tail').
assert(Off':forall o,o<88 ->w2n(prev+n2w o)%w=w2n prev+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi';change(dimword 64)with 18446744073709551616;lia).
split;[apply Deep;lia|split;[apply Deep;rewrite Off';lia|split;[apply Deep;rewrite Off';lia|]]].
rewrite Link';cbn[theWord];apply(IH prev' (w2n prev+88)Tail');intros a A;apply Deep;lia.
Qed.
Definition Ydl5 {F}(s:state 64 F)top frames mode live kinds hi:=
YSQ s live kinds/\record_extras(memory s)top frames hi/\NoDup(record_brs(memory s)top frames) /\
(mode=0 ->forall r,Ya s(strlit "result")r ->r=n2w 0 \/~List.In r(record_brs(memory s)top frames)).
 
Lemma Ydl6(hp n b:word 64)live kinds o p:Yj6(w2n hp)live kinds ->live n ->live b ->n<>b ->
o+8<=Ydl(kinds n) ->p+8<=Ydl(kinds b) ->(n+n2w o)%w<>(b+n2w p)%w.
Proof.
intros(Fit&Apart)In Ib Ne O P E;pose proof(Fit n In);pose proof(Fit b Ib);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !Yq in E by lia.
destruct(Apart n b In Ib Ne);lia.
Qed.
 
Theorem Ydl7 {F}(s t:state 64 F)(hp sp top branch child saved:word 64)slot rest live kinds hi:
Yj6(w2n hp)live kinds ->(forall n,live n ->n<>n2w 0) ->live branch ->kinds branch=branch_block ->
w2n hp<=w2n sp ->hi<=heapEnd ->slot<16 ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
memory s(top+n2w 16)%w=panSem.Word branch ->memory s top=panSem.Word saved ->
Ydl5 s top(BranchFrame slot::rest)0 live kinds hi ->Ya s(strlit "result")child ->
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,YcpJ off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->memory t a=memory s a) ->
memory t(slot_address branch slot)=panSem.Word child ->
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) ->
(slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w) ->
YSQ t live kinds/\chain_cells_keep(memory s)(memory t)top(BranchFrame slot::rest) /\
theWord(memory t(top+n2w 16)%w)=branch/\memory t top=panSem.Word saved.
Proof.
intros Blocks NZ Live Kind HS HiE Index Chain Br Link((Cache&Edges) &Rec&Dup&Res)Child Keep SlotW L15 L14.
pose proof Chain as(_&Low&High&_).
pose proof(proj1 Blocks branch Live)as BFit;rewrite Kind in BFit;cbn[Ydl]in BFit.
pose proof(w2n_lt hp)as HpL.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply Yq;lia).
assert(Sl:forall j,j<16 ->w2n(slot_address branch j)=w2n branch+32+j*8)
by(intros j J;unfold slot_address;rewrite Bo by lia;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)
by(intros o O;apply Yq;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:forall a,w2n a<w2n hp ->a<>(top+n2w 32)%w/\a<>(top+n2w 40)%w)
by(intros a A;split;intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia).
assert(Other:forall n o,live n ->n<>branch ->o+8<=Ydl(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1 Blocks n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
destruct(Heap(n+n2w o)%w ltac:(lia))as(H32&H40).
apply Keep;[left;lia| |exact(Ydl6 hp n branch live kinds o(32+slot*8)Blocks In Live Ne Fit ltac:(rewrite Kind;cbn[Ydl];lia))|exact H32|exact H40].
intros off Off;apply(Ydl6 hp n branch live kinds o off Blocks In Live Ne Fit).
rewrite Kind;cbn[Ydl];destruct Off as[->|[->|[->| ->]]];lia. }
assert(SlotKeep:forall j,j<16 ->j<>slot ->memory t(slot_address branch j)=memory s(slot_address branch j)).
{ intros j J D;destruct(Heap(slot_address branch j)ltac:(rewrite Sl by lia;lia))as(H32&H40).
apply Keep;[left;rewrite Sl by lia;lia| |intro E;apply(f_equal w2n)in E;rewrite !Sl in E by lia;lia|exact H32|exact H40].
intros off Off E;apply(f_equal w2n)in E;unfold slot_address in E;rewrite !Bo in E by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia. }
assert(Scr:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intro E;subst a;rewrite Sl in A by lia;lia|exact N32|exact N40].
intros off Off E;subst a;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
pose proof(Ydl4(memory s)(memory t)(w2n sp)top(BranchFrame slot::rest)Chain Scr)as Cells.
split;[|split;[exact Cells|split;[destruct Cells as(_&K16&_);rewrite K16,Br;reflexivity|destruct Cells as(K0&_);rewrite K0;exact Link]]].
assert(BrIn:List.In branch(record_brs(memory s)top(BranchFrame slot::rest)))by(cbn[record_brs];rewrite Br;left;reflexivity).
assert(ChildNe:child<>branch).
{ destruct(Res eq_refl child Child)as[->|Out];[intro E;exact(NZ branch Live(eq_sym E))|intro E;subst;exact(Out BrIn)]. }
split.
- intros n In;destruct(Cache n In)as(Al&Dom&Len);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=branch))as[->|Ne].
+destruct(N.eq_dec slot 15)as[->|S15].
*rewrite(L15 eq_refl);destruct Rec as((w&W&Wb) &_);rewrite W;cbn[theWord];lia.
*rewrite(L14 ltac:(lia));exact Len.
+rewrite Other by(first[exact In|exact Ne|pose proof(YoT(kinds n));lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(decide(n=branch))as[->|Ne].
+rewrite Kind in E|-*;intros j J;destruct(N.eq_dec j slot)as[->|D].
*unfold Ynf;rewrite SlotW;cbn[theWord];exact ChildNe.
*unfold Ynf;rewrite SlotKeep by assumption;exact(E j J).
+destruct(kinds n)eqn:K;try exact E.
*rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[Ydl];lia]);exact E.
*intros j J;unfold Ynf,slot_address;rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[Ydl];lia]);exact(E j J).
Qed.
End QalG.

Module QalH.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9 Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO QaBD QaBE Qbf QaP QaBF Qac QaBB QaBG.
Import byte alignment.
Import QbL QzH QaEs QVv Qbc QdR QZ Qa0 QdY Qa1 Qay QfR Qdt Qzv QaKM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ydl8 {F} d off p:nibble_pairs d off p ->forall(s t:state 64 F)b k x,
Ya s(strlit "out")(b+n2w k)%w ->Ya s(strlit "i")(n2w x) ->
k+2*(x+d)<=dimword 64 ->YyM s b(k+2*x+off) ->evaluate(p,s)=(None,t) ->YyM t b(k+2*(x+d)).
Proof.
induction 1 as[|off key src p Dk Ik Limit Pair IH];intros s t b k x D X Room Prefix Run.
- destruct(YcX _ _ _ _ Run)as(w&_& ->);replace(k+2*(x+d))with(k+2*x+2*d)by lia;exact Prefix.
- destruct(YdU _ _ _ _ _ _ Run)as(v&z&Read&Steps& ->).
destruct(YboI s src v Read)as(w& -> &Small).
set(entry:=set_var key(ValWord w)s)in Steps.
assert(Keys:Ya entry key w/\Ya entry(strlit "out")(b+n2w k)%w/\Ya entry(strlit "i")(n2w x)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&O&I);destruct(Ya4 _ _ _ _ Steps)as(u&A&Tail).
destruct(Ya4 _ _ _ _ Tail)as(y&B&End).
destruct(YboH entry key w true K Small)as(hi&Hi&HSmall).
assert(Ad1:eval entry(YaGJ off)=Some(ValWord(b+n2w(k+2*x+off))%w))
by(rewrite(YaGK entry(b+n2w k)%w x off O I),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+off))with(k+2*x+off)by lia;reflexivity).
pose proof(YboJ entry u b(k+2*x+off)_ _ hi Prefix ltac:(lia)Ad1 Hi HSmall A)as P1.
pose proof(Yb91 _ _ _ _ A)as L1;pose proof(Yb91 _ _ _ _ B)as L2.
assert(Keys:Ya u key w/\Ya u(strlit "out")(b+n2w k)%w/\Ya u(strlit "i")(n2w x))by(unfold Ya;rewrite L1;auto).
destruct Keys as(Ku&Ou&Iu);destruct(YboH u key w false Ku Small)as(lo&Lo&LSmall).
replace(k+2*x+off+1)with(k+2*x+(off+1))in P1 by lia.
assert(Ad2:eval u(YaGJ(off+1))=Some(ValWord(b+n2w(k+2*x+(off+1)))%w))
by(rewrite(YaGK u(b+n2w k)%w x(off+1)Ou Iu),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+(off+1)))with(k+2*x+(off+1))by lia;reflexivity).
pose proof(YboJ u y b(k+2*x+(off+1))_ _ lo P1 ltac:(lia)Ad2 Lo LSmall B)as P2.
replace(k+2*x+(off+1)+1)with(k+2*x+(off+2))in P2 by lia.
apply(IH y z b k x);[unfold Ya;rewrite L2;exact Ou|unfold Ya;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
Lemma Ydl9 {F} full d p size b k:
nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->k+2*size<=dimword 64 ->
forall x(s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")(b+n2w k)%w ->
YyM s b(k+2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists y,y<=size<y+d/\cursor t(strlit "i")(strlit "n")y size/\Ya t(strlit "out")(b+n2w k)%w/\YyM t b(k+2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YYF _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done];[|injection E as<-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Y0D p Ordinary _ _ _ B);destruct r;contradiction||discriminate E. }
destruct Cur as(I&Narg).
assert(P:YyM u b(k+2*(x+d)))by(apply(Ydl8 d 0 p Shape(dec_clock s)u b k x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(YhS _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(YhS _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(YhS _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
exact(IH(size-(x+d))ltac:(lia)(x+d)eq_refl u t Go(conj I' N')D' P E).
Qed.
Theorem YdlA {F} (s t:state 64 F)b k n ret:
Ya s(strlit "out")(b+n2w k)%w ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->k+2*w2n n<=dimword 64 ->
YyM s b k ->
evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YyM t b(k+2*w2n n).
Proof.
intros D Narg Fits Cap Pre E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&final& [= <-] &Run& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
destruct(Ydq _ _ _ _ _(fun a b w=>YaGE _ YaGB a b w eq_refl)Run)as(u&Wide&Tail).
destruct(Ydq _ _ _ _ _(fun a b w=>YaGE _ YaGL a b w eq_refl)Tail)as(z&Narrow&Ret).
assert(DS:Ya start(strlit "out")(b+n2w k)%w)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(Ydl9 true 4 YaGB(w2n n)b k(proj1 YboK)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS ltac:(rewrite N.mul_0_r,N.add_0_r;exact Pre)Wide)as(x&Bound&C&Du&Data).
destruct(Ydl9 false 1 YaGL(w2n n)b k(proj2 YboK)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z(proj1 Bound)C Du Data Narrow)as(y&Stop&_&_&Full).
assert(Eq:y=w2n n)by lia;subst y;pose proof(Ypb _ _ _ Ret)as ->;exact Full.
Qed.
End QalH.

Module QalI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i Qa13 QalH QaKM Qzv QVv QaEs.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Q3M Qwl QfU Qo9 Qa11 QaP Qe5 Qa0 Qhm.
Import asm.
Import lemmas.
Import QTv QdY Qdl Qa0W Qit QfG.
Import SourceSemantics.
Import alignment.
Import QzH QbL Qbc Qhq Qdt Qgs.
Import Parameters.
Lemma YdlB {F} g src(s t:state 64 F)dst:
Ya s(strlit "out")dst ->Ya s(strlit "k") (n2w 0) ->
(exists w,eval s src=Some(ValWord w) /\w2n w<16) ->evaluate(YaGp g src,s)=(None,t) ->
exists k:N,k<=1/\ Ya t(strlit "k") (n2w k) /\ YyM t dst k.
Proof.
intros D K(v&V&Sv)E;unfold YaGp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- destruct(Ya4 _ _ _ _ E)as(u&W&SetK).
destruct(YcX _ _ _ _ SetK)as(one& [= <-] & ->).
assert(Dv:eval s(Var Local(strlit "out"))=Some(ValWord dst))by exact D.
destruct(YboB s u(Var Local(strlit "out"))src dst v Dv V Sv W)as(New&_).
exists 1;split;[lia|split;[unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
intros j J;assert(j=0)as ->by lia;rewrite(proj1 WORD_ADD_0);exact New.
- rewrite evaluate_eqn in E;injection E as<-;exists 0;split;[lia|split;[exact K|intros j J;lia]].
Qed.

Theorem YdlC {F} (s t:state 64 F)hp fp sp p n val:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(Yh guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
YaGs s t hp fp sp n val/\
(forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->YyM t hp(w2n len)).
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn_compact_to_nibbles body]in E.
apply after_mpt_guard in E;[|exact(proj1 M)].
Ltac decl E name V:=let u:=fresh "decl_state" in let B:=fresh "B" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(name&u&V&B& ->);clear E;rename B into E.
decl E byte0 Byte;destruct(YboI _ _ _ Byte)as(c0w& -> &C0s);decl E first_nibble First;decl E leaf Leaf.
destruct(Yw9 _ _ _ _ Leaf)as(flag& ->).
decl E odd Odd;match type of E with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Words:Ya start(strlit "p")p/\ Ya start(strlit "n")n/\ Ya start(strlit "is_leaf")flag).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(Ps&Ns&Fl).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&b&ls&rt&base&allocated&z&Size&L&Run&Init& ->).
cbn[extra.OPT_MMAP eval]in Size;rewrite Ns in Size;injection Size as<-.
assert(C:code start=Yi)by exact(proj1 M);rewrite C in L.
destruct(YAw(n2w 2*n)%w b ls rt(dec_clock start)allocated hp fp sp base C Ptr O L Run)as(-> &Room&Pt&Ot&Mem).
decl Init k0 K0;injection K0 as<-.
match type of Init with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "out")hp/\ Ya entry(strlit "k") (n2w 0) /\
Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\ Ya entry(strlit "is_leaf")flag).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Keys as(D&K&Pe&Ne&Fe).
destruct(Ydq _ _ _ _ _(YaGq _ _)Init)as(u&Write&Tail).
assert(Kc:Ya entry(strlit "c0")c0w).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(YboH entry(strlit "c0")c0w false Kc C0s)as(nv&Ev&Sv).
destruct(compact_first_byte _ _ entry u hp D K Write)as(k&Max&Ku&Loc&G&High).
destruct(YdlB _ _ entry u hp D K(ex_intro _ nv(conj Ev Sv))Write)as(k' &Max' &Ku' &Pre).
assert(k'=k)as ->.
{ unfold Ya in Ku,Ku';rewrite Ku in Ku';injection Ku' as Ke;
change(dimword 64)with 18446744073709551616 in Ke;rewrite !N.mod_small in Ke by lia;lia. }
assert(Kept:forall key w,key<>strlit "k" ->Ya entry key w ->Ya u key w)
by(intros key w Dif V;unfold Ya;rewrite Loc by exact Dif;exact V).
pose proof(Kept(strlit "p")p ltac:(discriminate)Pe)as Pu.
pose proof(Kept(strlit "n")n ltac:(discriminate)Ne)as Nu.
pose proof(Kept(strlit "out")hp ltac:(discriminate)D)as Du.
pose proof(Kept(strlit "is_leaf")flag ltac:(discriminate)Fe)as Fu.
destruct(Yql _ _ _ u _ _ Tail)as(vs&pc&ls2&sh&result0&done0&Args&Look&Convert&Ret).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as<-.
repeat rewrite(proj1 WORD_ADD_0)in Look.
assert(Mu:mapped u)by(eapply YQ;[exact Write|exact(YQ _ _ _ _ Run M)]).
rewrite(proj1 Mu)in Look.
pose proof(YaGI(ValWord(p+n2w 1)%w)n(ValWord(hp+n2w k)%w)pc ls2 sh(dec_clock u)done0 result0 Mu Look Convert)as(NZ&Fits&Width).
rewrite Width in Room.
assert(Sub:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);reflexivity).
assert(Plus:w2n(hp+n2w k)%w=w2n hp+k)by(apply Yq;pose proof(w2n_lt(Yab hp(n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct(YaGr _ _ _ _ _ _(dec_clock u)done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof(w2n_lt(Yab hp(n2w 2*n)%w));clear -NZ Room H Max;lia)Convert)as(Gt&Mt).
assert(NibT:YyM done0 hp(k+2*w2n(n-n2w 1)%w)).
{ assert(Dk:FLOOKUP Yi(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
pose proof Look as L2;unfold lookup_code in L2;rewrite Dk in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>apply(YdlA st done0 hp k(n-n2w 1)%w result0)end;[| |rewrite Sub;lia|rewrite Sub;pose proof(w2n_lt(Yab hp(n2w 2*n)%w));clear -NZ Room H Max;lia|exact Pre|exact Convert];
unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP set_locals locals]in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn[option.OPTION_BIND]in Ret;repeat rewrite(proj1 WORD_ADD_0)in Ret.
match type of Ret with context[if ?cond then _ else _]=>destruct cond end;[injection Ret as<- <-|discriminate].
assert(LenW:w2n(n2w k+n2w 2*(n-n2w 1))%w=k+2*w2n(n-n2w 1)%w).
{ unfold word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616 in*.
change(2 mod 18446744073709551616)with 2;rewrite Sub,!N.mod_small by lia;lia. }
split.
2:{ intros len leaf Eq;injection Eq as<- <-;rewrite(proj1 WORD_ADD_0),LenW;exact NibT. }
unfold YaGs;exists(n2w k+n2w 2*(n-n2w 1))%w,flag;split;[rewrite(proj1 WORD_ADD_0);reflexivity|split].
- unfold word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616 in*.
change(2 mod 18446744073709551616)with 2;rewrite Sub,!N.mod_small by lia;lia.
- split;[exact Room|split;[|split;[exact Ot|]]].
+change(YaL done0(Yab hp(n2w 2*n)%w)fp sp);unfold YaL;rewrite Gt;change(YaL u(Yab hp(n2w 2*n)%w)fp sp);unfold YaL;rewrite G;exact Pt.
+intros a Above;change(memory done0 a=memory s a).
assert(Ceil:w2n(Yab hp(n2w 2*n)%w)<=w2n sp)by(destruct Ot as(_&A&B&Lw&_);lia).
rewrite Mt by(right;rewrite Plus,Sub;clear -Room NZ Max Above Ceil;lia).
change(memory u a=memory s a);rewrite High by(right;clear -Room NZ Above Ceil;lia).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.
End QalI.

Module QalJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14 Qa15 Qa17 Qa75 Qa76 Qa77 Qhq.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU Qay Qag QcD Q8i QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M Qa0x Qa0y Qae Q7v Q3M Qwl QfU Qo9 Qa11 QaP Qe5 Qa0 Qhm.
Import asm.
Import lemmas.
Import QTv QdY Qdl Qa0W Qit QfG.
Import SourceSemantics.
Import alignment.
Import QzH QbL Qbc Qhq Qdt Qgs.
Import Parameters.
Import Qa78 Qa13 QalI Qzv QjO QVv QBy.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi.
Corollary YdlD {F} p n pc ls sh(s t:state 64 F)hp fp sp val:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
lookup_code Yi(strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->YaGs s t hp fp sp n val/\
(forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->YyM t hp(w2n len)).
Proof.
assert(D:FLOOKUP Yi(strlit "compact_to_nibbles")=
Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_compact_to_nibbles,Comb[One;One;One])))
by(vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply YdlC in E;[exact E|exact M|exact P|exact O| |];
match goal with|- Ya _ ?key ?word=>change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord word))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YdlE {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry/\ YaL entry hp' fp sp/\ YbI hp' fp sp/\ w2n hp<=w2n hp' /\
YUM s entry hp/\ Ya entry(strlit "arr")arr/\
Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\
FLOOKUP(locals entry) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final/\ memory t=memory final/\ evaluate(YaGx,entry)=(Some(panSem.Return out),final) /\
path=hp/\ w2n hp+w2n len<=w2n hp' /\ YyM entry path(w2n len) /\ be entry=be s.
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&pi0&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
pose proof(YaFe _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag&key&size&total& ->).
assert(Fr:QrC.framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXr _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&block&ls2&rt2&cn0&done0&final&Values&Look&Call&Finish& ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(Yb75 _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as Old;destruct(YdlD _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as((len&flag& -> &Fit&Room&Pt&Ot&High2) &Nib)end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(Yab hp(n2w 2*size)%w),hp,len,flag.
split;[exact(YQ _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change(memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as(_&H&Fp&_);lia.
- split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[reflexivity|split;[lia|split;[exact(Nib len flag eq_refl)|]]]]]]]]]].
8:{ destruct(evaluate_invariants _ _ _ _ Call)as(_&_&B1&_);destruct(evaluate_invariants _ _ _ _ Run)as(_&_&B2&_).
cbn[set_var set_locals be]in B1,B2|-*;rewrite B1;exact B2. }
all:try reflexivity;try exact Finish;
unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
 
Lemma YdlF {F}(s t:state 64 F)(key:word 64)n(bound:word 64):
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n bound ->memory t a=memory s a) ->
w2n key+n<=w2n bound ->aligned 3 bound ->n<dimword 64 ->w2n key+n<dimword 64 ->
YyM s key n ->YyM t key n.
Proof.
intros D Be Old Fit Al Nd Kd Pre j J;destruct(Pre j J)as(w&L&Sm);exists w;split;[|exact Sm].
unfold Yhn,mem_load_byte in*;rewrite D,Be.
assert(A:w2n(byte_align(key+n2w j)%w)+8<=w2n bound).
{ rewrite YdRE.
assert(P:w2n(key+n2w j)%w=w2n key+j)by(apply Yq;lia).
rewrite P;apply aligned_iff in Al;change(w2n bound mod 8=0)in Al.
assert(Bd:w2n bound=w2n bound/8*8)by(pose proof(N.div_mod(w2n bound)8 ltac:(discriminate));lia).
assert(Q:(w2n key+j)/8<w2n bound/8)by(apply N.div_lt_upper_bound;[discriminate|lia]).
lia. }
rewrite Old by exact A;exact L.
Qed.
End QalJ.

Module QalK.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QpJ QcX QaT QaVH QaSj QaDb QaKx QaSx QaSo Qaet Qaeu QaKF QaCu QaSf QaSg QaSh Qa8G QB7 QaWC QrC Qo9 QaWD QDP Q0r QaWH Qa78 Qa17 Qhq Qa14 Qa1D Qa6z Qa1C Qa6 Qa1B Qa1A Qa79 Qa19 Qa16 Qak Qwl QaWI QaG QaK QaWW QaWY QaWU QaWJ QaVc QaVK QN Qc5 Qac QU5 Qay QaWe QaWh QaWm Qa10 Qaw QaWc Qa0Z Qa0n QaP Qbf Qa75 QbL Qa0Y QcK Qa1J Qa0X Q8i QfR QaWd QaWK Qeg Qa0 QaD Qiw Qa18 QaZ Qa7A QaWA Qa11 QaO QaL1 Qoc Qws QaVI QaWB QfD QaWP Qm1 QaWs QaWO QaNI QaNL QaNM QaVb Qav Qae QT QU QQ QyM Qah QaWw.

Import QaWu QaWN Qo4 QaWL QaS Qad QZ QaWE QaWS QaWT QaWZ QaWn QaWo QaWp QaWM QaWx QaWt QaWv QBy.
Open Scope N_scope.
Local Opaque evaluate.
Import Qal2 QaLm Qaw Qay QrC.
Local Opaque Yi.
Local Example leaf_item_binding:
YaH3=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(YcnU(strlit "arr")1)YcnY.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example leaf_constructor_lookup:
FLOOKUP Yi(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(Yh guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem YdlG {F}(s t:state 64 F)hp fp sp arr path path_len flag p n lo hi out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->YuF s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(YaH3,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr/\memory t(hp+n2w 56)%w=panSem.Word len/\
lo<=w2n ptr/\w2n ptr+w2n len<=hi/\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n/\
memory t(hp+n2w 32)%w=panSem.Word path/\memory t(hp+n2w 40)%w=panSem.Word path_len/\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(YaH7 s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned&_&_).
rewrite leaf_item_binding in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args&body&ls&rt&val&parsed&last&Args&Look&Parse&Tail& ->).
destruct(YcnW s parsed(strlit "arr")arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)
as(tag&ptr&len&total& -> &Lo&Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QrC.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YXr _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped&Ordered&Pointers&BelowF&_).
unfold YcnY in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)
as(values&leaf&le&sh&result&made&last' &Values&Lookup&Construct&Finish& ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as<-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY|+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:Ya make(strlit "nib")path/\Ya make(strlit "nlen")path_len/\
Ya make(strlit "vptr")ptr/\Ya make(strlit "vlen")len).
{ unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A&B&X&Y).
pose proof(YcnX make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)
as(_&Ptr&Len).
pose proof(YcHr make made hp path path_len ptr len result C
(proj1 Pointers)A B X Y Construct)as Tag.
assert(Sc:YCa(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(YcJf make made hp path path_len ptr len result C(proj1 Pointers) (proj1(proj2 Ordered))A B X Y Construct)as(K32&K40).
destruct(YaAQ make made hp result C(proj1 Pointers) (proj1(proj2 Ordered))Sc Construct)
as(-> &_&_&_&Outside).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:Ya leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:Ya leaf_entry(strlit "p")p/\Ya leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval&Nval).
destruct(YcO _ _ _ _ _ _ Finish)as(u&First&Next).
destruct(YcO _ _ _ _ _ _ Next)as(v&Second&Return).
destruct(Ybj _ _ _ _ First)as(Lu&_).
assert(Lf:Ya u(strlit "lf")hp)by(unfold Ya;now rewrite Lu).
assert(Nf:Ya u(strlit "n")n)by(unfold Ya;now rewrite Lu).
destruct(YbH leaf_entry u _(Var Local(strlit "p"))_ _(Ybd leaf_entry _ _(n2w 8)Leaf)Pval First)as(_&_&Keep1).
destruct(YbH u v _(Var Local(strlit "n"))_ _(Ybd u _ _(n2w 16)Lf)Nf Second)as(_&Stored2&Keep2).
pose proof(f_equal(@memory _ _) (YbVS _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off[->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite<-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
- change(memory last'(hp+n2w 32)%w=panSem.Word path);rewrite Mem,Keep2,Keep1;[exact K32| |];
intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 40)%w=panSem.Word path_len);rewrite Mem,Keep2,Keep1;[exact K40| |];
intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- intros a Low;change(memory last' a=memory s a);rewrite Mem.
pose proof(w2n_lt hp)as HL;pose proof Ord as(_&Hl&Fp&_);change scratchStart with 2952790016 in Hl,Fp.
assert(N8:a<>(hp+n2w 8)%w)by(intro E;subst a;rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N16:a<>(hp+n2w 16)%w)by(intro E;subst a;rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep2 by exact N16;rewrite Keep1 by exact N8.
change(memory made a=memory s a);rewrite Outside by(left;lia).
change(memory parsed a=memory s a);apply(proj2(proj2 BelowF));lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Be&_);exact Be.
Qed.
End QalK.

Module QalL.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QpJ QcX QaT QaVH QaSj QaDb QaKx QaSx QaSo Qaet Qaeu QaKF QaCu QaSf QaSg QaSh Qa8G QB7 QaWC QaWD QDP Q0r QaWG Qa7g Qa0b Qo9 QrC QaWH Qa78 Qa17 Qhq Qa14 Qa1D Qa6z Qa1C Qa6 Qa1B Qa1A Qa79 Qa19 Qa16 Qak Qwl QaWI QaG QaK QaWW QaWY QaWU QaWJ QaVc QaVK QN Qc5 Qac QU5 Qay QaWe QaWh QaWm Qa10 Qaw QaWc Qa0Z Qa0n QaP Qbf Qa75 QbL Qa0Y QcK Qa1J Qa0X Q8i QfR QaWd QaWK Qeg Qa0 QaD Qiw Qa18 QaZ Qa7A QaWA Qa11 QaO QaL1 Qoc Qws QaVI QaWB QfD QaWP Qm1 QaWs QaWO QaNI QaNL QaNM QaVb Qav Qae QT QU QQ QyM Qah QaWw.

Import QaWu QaWN Qo4 QaWL QaS Qad QZ QaWE QaWS QaWT QaWZ QaWn QaWo QaWp QaWM QaWx QaWt QaWv QBy.
Open Scope N_scope.
Local Opaque evaluate.
Import QaWH Qal2 QalJ QalK QSB Q0X QCz Q3g Qzv QBy QaO.
Import alignment.
 
Lemma YdlH {F}(s t:state 64 F)(hp next:word 64)live kinds more ks:
Yvk s(w2n hp)live kinds ->Yj6(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
forall n,live n ->Yug(ks n) ->exists key len,memory t(n+n2w 32)%w=Word key/\memory t(n+n2w 40)%w=Word len/\
(len=n2w 0 \/Yx2 t key len(w2n next)) /\Yij(YKO key(w2n len))(YvT more ks).
Proof.
intros Sep Blocks Al Grow D Be Old Fresh Same n In Pb.
rewrite Same in Pb by exact In.
destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj).
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HL.
assert(Pb40:40+8<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn[Ydl];lia).
exists key,len;split;[rewrite Old;[exact P|rewrite Yq by lia;lia]|split;[rewrite Old;[exact L|rewrite Yq by lia;lia]|split]].
- destruct Sl as[Z|(Kf&Pre)];[now left|right].
split;[lia|].
apply(YdlF s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m&Im&Lo&Hi).
destruct(Fresh m Im)as[Om|Nm].
+apply(Dj x Cx);exists m;split;[exact Om|rewrite<-(Same m Om);lia].
+destruct Cx as(i&I& ->).
destruct Sl as[Z|(Kf&_)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite YdRE in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply Yq;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
 
Lemma YdlI(key len base:word 64)live kinds more ks(hp:word 64):
w2n hp<=w2n key ->w2n key+w2n len<=w2n base ->Yj6(w2n hp)live kinds ->aligned 3 hp ->
(forall n,more n ->live n \/n=base) ->(forall n,live n ->ks n=kinds n) ->
Yij(YKO key(w2n len))(YvT more ks).
Proof.
intros Lo Hi Blocks Al More Same x(i&I& ->)(m&Im&L&U).
rewrite YdRE in L,U.
assert(P:w2n(key+n2w i)%w=w2n key+i)by(apply Yq;pose proof(w2n_lt base);lia).
rewrite P in L,U;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate)).
assert(Q:w2n key+i<8+(w2n key+i)/8*8)by(pose proof(N.mod_lt(w2n key+i)8 ltac:(discriminate));pose proof(N.div_mod(w2n key+i)8 ltac:(discriminate));lia).
destruct(More m Im)as[Om| ->].
- pose proof(proj1 Blocks m Om);rewrite(Same m Om)in U.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
assert(Bd:w2n hp=w2n hp/8*8)by(pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia).
assert(Dv:w2n hp/8<=(w2n key+i)/8)by(apply N.div_le_mono;[discriminate|lia]).
lia.
- lia.
Qed.

Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->Yj6 hp live kinds ->Yj6 upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:
Yj6(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\Yht kinds base kind node=kinds node.
Proof.
intros(Fit&_)Grow n In;split;[left;exact In|].
unfold Yht;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Ydl]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=Ycni.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:
FLOOKUP Yi(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(Yh guestFn_rlp_list_to_slices,
(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with|- (if ?test then _ else _)=_=>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.
Theorem YdlJ {F}(s t:state 64 F)hp fp sp ptr rem lo hi out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
(out=YaHY/\YaL t hp fp sp) \/
exists(count:word 64)(entry final:state 64 F),
let next:=Yab hp(n2w(w2n count*16))in
mapped entry/\YaL entry next fp sp/\YbI next fp sp/\
w2n hp+w2n count*16<=w2n next/\
Ya entry(strlit "arr")hp/\YuF entry hp(w2n count)lo hi/\
Ya entry(strlit "p")ptr/\Ya entry(strlit "n")rem/\be entry=be s/\
memory t=memory final/\globals t=globals final/\
((count=n2w 2/\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17/\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold Yh in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&last&_&It& ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err&finish&_&Err& ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in*end.
destruct(YaG6 _ _ _ _ start finish _(proj1 Map)Err)
as(args&body&ls&rt&value&parsed&Args&Look&Parse&Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as<-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:QrC.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YaHW _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)
as(Mapped&Order& (Pointers& (_&BeP&_) &_)).
destruct(YaAu ptr rem value
(YaAt ptr rem body ls rt(dec_clock start)parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))
as(tag&data&len& -> &Lo&Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(YaHZ _ _ before finish out(proj1 Mapped)Tail)as[(Returned& ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))
by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycnj before finish hp fp sp tag data len rem lo hi out
Mapped Pointers Order Item ltac:(lia)ltac:(lia)Cap List)
as(count&entry&final&M& (Size&Ap&Op& (_&BeE&_) &_) &Arr&Rows&Keep&Gl&Mem&Choice).
assert(Pe:Ya entry(strlit "p")ptr)
by(unfold Ya;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:Ya entry(strlit "n")rem)
by(unfold Ya;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
assert(BeS:be entry=be s)by(rewrite BeE;unfold before;cbn[set_var set_locals be];rewrite BeP;reflexivity).
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj BeS(conj Mem(conj Gl Choice))))))))))).
Qed.
End QalL.

Module QalM.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7v Q8i QfR Qav Qae QaWM QaWf Qa0w Q4Z Qaw QZ Q1b QT QU QQ QyM Qo4 QaL1 QaVI QaO Qws Qa0 QaD Qbf QY Qad Qa75 QN QcX.
Import Parameters.
Import Q7v Qa1E QaWc QaWL QaWd QaWK QaWJ Q8i QfR Qav Qae QaWM QyM Qo4 QZ QQ Qws QU Qaw QaZ QaWg QaWh QalF Qal2 QalG QaSf.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdlK {F}(s t:state 64 F)hp fp sp top child lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s(strlit "result")child ->YgC live child ->
YnY s hp lo hi kinds live ->
evaluate(YaG1,s)=(None,t) ->
let ks:=Yht kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
YnY t(Yab hp(n2w 56))lo hi ks more/\
YUM s t hp/\
(w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(hp+n2w 16)%w=memory s(top+n2w 56)%w) /\
memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(Ya4 _ _ _ _ Run)as(u&Guard&Rest).
pose proof(YMt _ _ s u(proj1 M)Guard)as ->.
destruct(YdU _ _ _ _ _ _ Rest)as(ck&z&_&Tail& ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(Ya4 _ _ _ _ Tail)as(v&Check&Build).
pose proof(YMt _ _ start v(proj1 M)Check)as ->.
destruct(Yhk _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Call&Finish& ->).
assert(R:Ya start(strlit "result")child).
{ unfold start;exact(Yat s(strlit "ck")ck(strlit "result")child ltac:(discriminate)Child). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment YbJ(n2w 64));panLang.Load One(increment YbJ(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment YbJ(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment YbJ(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(Yg0 _ _ _ P)as(nib& ->).
destruct(Yg0 _ _ _ Q)as(len& ->).
cbn[eval option.OPTION_BIND]in A;rewrite R in A;injection A as<-.
change(lookup_code(code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 M),YaFy in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock start))in Call.
assert(Nib:Ya callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:Ya callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Ycp5 callee alloc hp fp sp nib len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> &Room&Lim&_&Keep) &Allocated).
destruct(YcHs callee alloc hp nib len child(ValWord hp)(proj1 M)(proj1 Arena)Nib Len Ch Call)as(_&Link).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
assert(T:Ya entry YbJ top).
{ unfold entry,start,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(Ycp4 entry y(strlit "ex") (Yab hp(n2w 56))hp
top lo hi ks more Ex T(or_intror eq_refl)Allocated Finish)as(End&_&Bound).
assert(HSp:w2n(Yab hp(n2w 56))<=w2n sp)by(destruct Order as(_&_&C&D&_);change(w2n Yz)with scratchStart in Lim;lia).
split;[exact End|split;[|split]].
2:{ intros Low High.
assert(T56:w2n(top+n2w 56)%w=w2n top+56)by(apply Yq;lia).
pose proof(w2n_lt(Yab hp(n2w 56))).
change(memory y(hp+n2w 16)%w=memory s(top+n2w 56)%w).
rewrite(Ydl1 entry y(strlit "ex")hp top Ex T).
- change(memory alloc(top+n2w 56)%w=memory s(top+n2w 56)%w);rewrite Keep;[reflexivity|right;rewrite T56;lia].
- intro E;apply(f_equal w2n)in E;rewrite T56,Yq in E by lia;lia.
- exact Finish. }
2:{ change(memory y(hp+n2w 48)%w=panSem.Word child);rewrite Bound;[exact Link| |];
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt(Yab hp(n2w 56)));lia);lia. }
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite Yq in Older by(pose proof(w2n_lt(Yab hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a(or_introl OldAddr)).
Qed.
Lemma YdlL {F}(s:state 64 F)hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
forall b,List.In b(record_brs(memory s)top frames) ->live b.
Proof.
revert top;induction frames as[|f rest IH];intros top Act b I;[contradiction|].
destruct Act as(arr&prev&_&_&Br&Link&Tail).
cbn[record_brs]in I;rewrite Link in I;cbn[theWord]in I;apply in_app_or in I as[I|I].
- destruct f;[contradiction|].
destruct Br as(br&L&_&B);rewrite B in I;cbn[theWord]in I;destruct I as[<-|[]];exact L.
- exact(IH prev Tail b I).
Qed.
Theorem YdlM {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s Ygv(n2w 0) ->
Ya s(strlit "result")child ->YgC live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
YnY s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->
separated_record_arrays(memory s)top(ExtensionFrame::rest)kinds live ->
YMC s db arr n lo hi end_db ->
YM0 0(w2n end_db)kinds live ->
w2n end_db<=w2n hp ->
Ydl5 s top(ExtensionFrame::rest)0 live kinds hi ->hi<=heapEnd ->
evaluate(YaG1,s)=(None,t) ->
let next:=Yab hp(n2w 56)in
let ks:=Yht kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
exists parent,
w2n hp<=w2n next/\YaL t next fp sp/\YbI next fp sp/\
Ya t YbJ parent/\Ya t Ygv(n2w 0) /\
Ya t(strlit "result")hp/\
witness_chain(memory t)(w2n sp)scratchEnd parent rest/\
YnY t next lo hi ks more/\
active_witness_records t next lo hi ks more parent rest/\
separated_record_arrays(memory t)parent rest ks more/\
YMC t db arr n lo hi end_db/\
YM0 0(w2n end_db)ks more/\Ydl5 t parent rest 0 more ks hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Asm HiE Run next ks more.
pose proof Chain as ChainC;pose proof Record as RecordC;pose proof Order as(HBase&_&_&_&_&HAl&_).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YdlK s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New&Kept&Len16&Link48).
destruct(YaG2 s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode
Ceiling Chain Run)as(parent&P&Result&Md&Ptr&Ord&Grow&Ch&_).
destruct Chain as(_&Low&High&_&saved&Link&Tail).
destruct(YaHj s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved&Above).
assert(Same:parent=saved).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d&prev&_&_&_&Link' &Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_&prev&_&Link' &_&Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,Yht;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[Ydl]in Fit;lia. }
assert(NewNodes:Ycnw(w2n hp)live more).
{ intros node[In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(Ycnu parent rest(memory s)(w2n top+88)scratchEnd a
Tail Ceiling A);lia. }
assert(Database:YMC t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycp0 s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(Ycns s t hp next lo hi kinds live ks more parent rest Older);
[exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+exact(Ycnz s t hp lo hi kinds live ks more parent rest Older Ranges
NewNodes OldKinds Scratch).
+split;[exact Database|].
split;[exact(Ycnx 0(w2n end_db)(w2n hp)kinds live ks more
Prefix DbEnd NewNodes OldKinds)|].
destruct Asm as(XS&RecS&DupS&_).
pose proof(Ydl4(memory s)(memory t)(w2n sp)top(ExtensionFrame::rest)ChainC
(fun a A _ _ _=>Above a A))as Cells.
destruct(Ydl3 _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
assert(LinkT:memory t top=panSem.Word parent)by(destruct Cells as(K0&_);rewrite K0;exact Link).
pose proof(YdlL s hp lo hi kinds live top(ExtensionFrame::rest)RecordC)as BrsLive.
destruct RecS as((w&W&Wb) &_).
assert(BE:record_brs(memory t)parent rest=record_brs(memory s)parent rest)
by(pose proof BrsEq as X;cbn[record_brs app]in X;rewrite LinkT,Link in X;exact X).
split;[|split;[destruct RecT as(_&RT);rewrite LinkT in RT;exact RT|split]].
*apply(Ydjv t live kinds hp extension_block(Ydju s t hp live kinds(proj1 Forest)XS Kept)).
-- intro L;pose proof(proj1(proj1 Forest)hp L);pose proof(YoT(kinds hp));lia.
-- exact HAl.
-- apply fresh_cache_domain;[exact HBase|destruct Ord as(_&OC&_);unfold next in*;lia|exact HAl].
-- rewrite(Len16 Low ltac:(lia)),W;cbn[theWord];lia.
-- rewrite Link48;cbn[theWord];intro EC;subst child;destruct Live as[Z|L];
[change(w2n(n2w 0:word 64))with 0 in HBase;rewrite Z in HBase;change sourceBase with 2701131776 in HBase;cbn in HBase;lia|
pose proof(proj1(proj1 Forest)hp L);pose proof(YoT(kinds hp));lia].
*cbn[record_brs app]in DupS;rewrite Link in DupS;cbn[theWord]in DupS;rewrite BE;exact DupS.
*intros _ r R;right;unfold Ya in R,Result;rewrite Result in R;injection R as<-.
intro I;rewrite BE in I.
assert(L:live hp)by(apply(BrsLive hp);cbn[record_brs app];rewrite Link;exact I).
pose proof(proj1(proj1 Forest)hp L);pose proof(YoT(kinds hp));lia.
Qed.
End QalM.

Module QalN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QaWj Qa0o Qjr Qa0x Q4Z QfR Qav Qae Q8i QaWi QaWk QaWM QaWB QaO QyM Qo4 QaVI QQ Qwl QaK QaG QZ Qak QY QbL Qa0 QU Qbf QaD Qws Qe5 QaWL QaWJ.

Open Scope N_scope.
Local Opaque evaluate.

Import QaWl QalF.
Local Lemma advancing_branch_occupancy {F}(s t:state 64 F)top guard:
Ya s YbJ top ->
evaluate(If guard(Store(increment YbJ(n2w 40))
(Op Add[panLang.Load One(increment YbJ(n2w 40));Const(n2w 1)]))Skip,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\
(forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(YtD _ _ _ _ Run)as(value&Value).
destruct(YAX _ _ _ _ Value)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ _(n2w 40)Top)Value Run)as(_&_&Keep).
destruct(Ybj _ _ _ _ Run)as(L&G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as<-;auto.
Qed.

Theorem YdlN {F}(s t:state 64 F)
(hp fp sp branch top arr:word 64)slot lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s YxB branch ->
Ya s(strlit "i")(n2w slot) ->slot<16 ->
memory s(top+n2w 24)%w=panSem.Word arr ->
YuF s arr 17 lo hi ->hi<dimword 64 ->
live branch ->kinds branch=branch_block ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
YnY s hp lo hi kinds live ->
evaluate(YaCg,s)=(None,t) ->
YnY t hp lo hi kinds live/\
(forall prev,memory s top=panSem.Word prev ->
Ya t YbJ(if slot<? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,YcpJ off ->a<>(branch+n2w off)%w) ->
a<>(top+n2w 32)%w ->memory t a=memory s a) /\
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\
(slot<15 ->forall a,a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(Ya4 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(index&Step& ->).
pose proof(Ybd s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as<-.
set(start:=set_var(strlit "i")(ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(I:Ya start(strlit "i")(n2w(slot+1)))by apply YaS.
assert(T:Ya start YbJ top)
by(exact(Yat s(strlit "i")(ValWord(n2w(slot+1)))YbJ top ltac:(discriminate)Top)).
assert(B:Ya start YxB branch)
by(exact(Yat s(strlit "i")(ValWord(n2w(slot+1)))YxB branch ltac:(discriminate)Br)).
rewrite I in Test;cbn[ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(Ya4 _ _ _ _ Test)as(v&PutSlot&Finish).
pose proof(Ybd start _ _(n2w 32)T)as Addr;unfold increment,YbJ in Addr.
destruct(YbH start v _(Var Local(strlit "i"))_ _ Addr I PutSlot)as(_&_&Keep).
destruct(Ybj _ _ _ _ PutSlot)as(L&_).
destruct(Ya4 _ _ _ _ Finish)as(z&StepSlot&StepMode).
destruct(YcX _ _ _ _ StepSlot)as(new_slot&_& ->).
destruct(YcX _ _ _ _ StepMode)as(new_mode&_& ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite Yq in Fit by lia.
destruct Order as(_&Heap&Fp&Sp&_);lia. }
destruct Forest as(Layout&Graph&Values).
split.
+split;[exact Layout|].
exact(conj(Yco0 _ _ hp _ _ Layout Graph Old)
(YcnP _ _ hp lo hi _ _ Layout Values Old)).
+split;[|split;[|split;[intro;lia|intros _ a D;exact(Keep a D)]]].
*intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold Ya,YbJ in*;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
*intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(YaFf,start)=(None,t))in Test.
destruct(YdU _ _ _ _ _ _ Test)as(src&v&Read&Rest& ->).
rewrite(YQj start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var(strlit "arr2")(ValWord arr)start)in Rest.
assert(A:Ya entry(strlit "arr2")arr)by apply YaS.
assert(T':Ya entry YbJ top)
by(exact(Yat start(strlit "arr2")(ValWord arr)YbJ top ltac:(discriminate)T)).
assert(B':Ya entry YxB branch)
by(exact(Yat start(strlit "arr2")(ValWord arr)YxB branch ltac:(discriminate)B)).
destruct(Ydl2 entry v hp fp sp arr branch top lo hi kinds live
M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End&Parent&Keep&Len).
split;[exact End|].
split;[|split;[|split;[|intro;lia]]].
+intros prev Link;change(Ya(YcQ start v(strlit "arr2"))YbJ prev).
apply YcJ;[discriminate|exact(Parent prev Above Link)].
+intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|
apply Off;now right;right;left|apply Off;now right;right;right].
+intros _;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);exact(Len Above Room).
Qed.
Theorem YdlO {F}(s t:state 64 F)
(hp fp sp branch top child arr:word 64)slot lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s(strlit "result")child ->
memory s(top+n2w 16)%w=panSem.Word branch ->
YMl(memory s)top(BranchFrame slot) ->
Ycnm s top arr 17 lo hi ->
w2n arr+272<=w2n hp ->
YM0(w2n arr)(w2n arr+272)kinds live ->
hi<dimword 64 ->live branch ->kinds branch=branch_block ->YgC live child ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
YnY s hp lo hi kinds live ->
evaluate(YaFR,s)=(None,t) ->
YnY t hp lo hi kinds live/\
(forall prev,memory s top=panSem.Word prev ->
Ya t YbJ(if slot<? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,YcpJ off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->
a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->
memory t a=memory s a) /\
memory t(slot_address branch slot)=panSem.Word child/\
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\
(slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
Proof.
intros M Arena Order Top Child Br(Index&Tag&Cursor) (Arr&Rows)
Extent SeparatedRanges Hi Live Kind Valid Low Upper(Layout&Graph&Values)Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_&Heap&Fp&Sp&_);lia. }
destruct(YdU _ _ _ _ _ _ Run)as(b&u&BRead&Body& ->).
rewrite(YQj s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var(strlit "br")(ValWord branch)s)in Body.
assert(T:Ya outer YbJ top)
by(exact(Yat s(strlit "br")(ValWord branch)YbJ top ltac:(discriminate)Top)).
destruct(YdU _ _ _ _ _ _ Body)as(i&v&Read&Updates& ->).
rewrite(YQj outer top 32(n2w slot)i T Cursor Read)in Updates.
set(entry:=set_var(strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:Ya entry YbJ top/\Ya entry(strlit "i")(n2w slot) /\
Ya entry YxB branch/\Ya entry(strlit "result")child).
{ unfold entry,outer,Ya,YbJ,YxB;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Ready as(Te&I&B&Ch).
destruct(Ya4 _ _ _ _ Updates)as(linked&PutChild&Rest).
destruct(Ya4 _ _ _ _ Rest)as(ready&Occ&Advance).
destruct(YcpI entry linked(w2n hp)kinds live branch child slot lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)
as(Linked&VLinked).
destruct(YbH entry linked child_address(Var Local(strlit "result"))_ child
(YaFN entry branch slot B I)Ch PutChild)as(_&Stored&KeepChild).
destruct(Ybj _ _ _ _ PutChild)as(L&G).
assert(Tl:Ya linked YbJ top)by(unfold Ya;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr&Gr&KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite Yq in Fit by lia;lia. }
assert(Forest:YnY ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(Yco0 _ _ hp _ _ Layout Linked KeepHeap)
(YcnP _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(Ycny(w2n arr)(w2n arr+272)(w2n hp)kinds live
branch a(32+slot*8)Layout ltac:(pose proof(w2n_lt hp);lia)Live
ltac:(rewrite Kind;cbn[Ydl];lia)SeparatedRanges From To). }
assert(ReadyRows:YuF ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr&len&Data&Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in*;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(Yzs arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(Yzs arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(Yzs arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(Yzs arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)
by(exact(YQ _ _ _ _ Occ(YQ _ _ _ _ PutChild M))).
assert(Ptrs:YaL ready hp fp sp)by(unfold YaL;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,Ya entry k w ->Ya ready k w).
{ intros k w W;unfold Ya;rewrite Lr,L;exact W. }
destruct(YdlN ready v hp fp sp branch top arr slot lo hi kinds live
Map Ptrs Order(Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind
Low Upper Forest Advance)as(End&Parent&Last&LenA&SameA).
split;[exact End|].
split;[|split;[|split;[|split]]].
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;lia. }
apply YcJ;[discriminate|apply YcJ;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
- change(memory v(slot_address branch slot)=panSem.Word child).
rewrite Last.
+rewrite KeepOcc;[exact Stored|intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia].
+left;rewrite ExactSlot;lia.
+intros off Off E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by(pose proof(w2n_lt hp);destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia.
- intros S15;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);rewrite(LenA S15).
rewrite KeepOcc,KeepChild;[reflexivity| |].
+change((top+n2w 56)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
- intros Small;change(memory v(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
assert(B16:w2n(branch+n2w 16)%w=w2n branch+16)by(apply Yq;pose proof(w2n_lt hp);lia).
rewrite(SameA Small).
+rewrite KeepOcc,KeepChild;[reflexivity| |].
*change((branch+n2w 16)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,B16 in E;lia.
*intro E;apply(f_equal w2n)in E;rewrite B16,Yq in E by lia;lia.
+intro E;apply(f_equal w2n)in E;rewrite B16,Yq in E by lia;lia.
Qed.
End QalN.

Module QalO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaWl Qa0z Qjr QaWc QaWL QaWd QaWK QaWJ Q8i QfR Qav Qae QaWM QyM Qo4 QZ QQ Qws QU.

Open Scope N_scope.

Import QalN QalG.
Theorem YdlP {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s Ygv(n2w 0) ->
Ya s(strlit "result")child ->YgC live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
YnY s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays(memory s)top(BranchFrame slot::rest)kinds live ->
YMC s db arr n lo hi end_db ->
YM0 0(w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
Ydl5 s top(BranchFrame slot::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->
evaluate(YaFR,s)=(None,t) ->
exists parent frames mode,
Ya t YbJ parent/\Ya t Ygv(n2w mode) /\
YaL t hp fp sp/\
witness_chain(memory t)(w2n sp)scratchEnd parent frames/\
YnY t hp lo hi kinds live/\
active_witness_records t hp lo hi kinds live parent frames/\
separated_record_arrays(memory t)parent frames kinds live/\
YMC t db arr n lo hi end_db/\
((mode=0/\exists node,Ya t(strlit "result")node/\YgC live node) \/
(mode=2/\exists j,frames=BranchFrame j::rest/\Ya t(strlit "slot")(n2w j))) /\
Ydl5 t parent frames mode live kinds hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Asm NZ HiE Run.
pose proof Record as(ds&saved&Extent&Desc& (branch&Branch&Kind&Br) &Link&Older).
pose proof Desc as(Ds&_).
pose proof Sep as(ds' &saved' &D&L&Ranges&OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_&Low&High&Fields&_).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_&Heap&Fp&Sp&_);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(YdlO s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)
Branch Kind Live Low ltac:(lia)Forest Run)as(New&Parent&Keep&SlotW&L15&L14).
destruct(Ydl7 s t hp sp top branch child saved slot rest live kinds hi(proj1 Forest)NZ Branch Kind HP HiE(proj1 Fields)
Chain Br Link Asm Child Keep SlotW L15 L14)as(XT&Cells&BrT&LinkT).
pose proof Asm as(_&RecS&DupS&_).
destruct(Ydl3 _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,YcpJ off ->off+8<=Ydl(kinds branch)).
{ intros off H;unfold YcpJ in H;rewrite Kind;cbn[Ydl].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->Ycot kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index&_);rewrite Kind;cbn[Ydl];lia.
- destruct(classical_dec(exists off,YcpJ off/\a=(branch+n2w off)%w))
as[(off&Off&Equal)|Outside].
+exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
*intros off Off Eq;apply Outside;exists off;auto.
*intros ->;rewrite Yq in Fit by lia;lia.
*intros ->;rewrite Yq in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(Ycnu top(BranchFrame slot::rest)
(memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above&_).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite Yq in Above by
(pose proof(OffsetRoom off Off);rewrite Kind in*;cbn[Ydl]in*;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn[Ydl]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I&_);lia.
- exact(Ycnv _ _ _ _ _ _ _ 32 Chain Ceiling A(or_introl eq_refl)).
- exact(Ycnv _ _ _ _ _ _ _ 40 Chain Ceiling A(or_intror(or_introl eq_refl))). }
destruct(Ycov s t hp lo hi kinds live top(BranchFrame slot::rest)
Record Sep(proj1 Forest)Writes Scratch)as(After&Separated).
assert(Database:YMC t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycp0 s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node&off&In&Space&Eq).
exact(False_rect _(Ycny 0(w2n end_db)(w2n hp)kinds live
node a off(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(YaFq s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent&frames&mode&P&Md&End&Current&_&Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot<? 15 then top else saved)).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small&Slot& -> & ->)|(Last&Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(Ycnt _ _ _ _ _ _ _ _ slot(slot+1)After)|].
split;[exact Separated|split;[exact Database|split;[right;split;[reflexivity|exists(slot+1);auto]|]]].
split;[exact XT|split;[exact RecT|split;[|intro E;discriminate E]]].
change(NoDup(record_brs(memory t)top(BranchFrame slot::rest)));rewrite BrsEq;exact DupS.
- assert(LtFalse:(slot<? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_&older&_&_&_&Stored&Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_&older&_&Stored&_&TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|split;[left;split;[reflexivity|]|]]]].
+exists branch;split;[exact Result|now right].
+rewrite<-BrsEq in DupS;cbn[record_brs app]in DupS;rewrite BrT,LinkT in DupS;cbn[theWord]in DupS.
apply NoDup_cons_iff in DupS as(Out&DupT).
destruct RecT as(_&RT);rewrite LinkT in RT;cbn[theWord]in RT.
split;[exact XT|split;[exact RT|split;[exact DupT|]]].
intros _ r R;right;unfold Ya in R,Result;rewrite Result in R;injection R as<-;exact Out.
Qed.
End QalO.

Module QalP.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa10 Q7v Qjr QaWb QaWc QaWd QaWL QaWK Q8i Qa0X QfR Qav Qae QaWM QyM Qo4 QaD Qbf Qa0 QU QQ.
Import finite_map.
Import panSem.
Import QaWh QaWm QfR Qav Qae Qa0X QaWM QaWc QaWL QaWd QaWK QyM Qo4 QaWZ QaD QU QaP QQ Qaw QaZ QaWe QaWn Qal2 QalG QalO QalM QaSf Q8i QKJ Qa10 QaWb QZ Qws Qoc Qaeu.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition resume_dispatch:prog 64:=
match YaFr with Dec _ _ _(Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If(Cmp asm.Equal(panLang.Load One(increment YbJ(n2w 8))) (Const(n2w 1)))
YaG1 YaFR.
Proof. reflexivity. Qed.

Theorem YdlQ {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s Ygv(n2w 0) ->
Ya s(strlit "result")child ->YgC live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
YnY s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays(memory s)top(frame::rest)kinds live ->
YMC s db arr n lo hi end_db ->
YM0 0(w2n end_db)kinds live ->
evaluate(snd Ylq,s)=(None,t) ->
exists entry last,
evaluate(Ycp2 frame,entry)=(None,last) /\t=YcQ s last(strlit "hash") /\
mapped entry/\YaL entry hp fp sp/\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
YnY entry hp lo hi kinds live/\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays(memory entry)top(frame::rest)kinds live/\
YMC entry db arr n lo hi end_db/\
(forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w) /\
(forall a,memory entry a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) /\
Yu2 s entry(w2n sp).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(YaFt s top Mode Top(proj1 Chain))in Run.
destruct(YdU _ _ _ _ _ _ Run)as(hash&last&_&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(entry&Store&Dispatch).
assert(S:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w Ne W;unfold start;apply Yat;[congruence|exact W]. }
destruct(Ycos start entry hp child lo hi kinds live Forest Live
(S(strlit "result")child ltac:(discriminate)Child)Store)as(New&G&L&Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base&Heap&Fp&Sp&_).
change(2701131776<=w2n hp)in Base.
pose proof(Ycox kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(YaFu start entry child sp
(S(strlit "result")child ltac:(discriminate)Child)HeadBound Store)
as(_&_&Above).
assert(Locs:forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w).
{ intros key w Ne W;unfold Ya;rewrite L;exact(S key w Ne W). }
assert(T:Ya entry YbJ top)by exact(Locs YbJ top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a(Low&_);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->Ycot kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node&In&At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[Ydl];lia. }
destruct(Ycov s entry hp lo hi kinds live top(frame::rest)
Records Separated(proj1 Forest)(fun a _=>NewWrites a))as(NewRecords&NewSeparated).
{ intros a A;apply Above.
pose proof(Ycnu top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:YMC entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom&_&Endian&_).
exact(Ycp1 s entry db arr n lo hi end_db
(w2n hp)kinds live Db(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(Ycp2 frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_&_&_&Fields&_).
destruct frame;[eapply YaG3|eapply YaFv];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(YQ _ _ _ _ Store M)|split;[unfold YaL;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb(conj Locs(conj Writes Above))))))).
Qed.
Lemma YdlR {F}(s e:state 64 F)(hp:word 64)live kinds:Yj6(w2n hp)live kinds ->YSQ s live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) ->YSQ e live kinds.
Proof.
intros Blocks(Cache&Edges)W;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall n o,live n ->o+8<=Ydl(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m&Im&Eq);destruct(decide(n=m))as[->|Ne].
- pose proof(proj1 Blocks m Im);pose proof(YoT(kinds m));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- exact(Ydl6 hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(YoT(kinds m));lia)Eq). }
split.
- intros n In;destruct(Cache n In)as(Al&Dom&Len);split;[exact Al|split;[exact Dom|]].
rewrite Keep by(first[exact In|pose proof(YoT(kinds n));lia|lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite Keep by(first[exact In|rewrite K;cbn[Ydl];lia|lia]);exact E.
+intros j J;unfold Ynf,slot_address;rewrite Keep by(first[exact In|rewrite K;cbn[Ydl];lia|lia]);exact(E j J).
Qed.
Lemma YdlS {F}(s t:state 64 F)top frames mode live kinds hi:Ydl5 s top frames mode live kinds hi ->
memory t=memory s ->(mode=0 ->forall r,Ya t(strlit "result")r ->Ya s(strlit "result")r) ->
Ydl5 t top frames mode live kinds hi.
Proof.
intros(X&R&D&Res)Mem H;unfold Ydl5,YSQ,YdR3,Ynf in*;rewrite Mem.
split;[exact X|split;[exact R|split;[exact D|]]].
intros Z r Rt;exact(Res Z r(H Z r Rt)).
Qed.
End QalP.

Module QalQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q8i QZ QRm Q0X Q3g QyM.
Open Scope N_scope.
 
Lemma YdlT(key len:word 64)lo a:lo mod 8=0 ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->
YKO key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i&I& ->).
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite Yq by lia.
pose proof(N.div_mod lo 8 ltac:(discriminate)).
assert(lo/8<=(w2n key+i)/8)by(apply N.Div0.div_le_mono;lia).
nia.
Qed.
Lemma YdlU {F}(s t:state 64 F)(hp:word 64)lo(live:word 64->Prop)(kinds ks:word 64->trie_block_kind):
Ywa s lo live kinds ->Yj6(w2n hp)live kinds ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,live n ->ks n=kinds n) ->
forall n,live n ->Yug(ks n) ->forall key len,memory t(n+n2w 32)%w=Word key ->memory t(n+n2w 40)%w=Word len ->
forall a,YKO key(w2n len)a ->lo<=w2n a.
Proof.
intros Above Blocks Old Same n In Pb key len K L.
rewrite Same in Pb by exact In.
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HpL.
assert(Big:56<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
assert(O32:w2n(n+n2w 32)%w=w2n n+32)by(apply Yq;lia).
assert(O40:w2n(n+n2w 40)%w=w2n n+40)by(apply Yq;lia).
rewrite Old in K by lia;rewrite Old in L by lia.
exact(Above n In Pb key len K L).
Qed.
Fixpoint record_above {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(lo:N):Prop:=
match frames with[]=>True|f::rest=>
(f=ExtensionFrame ->forall key len,memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
forall a,YKO key(w2n len)a ->lo<=w2n a) /\
record_above s(theWord(memory s top))rest lo end.
Lemma YdlV {F}(s t:state 64 F)lo top frames bound:
witness_chain(memory s)lo scratchEnd top frames ->record_above s top frames bound ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_above t top frames bound.
Proof.
revert top lo;induction frames as[|f rest IH];intros top lo Ch RA Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail);destruct RA as(Head&RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_above];split.
- intros E key len K L;rewrite KO in K,L by lia;exact(Head E key len K L).
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.


Lemma YdlW {F}(s:state 64 F)b1 b2(live:word 64->Prop)kinds:b1<=b2 ->Ywa s b2 live kinds ->Ywa s b1 live kinds.
Proof. intros Le Ab n In Pb key len K L a A;pose proof(Ab n In Pb key len K L a A);lia. Qed.
End QalQ.

Module QalR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7v Q8i QfR Qav Qae QaWM QaWf Qa0w Q4Z Qaw QZ Q1b QT QU QQ QyM Qo4 QaL1 QaVI QaO Qws Qa0 QaD Qbf QY Qad Qa75 QN QcX.
Import Parameters.
Import Q7v Qa1E QaWc QaWL QaWd QaWK QaWJ QZ QQ Qws QU Qaw QaZ QaWg QaWh QalF Qal2 QalG QaSf QalL QSB QCz Q3g QalJ QAH Qa7B QKJ QalM QBy QjO Qzv QVv QaWl Qa0z Qjr QalO QalP QalN QalQ QRm Q0X.
Open Scope N_scope.
Local Opaque evaluate.
 
Fixpoint record_paths {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(floor:N)(live:word 64->Prop)kinds:Prop:=
match frames with[]=>True|f::rest=>
(f=ExtensionFrame ->exists key len,memory s(top+n2w 64)%w=panSem.Word key/\memory s(top+n2w 72)%w=panSem.Word len/\
(len=n2w 0 \/Yx2 s key len floor) /\Yij(YKO key(w2n len))(YvT live kinds)) /\
record_paths s(theWord(memory s top))rest floor live kinds end.
Lemma YdlX {F}(s t:state 64 F)(hp next key len:word 64)live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(len=n2w 0 \/Yx2 s key len(w2n hp)) ->Yij(YKO key(w2n len))(YvT live kinds) ->
(len=n2w 0 \/Yx2 t key len(w2n next)) /\Yij(YKO key(w2n len))(YvT more ks).
Proof.
intros Al Grow D Be Old Fresh Same Sl Dj;pose proof(w2n_lt hp)as HL;split.
- destruct Sl as[Z|(Kf&Pre)];[now left|right].
split;[lia|].
apply(YdlF s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m&Im&Lo&Hi).
destruct(Fresh m Im)as[Om|Nm].
+apply(Dj x Cx);exists m;split;[exact Om|rewrite<-(Same m Om);lia].
+destruct Cx as(i&I& ->).
destruct Sl as[Z|(Kf&_)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite YdRE in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply Yq;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
Lemma YdlY {F}(s t:state 64 F)(hp next:word 64)lo top frames live kinds more ks:
witness_chain(memory s)lo scratchEnd top frames ->
record_paths s top frames(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames(w2n next)more ks.
Proof.
intros Ch RP Al Grow D Be Old Fresh Same Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail);destruct RP as(Head&RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key&len&P&L&Sl&Dj).
destruct(YdlX s t hp next key len live kinds more ks Al Grow D Be Old Fresh Same Sl Dj)as(Sl' &Dj').
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact Sl'|exact Dj']]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
 
Theorem YdlZ {F}(s t:state 64 F)hp fp sp top child lo hi kinds live key len:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s(strlit "result")child ->YgC live child ->
YnY s hp lo hi kinds live ->
memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
evaluate(YaG1,s)=(None,t) ->
memory t(hp+n2w 32)%w=panSem.Word key/\memory t(hp+n2w 40)%w=panSem.Word len.
Proof.
intros M Arena Order Top Child Live Forest K64 K72 Run.
destruct(Ya4 _ _ _ _ Run)as(u&Guard&Rest).
pose proof(YMt _ _ s u(proj1 M)Guard)as ->.
destruct(YdU _ _ _ _ _ _ Rest)as(ck&z&_&Tail& ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(Ya4 _ _ _ _ Tail)as(v&Check&Build).
pose proof(YMt _ _ start v(proj1 M)Check)as ->.
destruct(Yhk _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Call&Finish& ->).
assert(R:Ya start(strlit "result")child).
{ unfold start;exact(Yat s(strlit "ck")ck(strlit "result")child ltac:(discriminate)Child). }
assert(TS:Ya start YbJ top).
{ unfold start;exact(Yat s(strlit "ck")ck YbJ top ltac:(discriminate)Top). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment YbJ(n2w 64));panLang.Load One(increment YbJ(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment YbJ(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment YbJ(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(YXB start(increment YbJ(n2w 64))(top+n2w 64)%w _(Ybd start YbJ top(n2w 64)TS)P)as(nib& -> &Pn).
destruct(YXB start(increment YbJ(n2w 72))(top+n2w 72)%w _(Ybd start YbJ top(n2w 72)TS)Q)as(nl& -> &Qn).
change(memory s(top+n2w 64)%w=panSem.Word nib)in Pn;change(memory s(top+n2w 72)%w=panSem.Word nl)in Qn.
rewrite K64 in Pn;injection Pn as<-;rewrite K72 in Qn;injection Qn as<-.
cbn[eval option.OPTION_BIND]in A;rewrite R in A;injection A as<-.
change(lookup_code(code s) (strlit "node_new_ext")[ValWord key;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 M),YaFy in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock start))in Call.
assert(Nib:Ya callee(strlit "nib")key).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:Ya callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Ycp5 callee alloc hp fp sp key len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> &Room&Lim&_&Keep) &Allocated).
destruct(Yb7M callee alloc key len child(ValWord hp)(proj1 M)Nib Len Ch Call)
as(q&Eq&_&F32&F40&_).
injection Eq as<-.
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
assert(T:Ya entry YbJ top).
{ unfold entry,start,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(Ycp4 entry y(strlit "ex") (Yab hp(n2w 56))hp
top lo hi(Yht kinds hp extension_block)(fun n=>live n \/n=hp)Ex T(or_intror eq_refl)Allocated Finish)as(_&_&Bound).
pose proof(w2n_lt(Yab hp(n2w 56))).
change(memory y(hp+n2w 32)%w=panSem.Word key/\memory y(hp+n2w 40)%w=panSem.Word len).
split;rewrite Bound;
first[exact F32|exact F40|intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia].
Qed.
 
Theorem Ydla {F}(s t:state 64 F)(hp fp sp top child:word 64)lo hi rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s(strlit "result")child ->YgC live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
YnY s hp lo hi kinds live ->
Yvk s(w2n hp)live kinds ->record_paths s top(ExtensionFrame::rest)(w2n hp)live kinds ->
evaluate(YaG1,s)=(None,t) ->
let next:=Yab hp(n2w 56)in
let ks:=Yht kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
Yvk t(w2n next)more ks/\record_paths t(theWord(memory s top))rest(w2n next)more ks/\
(forall L,Ywa s L live kinds ->record_above s top(ExtensionFrame::rest)L ->
Ywa t L more ks/\record_above t(theWord(memory s top))rest L).
Proof.
intros M Arena Order Top Child Live Chain Forest Paths Recs Run next ks more.
pose proof Order as(HBase&_&_&_&_&HAl&_).
destruct(YdlK s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New&Kept&_&_).
pose proof Chain as(_&Low&High&_&saved&Link&Tail).
destruct(YaHj s t hp fp sp top saved M Arena Order Top Link Low Run)as(_&Above).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
destruct Recs as(Head&RecRest);destruct(Head eq_refl)as(key&len&K64&K72&Sl&Dj).
destruct(YdlZ s t hp fp sp top child lo hi kinds live key len
M Arena Order Top Child Live Forest K64 K72 Run)as(N32&N40).
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,Yht;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[Ydl]in Fit;lia. }
assert(Rise:w2n hp<=w2n next)by(pose proof(proj1(proj1 New)hp(or_intror eq_refl));unfold next;lia).
assert(Fresh:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
split;[|split].
- intros n[In| ->]Pb.
+exact(YdlH s t hp next live kinds more ks Paths(proj1 Forest)HAl Rise Dom Endian Kept Fresh OldKinds n In Pb).
+destruct(YdlX s t hp next key len live kinds more ks HAl Rise Dom Endian Kept Fresh OldKinds Sl Dj)as(Sl' &Dj').
exists key,len;split;[exact N32|split;[exact N40|split;[exact Sl'|exact Dj']]].
- rewrite Link;cbn[theWord];rewrite Link in RecRest;cbn[theWord]in RecRest.
apply(YdlY s t hp next(w2n top+88)saved rest live kinds more ks Tail RecRest HAl Rise Dom Endian Kept Fresh OldKinds).
intros a A _ _ _;apply Above;lia.
- intros L Ab RA;destruct RA as(RH&RR);split.
+intros n[In| ->]Pb kx lx Kx Lx ax Ax.
*exact(YdlU s t hp L live kinds ks Ab(proj1 Forest)Kept OldKinds n In Pb kx lx Kx Lx ax Ax).
*rewrite N32 in Kx;injection Kx as<-;rewrite N40 in Lx;injection Lx as<-;exact(RH eq_refl key len K64 K72 ax Ax).
+rewrite Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
exact(YdlV s t(w2n top+88)saved rest L Tail RR(fun a A _ _ _=>ltac:(apply Above;lia))).
Qed.
 
Lemma Ydlb {F}(s t:state 64 F)(key len:word 64)floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->YvT live kinds a \/floor<=w2n a) ->
(len=n2w 0 \/Yx2 s key len floor) ->Yij(YKO key(w2n len))(YvT live kinds) ->
len=n2w 0 \/Yx2 t key len floor.
Proof.
intros Cap D Be W[Z|(Fit&Bytes)]Dj;[now left|right].
set(writes:=fun a=>memory t a<>memory s a).
assert(Within:YvJ writes(memory s)(memory t)).
{ intros a Na;destruct(decide(memory t a=memory s a))as[E|E];[exact E|exfalso;exact(Na E)]. }
assert(Sep:Yij(YKO key(w2n len))writes).
{ intros a C Wa;destruct(W a Wa)as[L|Hi];[exact(Dj a C L)|pose proof(YcF0 key len floor a Fit Cap C);lia]. }
pose proof(Y2Y(YcEy(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Within Sep Bytes)as Framed.
split;[exact Fit|].
intros i In;destruct(Framed i In)as(w&Word&Small);exists w;split;[unfold Yhn;rewrite D,Be;exact Word|exact Small].
Qed.
Lemma Ydlc {F}(s t:state 64 F)floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->YvT live kinds a \/floor<=w2n a) ->
(forall n,live n ->Yug(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
Yvk s floor live kinds ->Yvk t floor live kinds.
Proof.
intros Cap D Be W H Sep n In Pb;destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj);destruct(H n In Pb)as(H32&H40).
exists key,len;rewrite H32,H40;split;[exact P|split;[exact L|split;[exact(Ydlb s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
Qed.
Lemma Ydld {F}(s t:state 64 F)lo top frames floor live kinds:
witness_chain(memory s)lo scratchEnd top frames ->floor<dimword 64 ->
record_paths s top frames floor live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->YvT live kinds a \/floor<=w2n a) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames floor live kinds.
Proof.
intros Ch Cap RP D Be W Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail);destruct RP as(Head&RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key&len&P&L&Sl&Dj).
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact(Ydlb s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
 
Lemma Ydle {F}(s e:state 64 F)(hp:word 64)live kinds:Yj6(w2n hp)live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) ->
(forall a,memory e a<>memory s a ->YvT live kinds a \/w2n hp<=w2n a) /\
(forall n,live n ->Yug(kinds n) ->memory e(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory e(n+n2w 40)%w=memory s(n+n2w 40)%w).
Proof.
intros Blocks W;pose proof(w2n_lt hp)as HpL;split.
- intros a Ch;destruct(W a Ch)as(m&Im& ->);left;exists m;split;[exact Im|].
pose proof(proj1 Blocks m Im);pose proof(YoT(kinds m));rewrite Yq by lia;lia.
- assert(Keep:forall n o,live n ->o+8<=Ydl(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m&Im&Eq);destruct(decide(n=m))as[->|Ne].
+pose proof(proj1 Blocks m Im);pose proof(YoT(kinds m));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+exact(Ydl6 hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(YoT(kinds m));lia)Eq). }
intros n In Pb;assert(R:48<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Keep;first[exact In|lia].
Qed.
Local Lemma Ydlf m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ&_);cbn in A;contradiction.
- destruct A as(NZ&_);cbn in B;contradiction.
- destruct A as(_&_&_&Ff&prev&L&Ta);destruct B as(_&_&_&Fg&prev' &L' &Tb).
rewrite L in L';injection L' as<-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_&T2&_);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_&T2&_);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii&_&Ci);destruct Fg as(Ij&_&Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
 
Theorem Ydlg {F}(s t:state 64 F)(hp fp sp top child:word 64)lo hi slot rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s Ygv(n2w 0) ->Ya s(strlit "result")child ->YgC live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
YnY s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays(memory s)top(BranchFrame slot::rest)kinds live ->
hi<=w2n hp ->
Yvk s(w2n hp)live kinds ->record_paths s top(BranchFrame slot::rest)(w2n hp)live kinds ->
evaluate(YaFR,s)=(None,t) ->
Yvk t(w2n hp)live kinds/\
(forall L,Ywa s L live kinds ->Ywa t L live kinds) /\
(forall parent frames,Ya t YbJ parent ->witness_chain(memory t)(w2n sp)scratchEnd parent frames ->
record_paths t parent frames(w2n hp)live kinds/\
forall L,record_above s top(BranchFrame slot::rest)L ->record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Hi Paths RecP Run.
pose proof Record as(ds&saved&Extent&Desc& (branch&Branch&Kind&Br) &Link&Older).
pose proof Desc as(Ds&_).
pose proof Sep as(ds' &saved' &D&L&Ranges&OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_&Low&High&Fields&_).
pose proof Fields as(Index&_).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_&Heap&Fp&Sp&_);lia).
pose proof(w2n_lt hp)as HpL.
destruct(YdlO s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(lia)
Branch Kind Live Low ltac:(lia)Forest Run)as(_&Parent&Keep&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
pose proof(proj1(proj1 Forest)branch Branch)as BFit;rewrite Kind in BFit;cbn[Ydl]in BFit.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply Yq;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)
by(intros o O;apply Yq;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Sl:w2n(slot_address branch slot)=w2n branch+32+slot*8)by(unfold slot_address;rewrite Bo by lia;lia).
assert(Ex:forall a,memory t a<>memory s a ->YvT live kinds a \/w2n hp<=w2n a).
{ intros a Ch;destruct(N.lt_ge_cases(w2n a)(w2n hp))as[Lt|Ge];[|now right].
destruct(decide(a=slot_address branch slot))as[->|Ns].
- left;exists branch;split;[exact Branch|rewrite Kind,Sl;cbn[Ydl];lia].
- destruct(classical_dec(exists off,YcpJ off/\a=(branch+n2w off)%w))as[(off&Off& ->)|Out].
+left;exists branch;split;[exact Branch|].
rewrite Kind;cbn[Ydl];rewrite Bo by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+exfalso;apply Ch,Keep;[left;exact Lt|intros off Off E;apply Out;exists off;auto|exact Ns| |];
intros ->;rewrite To in Lt by lia;lia. }
assert(Other:forall n o,live n ->n<>branch ->o+8<=Ydl(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1(proj1 Forest)n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
apply Keep;[left;lia| |exact(Ydl6 hp n branch live kinds o(32+slot*8)(proj1 Forest)In Branch Ne Fit ltac:(rewrite Kind;cbn[Ydl];lia))| |].
- intros off Off;apply(Ydl6 hp n branch live kinds o off(proj1 Forest)In Branch Ne Fit).
rewrite Kind;cbn[Ydl];destruct Off as[->|[->|[->| ->]]];lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia. }
assert(Hd:forall n,live n ->Yug(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w).
{ intros n In Pb;assert(Ne:n<>branch)by(intros ->;rewrite Kind in Pb;destruct Pb as[E|E];discriminate E).
assert(R:48<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Other;first[exact In|exact Ne|lia]. }
split;[exact(Ydlc s t(w2n hp)live kinds HpL Dom Endian Ex Hd Paths)|].
split;[intros L Ab n In Pb kx lx Kx Lx ax Ax;rewrite(proj1(Hd n In Pb))in Kx;rewrite(proj2(Hd n In Pb))in Lx;exact(Ab n In Pb kx lx Kx Lx ax Ax)|].
assert(KeepR:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
assert(RT:record_paths t top(BranchFrame slot::rest)(w2n hp)live kinds).
{ apply(Ydld s t(w2n sp)top(BranchFrame slot::rest)(w2n hp)live kinds Chain HpL RecP Dom Endian Ex).
intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
destruct RT as(_&RT).
assert(LinkT:memory t top=panSem.Word saved).
{ rewrite Keep;[exact Link|right;exact Low| |intros E;apply(f_equal w2n)in E;rewrite Sl in E;lia| |];
[intros off Off E;apply(f_equal w2n)in E;rewrite Bo in E by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia|
intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia..]. }
rewrite LinkT in RT;cbn[theWord]in RT.
assert(RAT:forall L,record_above s top(BranchFrame slot::rest)L ->record_above t saved rest L).
{ intros L RA;destruct(YdlV s t(w2n sp)top _ L Chain RA KeepR)as(_&R2);rewrite LinkT in R2;exact R2. }
destruct(YaFq s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent0&frames0&mode&P&_&_&Current&_&Cases).
pose proof(Parent saved Link)as Saved.
intros parent frames Pt Ct.
assert(PE:parent=parent0)by(unfold Ya in Pt,P;rewrite P in Pt;injection Pt as E;exact(eq_sym E)).
subst parent;rewrite(Ydlf _ _ _ _ _ _ _ Ct Current).
assert(PS:parent0=(if slot<? 15 then top else saved)).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
destruct Cases as[(Small&_& -> & ->)|(Last&_& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in PS;subst parent0.
split;[cbn[record_paths];split;[intro E;discriminate E|rewrite LinkT;exact RT]|].
intros L RA;cbn[record_above];split;[intro E;discriminate E|rewrite LinkT;exact(RAT L RA)].
- assert(LtFalse:(slot<? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in PS;subst parent0;exact(conj RT RAT).
Qed.
End QalR.

Module QalS.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QOm QUh.

Import QaZ QaB QaKx Qal3 Qal4 QBy QalG QaSf QaSj QyM QHp QDb QjG Qae Qws Qoc QaU3 Qad Qfo.
 
Lemma Ydlh(hp n:word 64)live kinds(os:list N)(m m':Yyy):
Yj6(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=Ydl(kinds n)) ->
(forall a,m' a<>m a ->exists o,List.In o os/\a=(n+n2w o)%w) ->
forall k o,live k ->o+8<=Ydl(kinds k) ->(k<>n \/~List.In o os) ->m'(k+n2w o)%w=m(k+n2w o)%w.
Proof.
intros Blocks In Os W k o Ik Fit Out.
destruct(decide(m'(k+n2w o)%w=m(k+n2w o)%w))as[E|Ch];[exact E|exfalso].
destruct(W _ Ch)as(o' &I' &Eq).
pose proof(Os o' I')as F';pose proof(w2n_lt hp);pose proof(proj1 Blocks n In);pose proof(proj1 Blocks k Ik).
destruct(decide(k=n))as[->|Ne].
- apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia.
destruct Out as[Ne|No];[exact(Ne eq_refl)|apply No;replace o with o' by lia;exact I'].
- exact(Ydl6 hp k n live kinds o o' Blocks Ik In Ne Fit F' Eq).
Qed.
 
Lemma Ydli kinds live a:YcHv kinds live a ->
exists k o,live k/\a=(k+n2w o)%w/\o+8<=Ydl(kinds k) /\(o=0 \/(kinds k=extension_block/\o=48) \/(kinds k=branch_block/\32<=o)).
Proof.
intros(k&Ik&Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(YoT(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Ydl];lia|right;left;auto]]].
+destruct Edge as(i&Ii& ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Ydl];lia|right;right;split;[reflexivity|lia]]]].
Qed.
 
Theorem Ydlj h hp kinds live n(m m':Yyy):
Yj6(w2n hp)live kinds ->live n ->holds(YMZ h hp kinds live)m ->
(forall a,m' a=if decide(List.In a[(n+n2w 8)%w;(n+n2w 16)%w;(n+n2w 24)%w])then panSem.Word(n2w 0)else m a) ->
holds(YMZ h hp kinds live)m'.
Proof.
intros Blocks In((G&V&C&E&B) &A)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[8;16;24] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Os:forall o,List.In o[8;16;24] ->o+8<=Ydl(kinds n))
by(intros o Io;pose proof(YoT(kinds n));destruct Io as[<-|[<-|[<-|[]]]];lia).
pose proof(Ydlh hp n live kinds[8;16;24]m m' Blocks In Os W)as Field.
assert(Kf:forall k o,live k ->o+8<=Ydl(kinds k) ->(o=0 \/32<=o) ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros k o Ik Fit O;apply Field;[exact Ik|exact Fit|right;intros[<-|[<-|[<-|[]]]];lia]. }
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(Ydli kinds live a Cell)as(k&o&Ik& -> &Fit&O).
apply Kf;[exact Ik|exact Fit|destruct O as[->|[(_& ->)|(_&O)]];lia].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(YceP _ _ _ Cell)as(k&off&Ik& -> &Fit&O).
apply Kf;[exact Ik|exact Fit|destruct O as[(_&O)|(_&O)];lia].
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
destruct(decide(k=n))as[->|Ne].
+rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];change(w2n(n2w 0:word 64))with 0;lia|].
exfalso;apply No;right;left;reflexivity.
+rewrite Field;[exact Len|exact Ik|pose proof(YoT(kinds k));lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+rewrite Kf;[exact Ek|exact Ik|try rewrite K;cbn[Ydl];lia|lia].
+intros i I;unfold Ynf,slot_address;rewrite Kf;[exact(Ek i I)|exact Ik|try rewrite K;cbn[Ydl];lia|lia].
- intros k off Ik Key;pose proof(Ych0 _ _ Key)as R.
assert(O:48<=off)by(destruct(kinds k);cbn in Key;try discriminate;injection Key as<-;lia).
rewrite !Kf by(first[exact Ik|lia]);exact(A k off Ik Key).
Qed.
 
Theorem Ydlk h hp kinds live n ptr len(m m':Yyy):
Yj6(w2n hp)live kinds ->live n ->kinds n=leaf_block ->holds(YMZ h hp kinds live)m ->
YzI hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 56)%w)then panSem.Word len else if decide(a=(n+n2w 48)%w)then panSem.Word ptr else m a) ->
holds(YMZ h hp kinds live)m'.
Proof.
intros Blocks In Kn((G&V&C&E&B) &A)(Rg&Apart)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48;56] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 56)%w))as[->|_];[exists 56;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 48)%w))as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48;56] ->o+8<=Ydl(kinds n))
by(intros o Io;rewrite Kn;cbn[Ydl];destruct Io as[<-|[<-|[]]];lia).
pose proof(Ydlh hp n live kinds[48;56]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn in NF;pose proof(w2n_lt hp)as HpL.
assert(N48:m'(n+n2w 48)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E56|_];[apply(f_equal w2n)in E56;rewrite !Yq in E56 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N56:m'(n+n2w(48+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(Ydli kinds live a Cell)as(k&o&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K&_)|(K&_)]];[cbn;lia|rewrite Kn in K;discriminate K|rewrite Kn in K;discriminate K].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1&D2&Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N48,N56;exact Rg.
+pose proof(Ych0 _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YoT(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;cbn;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros i I;unfold Ynf,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N48,N56;cbn[theWord];exact Apart.
+pose proof(Ych0 _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
 
Definition Ydll {F}(s:state 64 F)h ptr len hp out sec live kinds:=
Yo s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\
Ygs out<=w2n h/\(forall n,live n ->Ygs out<=w2n n) /\
(forall n,live n ->w2n n+Ydl(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
Yj6(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\
holds(YMZ h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec/\YzI hp h kinds live ptr len.


Lemma Ydlm {F}(s t:state 64 F)h ptr len hp out sec live kinds:
Ydll s h ptr len hp out sec live kinds ->globals t=globals s ->
holds(YMZ h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
Ydll t h ptr len hp out sec live kinds.
Proof.
intros(P&O&R&K&Kn&Ap&B&Fl&_&Sec&V)G Mem H8.
unfold Ydll,Yo in*;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem(conj Sec V)))))))))).
Qed.
 
Lemma Ydln(h hp n:word 64)kinds live o:
Yj6(w2n hp)live kinds ->live n ->(w2n n+Ydl(kinds n)<=w2n h \/w2n h+16<=w2n n) ->
w2n h+16<=w2n hp ->o+8<=Ydl(kinds n) ->(h+n2w 8)%w<>(n+n2w o)%w.
Proof.
intros Blocks In Ap Room Fit E;pose proof(proj1 Blocks n In);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
Qed.
 
Theorem Ydlo {F}(s t:state 64 F)h ptr len hp out sec live kinds n:
code s=Yi ->Ydll s h ptr len hp out sec live kinds ->live n ->Ya s(strlit "node")n ->
evaluate(YXq,s)=(None,t) ->Ydll t h ptr len hp out sec live kinds.
Proof.
intros C St In N Run;pose proof St as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
destruct(Ybi3 s t n C N Run)as(G&W).
apply(Ydlm s t h ptr len hp out sec live kinds St G).
- exact(Ydlj h hp kinds live n(memory s)(memory t)Blocks In Mem W).
- rewrite W;destruct(decide _)as[I|_];[exfalso|reflexivity].
pose proof(YoT(kinds n)).
destruct I as[E|[E|[E|[]]]];
[refine(Ydln h hp n kinds live 8 Blocks In(Ap n In)Room _(eq_sym E))|
refine(Ydln h hp n kinds live 16 Blocks In(Ap n In)Room _(eq_sym E))|
refine(Ydln h hp n kinds live 24 Blocks In(Ap n In)Room _(eq_sym E))];lia.
Qed.
 
Theorem Ydlp {F}(s t:state 64 F)h ptr len hp out sec live kinds n ret:
Ydll s h ptr len hp out sec live kinds ->live n ->kinds n=leaf_block ->
Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(YcHz,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n/\Ydll t h ptr len hp out sec live kinds/\Ydk2 t h n.
Proof.
intros St In K N P L E;pose proof St as(Ptr&Hash&Room&Low&Above&Ap&Blocks&Fl&Mem&Sec&V).
unfold YcHz in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(YlZ v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
assert(Mv:holds(YMZ h hp kinds live)(memory v)).
{ apply(Ydlk h hp kinds live n ptr len(memory s)(memory v)Blocks In K Mem V).
intros a;rewrite S2,S1;reflexivity. }
assert(H8:memory v(h+n2w 8)%w=memory s(h+n2w 8)%w).
{ pose proof(proj1 Blocks n In)as NF;rewrite K in NF;cbn[Ydl]in NF.
rewrite S2,S1;destruct(decide _)as[E56|_];[exfalso;exact(Ydln h hp n kinds live 56 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[Ydl];lia)E56)|].
destruct(decide _)as[E48|_];[exfalso;exact(Ydln h hp n kinds live 48 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[Ydl];lia)E48)|reflexivity]. }
assert(Sv:Ydll v h ptr len hp out sec live kinds)
by exact(Ydlm s v h ptr len hp out sec live kinds St(eq_trans G2 G1)Mv H8).
split;[reflexivity|split;[exact Sv|]].
pose proof Sv as(Ptr' &Hash' &_&_&_&_&_&_&Mem' &Sec' &_).
exists hp,out,sec,live,kinds;exact(conj Ptr'(conj Hash'(conj Room(conj Low(conj Above(conj Ap(conj Blocks(conj Fl(conj Mem'(conj Sec'(or_intror In))))))))))).
Qed.
End QalS.

Module QalT.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QOm QUh.

Import QaZ QaB QaKx Qal3 Qal4 QBy QalG QaSf QaSj QyM QHp QDb QjG Qae Qws Qoc QaU3 Qad Qfo QalS QfD.
 
Lemma Ydlq(hp hp' h:word 64)kinds ks live more p l:
YzI hp h kinds live p l ->w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
YzI hp' h ks more p l.
Proof.
intros((Ln&Rg) &Ap)G Fresh Same;split;[split;[exact Ln|]|exact Ap].
intros Pos;destruct(Rg Pos)as(D&Sp&En&Dj);split;[exact D|split;[exact Sp|split;[lia|]]].
intros n Mn;destruct(Fresh n Mn)as[In|Up];[rewrite(Same n In);exact(Dj n In)|left;lia].
Qed.
Lemma Ydlr h hp kinds live m n off:
holds(YMZ h hp kinds live)m ->live n ->YSw(kinds n)=Some off ->
YzI hp h kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w)).
Proof.
intros((_&V&_) &A)In Key;destruct(V n off In Key)as(_&_&Rg);split;[exact Rg|exact(A n off In Key)].
Qed.
Lemma Ydls kinds live a:YcHv kinds live a ->
exists k o,live k/\a=(k+n2w o)%w/\o+8<=Ydl(kinds k) /\
(o=0 \/(kinds k=extension_block/\o=48) \/(kinds k=branch_block/\exists i,i<16/\o=32+i*8)).
Proof.
intros(k&Ik&Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(YoT(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Ydl];lia|right;left;auto]]].
+destruct Edge as(i&Ii& ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Ydl];lia|right;right;split;[reflexivity|exists i;auto]]]].
Qed.
 
Theorem Ydlt h hp kinds live n ptr len(m m':Yyy):
Yj6(w2n hp)live kinds ->live n ->kinds n=branch_block ->holds(YMZ h hp kinds live)m ->
YzI hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 168)%w)then panSem.Word len else if decide(a=(n+n2w 160)%w)then panSem.Word ptr else m a) ->
holds(YMZ h hp kinds live)m'.
Proof.
intros Blocks In Kn((G&V&C&E&B) &A)(Rg&Apart)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[160;168] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 168)%w))as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 160)%w))as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[160;168] ->o+8<=Ydl(kinds n))
by(intros o Io;rewrite Kn;cbn[Ydl];destruct Io as[<-|[<-|[]]];lia).
pose proof(Ydlh hp n live kinds[160;168]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp)as HpL.
assert(N160:m'(n+n2w 160)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E1|_];[apply(f_equal w2n)in E1;rewrite !Yq in E1 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N168:m'(n+n2w(160+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(Ydls kinds live a Cell)as(k&o&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K&_)|(K&i&Ii& ->)]];[cbn;lia|rewrite Kn in K;discriminate K|intros[E1|[E1|[]]];lia].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1&D2&Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N160,N168;exact Rg.
+pose proof(Ych0 _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YoT(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
+intros i I;unfold Ynf,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[Ydl];lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N160,N168;cbn[theWord];exact Apart.
+pose proof(Ych0 _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
 
Theorem Ydlu h hp kinds live n i c(m m':Yyy):
Yj6(w2n hp)live kinds ->live n ->kinds n=branch_block ->i<16 ->YgC live c ->c<>n ->
holds(YMZ h hp kinds live)m ->
(forall a,m' a=if decide(a=slot_address n i)then panSem.Word c else m a) ->
holds(YMZ h hp kinds live)m'.
Proof.
intros Blocks In Kn I Child Ne((G&V&C&E&B) &A)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[32+i*8] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[32+i*8] ->o+8<=Ydl(kinds n))
by(intros o Io;rewrite Kn;cbn[Ydl];destruct Io as[<-|[]];lia).
pose proof(Ydlh hp n live kinds[32+i*8]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>32+i*8 ->~List.In o[32+i*8])by(intros o O[E'|[]];lia).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag&Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(YoT(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[YHq]in Ed|-*;try exact Ed.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
+intros j J;destruct(decide(k=n))as[->|Nk].
*destruct(decide(j=i))as[->|Nj].
-- unfold Ynf;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Child|exfalso;apply No;reflexivity].
-- unfold Ynf,slot_address;rewrite Field;[exact(Ed j J)|exact In|rewrite Kn;cbn[Ydl];lia|right;apply Out;lia].
*unfold Ynf,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(YceP _ _ _ Cell)as(k&off&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K&_)|(_&O)];[rewrite Kn in K;discriminate K|lia]|now left]].
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YoT(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
+intros j J;destruct(decide(k=n))as[->|Nk].
*destruct(decide(j=i))as[->|Nj].
-- unfold Ynf;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Ne|exfalso;apply No;reflexivity].
-- unfold Ynf,slot_address;rewrite Field;[exact(Ek j J)|exact In|rewrite Kn;cbn[Ydl];lia|right;apply Out;lia].
*unfold Ynf,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
- intros k off Ik Key;pose proof(Ych0 _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;cbn in Key;injection Key as<-;lia|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
End QalT.

Module QalU.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qck QaT QcP QaM Qi0 Qao QqC QHd QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qws QZ QaS QEQ QdE Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn.

Import Q0r Q1b Q0W QUo Q0H Qaw QaL1 Qa3 Qrh.

Import QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QaKs.

Import QaKt QaAE QaZ QaB QaN QUh Qa6S Qay Qam QaKv QYm QaKy Q0c QaKx QyM.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import QaKy QUh QBy Qaeu Qoc Qws QaSf QfD QaSj QaKx QBC QfE Qad QaO Qal3 QaKH Qcv Qdy Qal2 QB7 Qaw QaWD Qbi.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import alignment.
Import Qal4 Qal3 QalS QalT Qaw Qal2 QfD QyM QaWD QaKH Qdt QaKN QUo QaSf QBy Qoc Qws Qad QalG QaSj QaU3.
 
Definition Ymg {F}(s:state 64 F)h hp out sec live kinds:=
Yo s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\
Ygs out<=w2n h/\(forall n,live n ->Ygs out<=w2n n) /\
(forall n,live n ->w2n n+Ydl(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
Yj6(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\
holds(YMZ h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec.
Lemma Ydlv {F}(s:state 64 F)h ptr len hp out sec live kinds:
Ydll s h ptr len hp out sec live kinds<->Ymg s h hp out sec live kinds/\YzI hp h kinds live ptr len.
Proof.
split.
- intros(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11);exact(conj(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 A10)))))))))A11).
- intros((A1&A2&A3&A4&A5&A6&A7&A8&A9&A10) &A11);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10 A11)))))))))).
Qed.
 
Theorem Ydlw {F}(s t:state 64 F)h hp out sec live kinds size value k:
Ymg s h hp out sec live kinds ->Y01 s t hp size value ->
Ydl k<=size ->sourceBase<=w2n hp ->aligned 3 hp ->
memory t hp=panSem.Word(YnW k) ->YHq(fun x=>live x \/x=hp)k(memory t)hp ->
w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd ->
match k with extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->Ynf(memory t)hp i<>hp|_=>True end ->
(forall off,YSw k=Some off ->YzI hp h kinds live(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))) ->
Ymg t h(Yab hp(n2w size))out sec(fun x=>live x \/x=hp)(Yht kinds hp k).
Proof.
intros(Ptr&Hash&Room&Low&Above&Ap&Blocks&Fl&Mem&Sec)(-> &Size&Limit&G&Outside)Kb HBase HAl Tag Ed Cache Edge Val.
set(next:=Yab hp(n2w size))in*;set(more:=fun x=>live x \/x=hp);set(ks:=Yht kinds hp k).
pose proof Mem as((Graph&Values&Caches&Edges&Bnd) &HApart).
pose proof(w2n_lt hp)as HpL;pose proof(w2n_lt next)as NL.
change(w2n Yz)with 2952790016 in Limit.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Outside;left;lia).
assert(Field:forall n o,live n ->o+8<=Ydl(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit;pose proof(Bnd n In);apply Old;rewrite Yq by lia;lia. }
assert(Fresh:~live hp)by(intro I;pose proof(Bnd hp I);pose proof(YoT(kinds hp));lia).
assert(KOld:forall n,live n ->ks n=kinds n)
by(intros n In;unfold ks,Yht;destruct(decide(n=hp))as[->|_];[contradiction|reflexivity]).
assert(KNew:ks hp=k)by(unfold ks,Yht;destruct(decide _);congruence).
assert(Grow:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
assert(OldValue:forall n off,live n ->YSw(kinds n)=Some off ->
YzI next h ks more(theWord(memory t(n+n2w off)%w))(theWord(memory t(n+n2w(off+8))%w))).
{ intros n off In Key;pose proof(Ych0 _ _ Key)as R.
rewrite !Field by(first[exact In|lia]).
exact(Ydlq hp next h kinds ks live more _ _(Ydlr h hp kinds live(memory s)n off Mem In Key)ltac:(lia)Grow KOld). }
assert(NewValue:forall off,YSw k=Some off ->
YzI next h ks more(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))).
{ intros off Key;exact(Ydlq hp next h kinds ks live more _ _(Val off Key)ltac:(lia)Grow KOld). }
unfold Ymg,Yo;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[lia|split;[exact Low|]]]].
split;[intros n[In| ->];[exact(Above n In)|lia]|].
split;[intros n[In| ->];[rewrite KOld by exact In;exact(Ap n In)|right;lia]|].
split;[exact(YcHu live kinds hp(w2n next)k Blocks ltac:(lia))|].
split;[intros n[In| ->];[exact(Fl n In)|unfold Ygs in Low;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia]|].
split;[|rewrite Outside;[exact Sec|left;rewrite Yq by lia;lia]].
split;[split;[|split;[|split;[|split]]]|].
- intros n[In| ->].
+rewrite KOld by exact In;destruct(Graph n In)as(Tg&Eo).
assert(T0:memory t n=memory s n)by(pose proof(Field n 0 In ltac:(pose proof(YoT(kinds n));lia))as X;rewrite(proj1 WORD_ADD_0 n)in X;exact X).
rewrite T0;split;[exact Tg|].
destruct(kinds n)eqn:K;cbn[YHq]in Eo|-*;try exact Logic.I.
*rewrite Field;[|exact In|rewrite K;cbn[Ydl];lia].
destruct Eo as[Z|I];[now left|right;left;exact I].
*intros i I;unfold Ynf,slot_address;rewrite Field;[|exact In|rewrite K;cbn[Ydl];lia].
destruct(Eo i I)as[Z|J];[now left|right;left;exact J].
+rewrite KNew,Tag;cbn[theWord];split;[reflexivity|exact Ed].
- intros n off[In| ->]Key.
+rewrite KOld in Key by exact In;destruct(Values n off In Key)as(D1&D2&_).
pose proof(Ych0 _ _ Key)as R.
split;[exact D1|split;[exact D2|exact(proj1(OldValue n off In Key))]].
+rewrite KNew in Key;pose proof(Ych0 _ _ Key)as R.
assert(O8:off mod 8=0)by(destruct k;cbn in Key;try discriminate;injection Key as<-;reflexivity).
split;[apply Ydk3;[exact HBase|exact O8|change scratchStart with 2952790016;lia|exact HAl]|].
split;[apply Ydk3;[exact HBase|rewrite N.add_mod by discriminate;rewrite O8;reflexivity|change scratchStart with 2952790016;lia|exact HAl]|].
exact(proj1(NewValue off Key)).
- intros n[In| ->].
+destruct(Caches n In)as(Al&Dm&Ln);split;[exact Al|split;[exact Dm|rewrite Field by(first[exact In|pose proof(YoT(kinds n));lia]);exact Ln]].
+split;[exact HAl|split;[apply fresh_cache_domain;[exact HBase|change scratchStart with 2952790016;pose proof(YoT k);lia|exact HAl]|exact Cache]].
- intros n[In| ->].
+pose proof(Edges n In)as En;rewrite KOld by exact In;destruct(kinds n)eqn:K;try exact En.
*rewrite Field by(first[exact In|rewrite K;cbn[Ydl];lia]);exact En.
*intros i I;unfold Ynf,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[Ydl];lia]);exact(En i I).
+rewrite KNew;exact Edge.
- intros n[In| ->];[rewrite KOld by exact In;pose proof(Bnd n In);lia|rewrite KNew;lia].
- intros n off[In| ->]Key.
+rewrite KOld in Key by exact In;exact(proj2(OldValue n off In Key)).
+rewrite KNew in Key;exact(proj2(NewValue off Key)).
Qed.
 
Theorem Ydlx {F}(start s t:state 64 F)h hp out sec live kinds nib nlen vp vl ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->
Ymg s h hp out sec live kinds ->YzI hp h kinds live vp vl ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 64))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
Ymg t h(Yab hp(n2w 64))out sec(fun x=>live x \/x=hp)(Yht kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn E;destruct(YTn start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_);unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:YCa(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(YaAQ s t hp ret C Ptr HLim Sc E)as Fresh.
destruct(YcnX s t hp nib nlen vp vl ret C Ptr Ni Nl Vp Vn E)as(Tag&P48&L56).
assert(Ms:mapped s)by(split;[exact C|rewrite(YbD _ _ _ _ At);exact(proj2 M)]).
destruct(YcDK s t hp nib nlen vp vl ret Ms Ptr HLim Ni Nl Vp Vn E)as(C16&_).
pose proof Fresh as(Ret&_&_&G&Outside).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(Ydlw s t h hp out sec live kinds 64 ret leaf_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag|exact Logic.I|rewrite C16;cbn;lia|exact Logic.I|].
intros off Key;cbn in Key;injection Key as<-;change(48+8)with 56;rewrite P48,L56;cbn[theWord];exact V.
Qed.
 
Theorem Ydly {F}(start s t:state 64 F)h hp out sec live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_branch)s ->
Ymg s h hp out sec live kinds ->
evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 176))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\(forall i,i<16 ->Ynf(memory t)hp i=n2w 0) /\
Ymg t h(Yab hp(n2w 176))out sec(fun x=>live x \/x=hp)(Yht kinds hp branch_block).
Proof.
intros M B At Pool E;destruct(YTn start s(Yh guestFn_node_new_branch)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_);unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as ->.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(YaGo s t hp ret C Ptr HLim HAl E)as Fresh.
destruct(YcDV s t hp ret C Ptr HLim HAl E)as(Tag&Zero).
pose proof Fresh as(Ret&_&_&G&Outside).
assert(Slots:forall i,i<16 ->Ynf(memory t)hp i=n2w 0).
{ intros i I;unfold Ynf,slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite Zero by lia;reflexivity. }
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|split;[exact Slots|]]]].
apply(Ydlw s t h hp out sec live kinds 176 ret branch_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |replace 16 with(8*2)by lia;rewrite Zero by lia;cbn;lia| |].
- intros i I;rewrite Slots by exact I;now left.
- intros i I;rewrite Slots by exact I;intro E1;exact(Nz(eq_sym E1)).
- intros off Key;cbn in Key;injection Key as<-.
replace 160 with(8*20)by lia;replace(8*20+8)with(8*21)by lia;rewrite !Zero by lia;cbn[theWord].
split;[split;[cbn;lia|intro P;discriminate P]|intro P;discriminate P].
Qed.
End QalU.

Module QalV.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO.
Import alignment.
Import Qal4 Qal3 QalS QalT QalU QBy QfD Qoc Qws Qad QaSf QalG Qa0.
Lemma Ydlz {F}(s t:state 64 F)h hp out sec live kinds:
Ymg s h hp out sec live kinds ->globals t=globals s ->
holds(YMZ h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
Ymg t h hp out sec live kinds.
Proof.
intros(P&O&R&K&Kn&Ap&B&Fl&_&Sec)G Mem H8.
unfold Ymg,Yo in*;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem Sec))))))))).
Qed.
Definition Ydm0 {F}(s:state 64 F)(h kb hp:word 64)live kinds k l v vl:=exists key len vp vn,
Ya s k key/\Ya s l len/\Ya s v vp/\Ya s vl vn/\YzI hp h kinds live vp vn/\
(len<>n2w 0 ->exists i,i<16/\w2n(byte_align key)<w2n kb/\eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
Lemma Ydm1 {F}(s t:state 64 F)(h kb hp hp':word 64)live kinds more ks k l v vl:
Ydm0 s h kb hp live kinds k l v vl ->
(forall name w,List.In name[k;l;v;vl] ->Ya s name w ->Ya t name w) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a<w2n kb ->memory t a=memory s a) ->
w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
Ydm0 t h kb hp' more ks k l v vl.
Proof.
intros(key&len&vp&vn&K&L&Vp&Vn&V&Key)Loc D Be Mem G Grow Same.
exists key,len,vp,vn;split;[apply Loc;[cbn;tauto|exact K]|split;[apply Loc;[cbn;tauto|exact L]|split;[apply Loc;[cbn;tauto|exact Vp]|split;[apply Loc;[cbn;tauto|exact Vn]|]]]].
split;[exact(Ydlq hp hp' h kinds ks live more vp vn V G Grow Same)|].
intros Z;destruct(Key Z)as(i&I&Lo&Byte);exists i;split;[exact I|split;[exact Lo|]].
rewrite(YcDN s t key D Be);[exact Byte|apply Mem;exact Lo].
Qed.
 
Theorem Ydm2 {F}(s t:state 64 F)h hp out sec live kinds node v vl vp vn:
Ymg s h hp out sec live kinds ->live node ->kinds node=branch_block ->YzI hp h kinds live vp vn ->
Ya s(strlit "br")node ->Ya s v vp ->Ya s vl vn ->
evaluate(YcDQ(strlit "br")v vl,s)=(None,t) ->
Ymg t h hp out sec live kinds/\locals t=locals s/\memaddrs t=memaddrs s/\be t=be s/\
(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros Pool In Kn V N Vp Vn Run;pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
unfold YcDQ in Run;destruct(Ya4 _ _ _ _ Run)as(u&W1&W2).
destruct(header_store s u(strlit "br")node 160(Var Local v)vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "br")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u vl vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u t(strlit "br")node 168(Var Local vl)vn Nu Vu W2)as(Lt&Gt&S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp).
assert(MemT:forall a,memory t a=if decide(a=(node+n2w 168)%w)then panSem.Word vn else if decide(a=(node+n2w 160)%w)then panSem.Word vp else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
split;[|split;[rewrite Lt,Lu;reflexivity|split;[exact D|split;[exact Be|]]]].
- apply(Ydlz s t h hp out sec live kinds Pool(eq_trans Gt Gu)).
+exact(Ydlt h hp kinds live node vp vn(memory s)(memory t)Blocks In Kn Mem V MemT).
+rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(Ydln h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Ydl];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(Ydln h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Ydl];lia)E)|reflexivity].
- intros a A;rewrite MemT;destruct(decide _)as[->|_];[rewrite Yq in A by lia;lia|].
destruct(decide _)as[->|_];[rewrite Yq in A by lia;lia|reflexivity].
Qed.
 
Theorem Ydm3 {F}(start s t:state 64 F)h hp out sec live kinds node lf k l v vl key len vp vn i:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDP lf k l v vl)s ->
Ymg s h hp out sec live kinds ->live node ->kinds node=branch_block ->YzI hp h kinds live vp vn ->
Ya s(strlit "br")node ->Ya s k key ->Ya s l len ->Ya s v vp ->Ya s vl vn ->
lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->
eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->
evaluate(YcDP lf k l v vl,s)=(None,t) ->
Ymg t h(Yab hp(n2w 64))out sec(fun x=>live x \/x=hp)(Yht kinds hp leaf_block) /\
locals t=locals s/\memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Run.
pose proof(YHU _ _ _ _ _ _ _ Run)as Ck.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&BeR&_).
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&ret&z&u&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")(YcDO k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[YcDO extra.OPT_MMAP eval]in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp)as HpL.
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
assert(Hc:Ya callee(strlit "nib")(key+n2w 1)%w/\Ya callee(strlit "nlen")(len-n2w 1)%w/\
Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
destruct(Ydlx start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> &G&Below&Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:Ya entry(strlit "br")node)by(unfold entry;apply Yat;[congruence|exact Br]).
assert(Kk:Ya entry k key)by(unfold entry;apply Yat;[congruence|exact K]).
assert(Leaf:Ya entry lf hp)by apply YaS.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(YcDN s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(YcDM entry _ _ node key i Nb Kk KeyByte)as Addr.
destruct(YbH _ _ _(Var Local lf)_ _ Addr Leaf Write)as(_&Cell&Away).
destruct(Ybj _ _ _ _ Write)as(Loc&Gl).
set(next:=Yab hp(n2w 64))in*;set(more:=fun x=>live x \/x=hp);set(ks:=Yht kinds hp leaf_block).
assert(KsN:ks node=branch_block).
{ unfold ks,Yht;destruct(decide(node=hp))as[->|_];[lia|exact Kn]. }
assert(Sl:w2n(slot_address node i)=w2n node+32+i*8)by(unfold slot_address;rewrite Yq by lia;lia).
pose proof Pool' as(_&_&Room' &_&_&Ap' &Blocks' &_&Mem' &_).
assert(MemU:holds(YMZ h next ks more)(memory u)).
{ apply(Ydlu h next ks more node i hp(memory entry)(memory u)Blocks'(or_introl In)KsN I(or_intror(or_intror eq_refl)));
[intro E;subst node;lia|exact Mem'|].
intros a;destruct(decide _)as[->|Ne];[exact Cell|exact(Away a Ne)]. }
assert(PoolU:Ymg u h next out sec more ks).
{ apply(Ydlz entry u h next out sec more ks Pool' Gl MemU).
apply Away;unfold slot_address;intro E;apply(Ydln h next node ks more(32+i*8)Blocks'(or_introl In)(Ap' node(or_introl In))Room');
[rewrite KsN;cbn[Ydl];lia|exact E]. }
split;[exact PoolU|split;[|split;[exact DomR|split;[exact BeR|]]]].
- unfold YcQ;cbn[locals set_locals];rewrite Loc;unfold entry;cbn[set_var set_locals locals];apply YbUJ.
- intros a A;change(memory u a=memory s a);rewrite Away;[apply Below;lia|intro E;rewrite E,Sl in A;lia].
Qed.
 


 
End QalV.

Module QalW.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaL2 QaLO Qag.
Import alignment.
Import Qa7B Qal4 Qal3 QalS QalT QalU QalV QBy QfD Qoc Qws Qad QaSf QalG Qa0 Qaw QUo Qa7U QaLP Qa6 Qa6t QaZ QaK Qfo QaLQ QaKO Qdu Qab.
 
Theorem Ydm4 {F} (s t:state 64 F)nib len child out:
code s=Yi ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q/\memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 16)%w=panSem.Word(n2w 0) /\
memory t(q+n2w 32)%w=panSem.Word nib/\memory t(q+n2w 40)%w=panSem.Word len/\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&ptr&u&v& [= <-] &L&Init&Fields& ->).
unfold lookup_code in L;rewrite Code,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st)in Init end.
destruct(YdT callee u(n2w 56)ptr Code ltac:(unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity)Init)as(q&_&_&_& -> &_).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u))in Fields.
assert(T:store_trace entry q(ValWord q) (Yb7K nib len child) (YaAO guestFn_node_new_ext)).
{ apply Yb7L;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct(YaAU _ _ _ _ _ _ _ _ eq_refl T Fields)as(Val&_&Mem).
exists q;split;[exact Val|];cbn[YcQ set_locals memory].
assert(Fit:List.Forall(fun x:N*word 64=>fst x<dimword 64) (Yb7K nib len child))by repeat constructor.
repeat split.
all:rewrite(Mem _),YTz;[reflexivity|reflexivity|exact Fit].
Qed.
 
Theorem Ydm5 {F}(start s t:state 64 F)h hp out sec live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->
Ymg s h hp out sec live kinds ->YgC live child ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 56))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
Ymg t h(Yab hp(n2w 56))out sec(fun x=>live x \/x=hp)(Yht kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc E;destruct(YTn start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:YCa(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(YaAR s t hp ret C Ptr HLim Sc E)as Fresh.
destruct(Ydm4 s t nib len child ret C Ni Nl Nc E)as(q&Rq&Tag&C16&_&_&L48).
pose proof Fresh as(Ret&_&_&G&Outside).
rewrite Ret in Rq;injection Rq as<-.
rewrite(proj1 WORD_ADD_0 hp)in Tag.
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(Ydlw s t h hp out sec live kinds 56 ret extension_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |rewrite C16;cbn;lia| |intros off Key;discriminate Key].
- cbn[YHq];rewrite L48;cbn[theWord];destruct Ch as[Z|I];[now left|right;left;exact I].
- rewrite L48;cbn[theWord];intro Eq;subst child;destruct Ch as[Z|I];[exact(Nz Z)|pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia].
Qed.
 








 


Lemma Ydm6 {F}(s:state 64 F)key n off:
Ya s key n ->memaddrs s(n+n2w off)%w ->
eval s(panLang.Load One(Op asm.Add[Var Local key;panLang.Const(n2w off)]))=Some(ValWord(theWord(memory s(n+n2w off)%w))).
Proof.
intros K D;pose proof(Ybd _ _ _(n2w off)K)as E;unfold increment in E.
set(a:=Op asm.Add[Var Local key;panLang.Const(n2w off)])in*.
cbn[eval];rewrite E;cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[Ok|Bad];[destruct(memory s(n+n2w off)%w);reflexivity|contradiction].
Qed.
 
End QalW.

Module QalX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7v Q8i QfR Qav Qae QaWM QaWf Qa0w Q4Z Qaw QZ Q1b QT QU QQ QyM Qo4 QaL1 QaVI QaO Qws Qa0 QaD Qbf QY Qad Qa75 QN QcX.
Import Parameters.
Import Q7v Qa1E QaWc QaWL QaWd QaWK QaWJ QZ QQ QU QaZ QaWg QaWh QalF Qal2 QalL QSB QCz Q3g QalJ QAH Qa7B QKJ QalM QjO Qzv QVv QaWl Qa0z Qjr QalO QalP QalN Q0X QalR QRm QBy Qal3 QalU QalW QalS QalT QaLm QUo Qaw QHp QDb Qad Qoc Qws QalG QJ QG QaD Qrh Qaa QaSf Qal4 Qaf.
Open Scope N_scope.
Local Opaque evaluate.
 
Inductive path_region:=
|AboveAddress(low:N)
|OutsideInterval(low left right:N)
|InheritedOrFresh(floor:N) (inherited:N->Prop).
Coercion AboveAddress:N>->path_region.
Definition Ydm7 region address:Prop:=match region with
|AboveAddress low=>low<=address
|OutsideInterval low left_edge right_edge=>low<=address/\(address<left_edge \/right_edge<=address)
|InheritedOrFresh floor inherited=>inherited address \/floor<=address
end.
Definition YQO region:=match region with
|AboveAddress low=>low
|OutsideInterval low _ right_edge=>N.max low right_edge
|InheritedOrFresh floor _=>floor
end.
Lemma Ydm8 region x:YQO region<=x ->Ydm7 region x.
Proof. destruct region;cbn;intros;try lia;right;assumption. Qed.

Definition Yp9 {F}(s:state 64 F)floor lo(live:word 64->Prop)kinds(key len:word 64):=
(len=n2w 0 \/Yx2 s key len floor) /\Yij(YKO key(w2n len))(YvT live kinds) /\
(forall a,YKO key(w2n len)a ->Ydm7 lo(w2n a)).
Definition YgE {F}(s:state 64 F)floor lo live kinds:=Yvk s floor live kinds/\
(forall n,live n ->Yug(kinds n) ->forall key len,
memory s(n+n2w 32)%w=panSem.Word key ->memory s(n+n2w 40)%w=panSem.Word len ->
forall a,YKO key(w2n len)a ->Ydm7 lo(w2n a)).
Lemma Ydm9 {F}(s:state 64 F)floor lo live kinds n:
YgE s floor lo live kinds ->live n ->Yug(kinds n) ->
exists key len,memory s(n+n2w 32)%w=panSem.Word key/\memory s(n+n2w 40)%w=panSem.Word len/\Yp9 s floor lo live kinds key len.
Proof.
intros(Sep&Up)In Pb;destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj).
exists key,len;split;[exact P|split;[exact L|split;[exact Sl|split;[exact Dj|exact(Up n In Pb key len P L)]]]].
Qed.
 
Lemma YdmA {F}(s t:state 64 F)floor lo live kinds key len:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->YvT live kinds a \/floor<=w2n a) ->
Yp9 s floor lo live kinds key len ->Yp9 t floor lo live kinds key len.
Proof.
intros Cap D Be W(Sl&Dj&Up);split;[exact(Ydlb s t key len floor live kinds Cap D Be W Sl Dj)|exact(conj Dj Up)].
Qed.
Lemma YdmB {F}(s t:state 64 F)floor lo live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->YvT live kinds a \/floor<=w2n a) ->
(forall n,live n ->Yug(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
YgE s floor lo live kinds ->YgE t floor lo live kinds.
Proof.
intros Cap D Be W H(Sep&Up);split;[exact(Ydlc s t floor live kinds Cap D Be W H Sep)|].
intros n In Pb key len P L;destruct(H n In Pb)as(H32&H40);rewrite H32 in P;rewrite H40 in L;exact(Up n In Pb key len P L).
Qed.
 
Lemma YdmC {F}(s t:state 64 F)(hp next:word 64)lo live kinds more ks key len:
aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
Yp9 s(w2n hp)lo live kinds key len ->Yp9 t(w2n next)lo more ks key len.
Proof.
intros Al G D Be Old Fresh Same(Sl&Dj&Up).
destruct(YdlX s t hp next key len live kinds more ks Al G D Be Old Fresh Same Sl Dj)as(Sl' &Dj').
exact(conj Sl'(conj Dj' Up)).
Qed.
Lemma YdmD {F}(s t:state 64 F)(hp next:word 64)lo live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->Yj6(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall n,more n ->~live n ->Yug(ks n) ->exists key len,memory t(n+n2w 32)%w=panSem.Word key/\memory t(n+n2w 40)%w=panSem.Word len/\
Yp9 t(w2n next)lo more ks key len) ->
YgE s(w2n hp)lo live kinds ->YgE t(w2n next)lo more ks.
Proof.
intros Al G Blocks D Be Old Fresh Same New Paths.
pose proof(w2n_lt hp)as HpL.
assert(Hd:forall n o,live n ->Yug(kinds n) ->o<=40 ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Pb O;pose proof(proj1 Blocks n In)as Fit.
assert(48<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
apply Old;rewrite Yq by lia;lia. }
split.
- intros n Mn Pb;destruct(classical_dec(live n))as[In|Out].
+rewrite Same in Pb by exact In.
destruct(Ydm9 s(w2n hp)lo live kinds n Paths In Pb)as(key&len&P&L&Ks).
destruct(YdmC s t hp next lo live kinds more ks key len Al G D Be Old Fresh Same Ks)as(Sl&Dj&_).
exists key,len;rewrite(Hd n 32 In Pb ltac:(lia)),(Hd n 40 In Pb ltac:(lia));exact(conj P(conj L(conj Sl Dj))).
+destruct(New n Mn Out Pb)as(key&len&P&L&Sl&Dj&_);exists key,len;exact(conj P(conj L(conj Sl Dj))).
- intros n Mn Pb key len P L;destruct(classical_dec(live n))as[In|Out].
+rewrite Same in Pb by exact In.
rewrite(Hd n 32 In Pb ltac:(lia))in P;rewrite(Hd n 40 In Pb ltac:(lia))in L.
exact(proj2 Paths n In Pb key len P L).
+destruct(New n Mn Out Pb)as(key' &len' &P' &L' &_&_&Up).
rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-;exact Up.
Qed.
 
Lemma YdmE {F}(s:state 64 F)floor lo live kinds key len off:
floor<dimword 64 ->Yp9 s floor lo live kinds key len ->off<=w2n len ->
Yp9 s floor lo live kinds(key+n2w off)%w(n2w(w2n len-off)).
Proof.
intros Cap(Sl&Dj&Up)Off.
assert(Sub:forall a,YKO(key+n2w off)%w(w2n(n2w(w2n len-off):word 64))a ->YKO key(w2n len)a).
{ intros a(i&I& ->);rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia).
exists(off+i);split;[lia|f_equal;rewrite<-word_add_n2w;word_ring]. }
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|S];[left;subst len;change(w2n(n2w 0:word 64))with 0 in Off|right;exact(YcDW s key len floor off Cap S Off)].
assert(off=0)by lia;subst off;reflexivity.
Qed.
Lemma YdmF {F}(s:state 64 F)floor lo live kinds key len pl:
Yp9 s floor lo live kinds key len ->w2n pl<=w2n len ->Yp9 s floor lo live kinds key pl.
Proof.
intros(Sl&Dj&Up)Le.
assert(Sub:forall a,YKO key(w2n pl)a ->YKO key(w2n len)a)by(intros a(i&I& ->);exists i;split;[lia|reflexivity]).
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|(Fit&Pre)].
- left;subst len;change(w2n(n2w 0:word 64))with 0 in Le;rewrite<-(n2w_w2n pl);f_equal;lia.
- right;split;[lia|intros j J;apply Pre;lia].
Qed.
 
Lemma YdmG {F}(s t:state 64 F)(hp next:word 64)lo live kinds k:
aligned 3 hp ->w2n hp+Ydl k<=w2n next ->Yj6(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<w2n hp ->memory t a=memory s a) ->
(Yug k ->exists key len,memory t(hp+n2w 32)%w=panSem.Word key/\memory t(hp+n2w 40)%w=panSem.Word len/\
Yp9 s(w2n hp)lo live kinds key len) ->
YgE s(w2n hp)lo live kinds ->YgE t(w2n next)lo(fun x=>live x \/x=hp)(Yht kinds hp k).
Proof.
intros Al Room Blocks D Be Below New Paths.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Below;lia).
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same:forall n,live n ->Yht kinds hp k n=kinds n).
{ intros n I;unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia|reflexivity]. }
apply(YdmD s t hp next lo live kinds _ _ Al ltac:(pose proof(YoT k);lia)Blocks D Be Old Fresh Same);[|exact Paths].
intros n[I| ->]Out Pb;[contradiction|].
unfold Yht in Pb;destruct(decide(hp=hp))as[_|No];[|contradiction].
destruct(New Pb)as(key&len&P&L&Ks);exists key,len;split;[exact P|split;[exact L|]].
exact(YdmC s t hp next lo live kinds _ _ key len Al ltac:(pose proof(YoT k);lia)D Be Old Fresh Same Ks).
Qed.
Theorem YdmH {F}(start s t:state 64 F)h hp out sec live kinds nib nlen vp vl ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->
Ymg s h hp out sec live kinds ->YzI hp h kinds live vp vl ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds nib nlen ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
YgE t(w2n(Yab hp(n2w 64)))lo(fun x=>live x \/x=hp)(Yht kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn Paths Ks E.
destruct(YTn start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(Ydlx start s t h hp out sec live kinds nib nlen vp vl ret M B At Pool V Ni Nl Vp Vn E)as(_&_&Below&Pool').
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcJf s t hp nib nlen vp vl ret C Ptr HLim Ni Nl Vp Vn E)as(K32&K40).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
apply(YdmG s t hp _ lo live kinds leaf_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold Yht in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,nlen;exact(conj K32(conj K40 Ks)).
Qed.
Theorem YdmI {F}(start s t:state 64 F)h hp out sec live kinds ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_branch)s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
YgE t(w2n(Yab hp(n2w 176)))lo(fun x=>live x \/x=hp)(Yht kinds hp branch_block).
Proof.
intros M B At Pool Paths E.
destruct(YTn start s(Yh guestFn_node_new_branch)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(Ydly start s t h hp out sec live kinds ret M B At Pool E)as(_&_&Below&_&Pool').
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
apply(YdmG s t hp _ lo live kinds branch_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold Yht in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros[Pb|Pb];discriminate Pb.
Qed.
Theorem YdmJ {F}(start s t:state 64 F)h hp out sec live kinds nib len child ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->
Ymg s h hp out sec live kinds ->YgC live child ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds nib len ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
YgE t(w2n(Yab hp(n2w 56)))lo(fun x=>live x \/x=hp)(Yht kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc Paths Ks E.
destruct(YTn start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(Ydm5 start s t h hp out sec live kinds nib len child ret M B At Pool Ch Ni Nl Nc E)as(Ret&_&Below&Pool').
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydm4 s t nib len child ret C Ni Nl Nc E)as(q&Rq&_&_&K32&K40&_).
rewrite Ret in Rq;injection Rq as<-.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
apply(YdmG s t hp _ lo live kinds extension_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold Yht in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,len;exact(conj K32(conj K40 Ks)).
Qed.
 
Lemma YdmK {F}(s t:state 64 F)(hp n:word 64)lo live kinds(os:list N):
Yj6(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=Ydl(kinds n) /\(Yug(kinds n) ->o<>32/\o<>40)) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a<>memory s a ->exists o,List.In o os/\a=(n+n2w o)%w) ->
YgE s(w2n hp)lo live kinds ->YgE t(w2n hp)lo live kinds.
Proof.
intros Blocks In Os D Be W Paths;pose proof(w2n_lt hp)as HpL.
assert(Os1:forall o,List.In o os ->o+8<=Ydl(kinds n))by(intros o I;exact(proj1(Os o I))).
pose proof(Ydlh hp n live kinds os(memory s)(memory t)Blocks In Os1 W)as Field.
apply(YdmB s t(w2n hp)lo live kinds HpL D Be);[|intros k Ik Pb|exact Paths].
- intros a Ch;left;destruct(W a Ch)as(o&I& ->);exists n;split;[exact In|].
pose proof(proj1 Blocks n In);pose proof(Os1 o I);rewrite Yq by lia;lia.
- assert(R:48<=Ydl(kinds k))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Field;try exact Ik;try lia;(destruct(decide(k=n))as[->|Ne];[right;intro I;destruct(Os _ I)as(_&AB);destruct(AB Pb);lia|now left]).
Qed.
End QalX.

Module QalY.
Import Base.
Import words.
Import panSem.
Import Qal5 Qal6 Qal3 QaO Q0X QSB QalX QZ QyM.
Open Scope N_scope.
Theorem YdmL {F}(s t:state 64 F)h hp next out root sec live kinds region writes:
Yj6(w2n hp)live kinds ->YgE s(w2n hp)region live kinds ->
YvJ writes(memory s)(memory t) ->Yij(cells(YMZ h hp kinds live))writes ->
Ymf t h next out root sec live kinds ->YgE t(w2n next)region live kinds.
Proof.
intros Blocks(_&Region)Change Nodes End;split.
- destruct End as(_&_&_&_&_&_&_&_&_&_&_&Sep&_);exact Sep.
- intros n In K key len P L;assert(Header:forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Change;intro Hit;refine(Nodes _ _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Bound;destruct K as[E|E];rewrite E in Bound|-*;cbn[Ydl]in Bound|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Header 32(or_introl eq_refl))in P;rewrite(Header 40(or_intror eq_refl))in L;exact(Region n In K key len P L).
Qed.
End QalY.

Module QalZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qal5 Qal6 Qal7 QalE QaO QBC Qal3 Qaeu Qq3 QZ QyM Qad Qaf QN QT QU QRm.
Open Scope N_scope.

Import QalX QalY.
Theorem YdmM {F}(s t:state 64 F)h hp out root sec live kinds dst ret region:
code s=Yi ->Ya s(strlit "out")dst ->w2n dst+134<=dimword 64 ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(fun a=>w2n dst<w2n a+8/\w2n a<w2n dst+110) ->
evaluate(Yh guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
Ymf t h hp out root sec live kinds/\YgE t(w2n hp)region live kinds/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros C Dest Room Graph Zone(Nodes&Handle&Slices)Run.
pose proof Graph as(Hp&Hash&Size&Low&Above&_&Blocks&_&_&_&_&_&Keys).
assert(Cap:w2n out+32<=dimword 64)by(unfold Ygs in Low;pose proof(w2n_lt h);lia).
destruct(Ydkz s t dst ret C Dest Room
ltac:(intros scratch Binding;change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;
rewrite Hash in Binding;injection Binding as<-;exact Cap)Run)as(scratch&Binding& (Globals&Words) &Width).
change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;rewrite Hash in Binding;injection Binding as<-.

set(writes:=fun a:word 64=>(w2n dst<w2n a+8/\w2n a<w2n dst+110) \/w2n a<Ygs out).
assert(Changed:YvJ writes(memory s)(memory t)).
{ intros a Safe;apply Words;unfold writes,Ygs in Safe;lia. }
assert(Nc:Yij(cells(YMZ h hp kinds live))writes).
{ intros a A[Buf|Small];[exact(Nodes a A Buf)|].
destruct A as(n&In&L&R);specialize(Above n In);lia. }
assert(End:Ymf t h hp out root sec live kinds).
{ refine(Ydk6 s t h hp hp out root sec live kinds _ _ writes Graph _(N.le_refl _)_ Run Changed Nc _ _).
- unfold Yo in*;now rewrite Globals.
- now rewrite Globals.
- intros a A[Buf|Small];[exact(Handle a A Buf)|].
destruct A as[->| ->];[lia|rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia].
- intros a A[Buf|Small];[exact(Slices a A Buf)|].
destruct A as(n&key&len&In&Pb&P&L&Cell);pose proof(Keys n In Pb key len P L a Cell);lia.
}
split;[exact End|split;[|exact Width]].
exact(YdmL s t h hp hp out root sec live kinds region writes Blocks Zone Changed Nc End).
Qed.
End QalZ.

Module Qala.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import alignment.
Import panLang.
Import panProps.
Import Qal8 Qm6 QJ Qal7 Qae.
Local Opaque evaluate Yi.
Local Example account_decl:FLOOKUP Yi(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],(Yh guestFn_encode_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Import QalA Qal4 QalZ QalY QalX QBC.
Theorem YdmN {F}(s t last:state 64 F)
h hp out root sec live kinds key a als art val args body ls rt ret region:
code s=Yi ->w2n hp<=w2n Yz ->aligned 3 hp ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error args 4=Some(Var Local key) ->
QJ.entry_call bound(strlit "encode_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp/\Ymf last h(Yab hp(n2w 128))out root sec live kinds/\
YgE last(w2n(Yab hp(n2w 128)))region live kinds/\exists bytes,1<=bytes<=110/\ret=ValWord(n2w bytes) /\
YzI(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Graph Zone Alloc Run bound Arg Enter Enc.
destruct(Ydh s _ _ a als art _ _ _ 0%nat _ _ C Alloc alloc_decl eq_refl eq_refl)
as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as<-.
set(en:=set_locals als(dec_clock s))in*.
destruct(Ydk8 en t h hp out root sec live kinds _ val C Lim Narg Graph Run)
as(Return&Fit&New&_).
pose proof(Ydk9 en t h hp out root sec live kinds _ val C Lim Al Narg Graph Run)as(Nodes&Hdr&Paths).
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydh bound _ args body ls rt _ _ _ 4%nat _ _ Cb Enter account_decl eq_refl Arg)
as(dst& -> &E&Dst).
change(FLOOKUP(locals s|+ (key,val))key=Some(ValWord dst))in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(key=key))in E;[rewrite Return in E;injection E as<-|contradiction].
set(z:=set_locals ls(dec_clock bound))in*.
assert(Away:YZT z h(Yab hp(n2w 128))root sec live kinds
(fun addr=>w2n hp<w2n addr+8/\w2n addr<w2n hp+110)).
{ split;[intros addr In(W&_);exact(Nodes addr In W)|split].
- intros addr In(W&_);exact(Hdr addr In W).
- intros addr In(W&_);exact(Paths addr In W). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n Yz+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(YdT en t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
assert(After:YgE z(w2n(Yab hp(n2w 128)))region live kinds).
{ destruct Graph as(_&_&_&_&_&_&Blocks&_).
refine(YdmL en z h hp _ out root sec live kinds region(fun _=>False)Blocks Zone _ _ New).
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad. }
destruct(YdmM z last h _ out root sec live kinds hp ret region Cb Dst Room New After Away Enc)
as(End&ZoneEnd&used&Width&Ret).
split;[exact Return|split;[exact End|split;[exact ZoneEnd|]]].
exists used;split;[exact Width|split;[exact Ret|]].
apply(YdkJ en t h hp out root sec live kinds _ val _ C Lim Al Narg Graph Run).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 128:word 64))with 128;lia.
Qed.
End Qala.

Module Qalb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qci Qa2 Qala QJ Qao QN QT Qae Qal5 Qad Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YdmO(p:prog 64):option(list(exp 64)):=
match p with DecCall _ _ f args _|Call _ f args=>if bool_decide(f=strlit "encode_account")then Some args else None|_=>None end.
Definition YdmP p:=match YdmO p with None=>true|_=>false end.
Definition alloc128 sh f(args:list(exp 64)):=
match sh,args with One,[Const n]=>bool_decide(f=strlit "alloc") && (w2n n=?128)%N|_,_=>false end.
Definition YdmQ key(xs:list(exp 64)):=match List.nth_error xs 4 with
|Some(Var Local x)=>bool_decide(x=key)|_=>false end.

Lemma YdmR sh f args:alloc128 sh f args=true ->
sh=One/\f=strlit "alloc" /\args=[Const(n2w 128)].
Proof.
destruct sh;try discriminate;destruct args as[|a rest];[discriminate|].
destruct a;try discriminate;destruct rest;[|discriminate].
cbn[alloc128];intros H;apply andb_true_iff in H as(F&N).
apply bool_decide_spec in F;apply N.eqb_eq in N.
split;[reflexivity|split;[exact F|]];rewrite<-N,n2w_w2n;reflexivity.
Qed.
Lemma YdmS key xs:YdmQ key xs=true ->List.nth_error xs 4=Some(Var Local key).
Proof.
unfold YdmQ;destruct(List.nth_error xs 4)as[e|];[|discriminate].
destruct e;try discriminate;destruct v;try discriminate;intro E;apply bool_decide_spec in E;now subst.
Qed.
Definition YdmT(p:prog 64):bool:=
match p with
|Seq l r|If _ l r=>YdmP l&&YdmP r
|While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>YdmP b
|DecCall key sh f args b=>match YdmO b with None=>true|Some xs=>
alloc128 sh f args&&YdmQ key xs end
|_=>true end.
Example replay_enc_parents:forallb YdmT(subs replay)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YdmU {F}(en caller:state 64 F)site xs:
lreach replay en site caller ->YN site(strlit "encode_account")xs ->
exists s key a ls rt val t,
lreach replay en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s/\
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt/\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:YdmO site=Some xs)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:YdmO replay=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _)replay_enc_parents p(lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[YdmT]in Check;unfold YdmP in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply YdmR in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply YdmS.
Qed.

Import Parameters.
Import QG Qaa QuX QiY QfM QjX Qax QQ Qab QgN Qav.

Definition Y4o(p:prog 64):=match p with
|DecCall _ sh f xs _=>alloc128 sh f xs|_=>false end.
Example account_alloc_checked:
forallb(YaG Y4o writer_family)(functions guestAst)=true/\
forallb(YaG Y4o Yje)(functions guestAst)=true/\
excludes_site Y4o Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qalb.

Module Qalc.
Import Base Classical.
Import panLang.
Import panSem.
Import Qa2.

Fixpoint inside_mark(mark target:prog 64->bool)(p:prog 64):bool:=
if mark p then true else negb(target p) &&
match p with
|Seq a b|If _ a b=>inside_mark mark target a&&inside_mark mark target b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>inside_mark mark target b
|_=>true end.

Theorem Y1f {F} mark target root(en s:state 64 F)p:
inside_mark mark target root=true ->lreach root en p s ->target p=true ->
exists q t,mark q=true/\lreach root en q t/\lreach q t p s.
Proof.
intros Check At Is.
assert(Track:inside_mark mark target p=true \/exists q t,mark q=true/\lreach root en q t/\lreach q t p s).
{ clear Is;induction At as[|a x b y Prior IH Edge];[now left|].
destruct IH as[Pass|(q&t&Name&Visit&Tail)].
2:{ right;exists q,t;exact(conj Name(conj Visit(lrs _ _ _ _ _ _ Tail Edge))). }
destruct(mark a)eqn:Hit.
{ right;exists a,x;split;[exact Hit|split;[exact Prior|exact(lrs _ _ _ _ _ _(lr0 _ _)Edge)]]. }
left;pose proof Pass as Full;destruct Edge;cbn[inside_mark]in Pass;rewrite Hit in Pass;apply andb_true_iff in Pass as(_&Body).
- exact Body.
- apply andb_true_iff in Body;tauto.
- apply andb_true_iff in Body;tauto.
- apply andb_true_iff in Body;destruct(negb _);tauto.
- exact Body.
- exact Full.
- exact Body.
- exact Body. }
destruct Track as[Pass|Done];[|exact Done].
destruct(mark p)eqn:Hit;[exists p,s;exact(conj Hit(conj At(lr0 _ _)))|].
destruct p;cbn[inside_mark]in Pass;rewrite Hit,Is in Pass;discriminate.
Qed.
End Qalc.

Module Qald.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qalb Qala Qal4 Qal5 Qae QU Qad QJ Qa2 Qci Qel Qhw Qalc QG Qaa Qao QuX QiY QjX QfM QQ QN QT Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with
|Call _ f[Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt")
|_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.

Import QalX QBC.
Theorem YdmV {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s/\Yo s hp/\
forall h out root sec live kinds region,Ya s(strlit "state_mpt")h ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
exists bytes,1<=bytes<=110/\Ya caller buf hp/\Ya caller len(n2w bytes) /\
Ya caller(strlit "state_mpt")h/\ Ymf caller h(Yab hp(n2w 128))out root sec live kinds/\
YgE caller(w2n(Yab hp(n2w 128)))region live kinds/\
YzI(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(Y1f encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)
as(q&u&Mark&At&Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in(List.filter encoder_mark(subs replay))in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:
destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(next&st&Edge&Tail)];try discriminate Bad;
inversion Edge;subst;
destruct(YGK _ _ _ _ _ _ Tail)as(E& ->);
injection E as Ea Eb El;subst addr buf len;
match type of At with lreach _ _ ?site _=>
destruct(YdmU en u site _ At(conj eq_refl eq_refl))
as(s&key&a&als&art&ptr&t&Parent&Alloc&Returns& -> &Operand)
end;
cbn in Operand;injection Operand as<-;
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Parent))as Reach;
destruct account_alloc_checked as(W&I&Init);
match type of Parent with lreach _ _ ?parent _=>
destruct(YBN Y4o W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)
as(hp&Heap&_&Lim&Al)
end;
do 3 eexists;split;[exact Parent|split;[exact Heap|]];intros h out root sec live kinds region Handle Graph Zone;
match goal with
|Enter:QJ.entry_call _ _ ?xs ?body ?ls ?rt,Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _=>
destruct(YdmN s t last h hp out root sec live kinds _ a als art ptr xs body ls rt rv region
(YP _ _(proj1 M)_ _ Reach)Lim Al Graph Zone Alloc Returns eq_refl Enter Run)
as(Ptr&GraphEnd&ZoneEnd&bytes&Width&Ret&Value)
end;
exists bytes;split;[exact Width|];split;[|split;[|split;[|exact(conj GraphEnd(conj ZoneEnd Value))]]];
unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;first[exact Handle|now rewrite Ptr|now rewrite Ret].
Qed.
Theorem YdmW {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s/\Yo s hp/\
forall h out root sec live kinds,Ya s(strlit "state_mpt")h ->
Ymf s h hp out root sec live kinds ->
exists bytes,1<=bytes<=110/\Ya caller buf hp/\Ya caller len(n2w bytes) /\
Ya caller(strlit "state_mpt")h/\ Ymf caller h(Yab hp(n2w 128))out root sec live kinds/\
YzI(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M B Visit Site.
destruct(YdmV start en caller addr buf len M B Visit Site)as(s&site&hp&At&Heap&Value).
exists s,site,hp;split;[exact At|split;[exact Heap|]];intros h out root sec live kinds H Graph.
assert(Zone:YgE s(w2n hp)(Ygs out)live kinds).
{ destruct Graph as(_&_&_&_&_&_&_&_&_&_&_&Paths);exact Paths. }
destruct(Value h out root sec live kinds(AboveAddress(Ygs out))H Graph Zone)
as(n&Width&Ptr&Len&Handle&End&_&Safe).
exists n;exact(conj Width(conj Ptr(conj Len(conj Handle(conj End Safe))))).
Qed.
End Qald.

Module Qale.
Import Base.
Import words.
Import panSem.
Import Qal6.
Open Scope N_scope.
 
Definition YdmX {F}(s t:state 64 F)(hp:word 64)live kinds more ks:Prop:=
forall a,Ydk5 t more ks a ->Ydk5 s live kinds a \/w2n hp<=w2n a.
End Qale.

Module Qalf.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QYm QaKv QyM QaKx QaKy QRm QaLn QaLl.
Import alignment.
Import Q0X QSB Q3g QHs Qal5 Qad QBy Qal3 Qal4 QalT Qale Qal6.
Theorem YdmY {F}(start st before:state 64 F)handle hp out root sec live kinds vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->Ymf st handle hp out root sec live kinds ->YzI hp handle kinds live vp vn ->
child_run setter_body st Y1W before ->
Ya before(strlit "m")handle/\exists next len,Ymf before handle next out root sec live kinds/\
YzI next handle kinds live vp vn/\
FLOOKUP(locals before)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len]) /\
Ygs out<=w2n hp/\aligned 3 hp/\YcJb before(w2n next)live kinds hp len/\
w2n hp<=w2n next/\YdmX st before hp live kinds live kinds.
Proof.
intros M B Site Hm(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&Paths&Keys)Value Edge.
destruct(YcEZ start st M B Site)as(h&n&Ptr&Lim&K&Fit);unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcEu start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcEx entry z hp n val Yc8 Yc7 YG out)as Transfer.
destruct(YcFR handle root sec hp out Room Low)as(Fh&Ph).
assert(Wf:owned_below(YMZ handle hp kinds live)hp/\YxW(YMZ handle hp kinds live)Yc8 Yc7 out).
{ destruct(Ydjz hp kinds live out Blocks Above)as(Fd&Pd);split;[exact Fd|exact Pd]. }
destruct Wf as(Fw&Pw).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec)as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fw Pw Mem Exec)as MemZ.
destruct(YcDl entry z hp n val C Hp Lim En Fit Exec)as(hashed&More& (Ret&Next&NextCap&Slice) &_).
pose proof(YbG(strlit "mpt_hash_scratch")_(Ybx _ 16)_(proj2 key_preserves_workspaces)entry z _ C Exec)as HashG.
destruct(YcEY start st setter_body M B eq_refl Site)as(actual&HH&_&_&Al);rewrite Hp in HH;injection HH as<-.
assert(Window:forall a,Ygs out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=YiB a(memory st a)).
assert(Foot:owned_below frame hp)by(intros x0 ->;exact Hi).
assert(Safe:YxW frame Yc8 Yc7 out).
{ apply YcFQ;intros x0 ->;exact Lo. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
set(next:=Yab hp(n2w(2*key_words hashed n)))in*.
destruct(YcJk entry z(Ygs out)hp(w2n next)kinds live _ _ Al ltac:(lia)
Blocks Above Paths Keys Exec Window)as(New&High).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
exists next,(n2w(2*key_words hashed n));split.
2:{ split;[apply(Ydlq hp next handle kinds kinds live live vp vn Value);auto;lia|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ret;reflexivity|].
split;[lia|split;[exact Al|split]].
- apply(YcJc _(w2n hp));[lia|exact Al|apply w2n_lt|exact Blocks|exact Slice].
- split;[lia|];intros addr(nd&sk&l&In&Kind&P&L&Cell);left;exists nd,sk,l.
assert(Field:forall off,off=32 \/off=40 ->memory z(nd+n2w off)%w=memory st(nd+n2w off)%w).
{ intros off Off;apply Window;pose proof(proj1 Blocks nd In)as Bound;pose proof(Above nd In);
destruct Kind as[E|E];rewrite E in Bound;cbn[Ydl]in Bound;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory z(nd+n2w 32)%w=panSem.Word sk)in P;
change(memory z(nd+n2w 40)%w=panSem.Word l)in L;
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto. }
change(Ymf z handle next out root sec live kinds).
split;[exact Next|split;[rewrite HashG;exact Out|]].
split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]].
split;[destruct Blocks as(Fits&Sep);split;[intros n0 In;specialize(Fits n0 In);lia|exact Sep]|split;[exact Floor|]].
split;[apply(Ydk1 handle hp);[lia|exact MemZ]|exact(conj HandZ(conj Valid(conj New High)))].
Qed.
End Qalf.

Module Qalg.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWp QiS Qa7Q Qav Qae QaWd QaVb QaVc QaVK QaWL Qad QcK QaWM QaZ Qa0 QU QT QN QQ Qbf QZ QaD Qay Qak Qa7N Qo4 Qaw.

Open Scope N_scope.
Import QaWq QaWp Qal2 Qaeu Qoc Qws.
Local Opaque evaluate Yi.

Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:
evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCr eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs/\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_&&_)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(YaCr _ _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(YaCr _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply YaCs;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:
Yo s hp ->w2n hp<=w2n Yz ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Ywt s db arr n lo hi ->Ywt t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Yclx s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(Ycly s t arr hp n lo hi Fits
(proj2(Yclu s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qalg.

Module Qalh.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qav Qae Qaw QZ Qa14 Qa17 Qa77 Qa1A Qdt Qa16 Qo9 Qa6 Qjr QaWI Qwl Qa75 QaKN Q7v QaWJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma length_field_write {F}(s t:state 64 F)q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
(forall old,offset_value writes 56 old=panSem.Word len) ->
store_trace s q(Yv0 q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAU s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YTz;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma descriptor_field_write {F}(s t:state 64 F)q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(Yv0 q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(YaAU s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YTz;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.

Local Lemma YdmZ {F}(s t:state 64 F)hp fp sp br arr ptr len out:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
exists q,out=Yv0 q/\
memory t(q+n2w 16)%w=panSem.Word br/\memory t(q+n2w 24)%w=panSem.Word arr/\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall(z u:state 64 F)q,
let entry:=set_var(strlit "rec2")(ValWord q)(set_locals(locals s)z)in
w2n q+88<=dimword 64 ->
evaluate(Y5b(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yv0 q/\
(memory u(q+n2w 16)%w=panSem.Word br/\memory u(q+n2w 24)%w=panSem.Word arr/\memory u(q+n2w 56)%w=panSem.Word len) /\
forall a,Yxa q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec2")q/\Ya entry(strlit "br")br/\
Ya entry(strlit "arr")arr/\Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption||reflexivity).
destruct Keys as(Q&B&A&Ps&Ns).
destruct(YaAc entry u q br arr ptr len out Q B A Ps Ns Fit Tail)
as(Val&_&_&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(YaFQ entry u q br arr ptr len out Q B A Ps Ns Tail).
- split;[exact(descriptor_field_write entry u q(YaAV br arr ptr len)arr _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAX _ _ _ _ _ _ Q B A Ps Ns)Tail)|].
exact(length_field_write entry u q(YaAV br arr ptr len)len _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAX _ _ _ _ _ _ Q B A Ps Ns)Tail). }
destruct(YaHL(strlit "rec2")s t hp fp sp out _ C Ptr O Ready Run)
as(q&u&Val&Mem&Slots&_).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.

Theorem Ydma {F}(s t:state 64 F)hp fp sp arr ptr len lo hi out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->w2n arr+272<=w2n hp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->
YuF s arr 17 lo hi ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
exists q,out=Yv0 q/\Ycnm t q arr 17 lo hi/\
memory t(q+n2w 16)%w=panSem.Word hp/\
memory t hp=panSem.Word(n2w 3) /\
(forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(Yb79 s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(vs&pc&ls&rt&br&z&u& [= <-] &L&Alloc&Tail& ->).
assert(Lookup:FLOOKUP Yi(strlit "node_new_branch")=
Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGo input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)as Fresh.
destruct(YcDV input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)
as(Tag&Zero).
destruct(YaG0 input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
destruct Fresh as(-> &Room&_&_&_).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "br")hp/\Ya entry(strlit "arr")arr/\
Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption||reflexivity).
destruct Keys as(B&Arr&Ps&Ns).
assert(Code:code entry=Yi)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(YdmZ entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)
as(q&Val&Node&Desc&Len56).
pose proof(Yb78 entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split;[|split]]]].
- exact Desc.
- exact(Ycnl s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+exact(Zero i ltac:(lia)).
+rewrite Yq by(pose proof(w2n_lt(Yab hp(n2w 176)));lia);lia.
- exact Len56.
Qed.



Theorem Ydmb {F}(s t:state 64 F)hp fp sp arr ptr len path plen flag lo hi out:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
YuF s arr 2 lo hi ->
evaluate(YaH4,s)=(Some(panSem.Return out),t) ->
exists q,out=Yv0 q/\Ycnm t q arr 2 lo hi/\
memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(Yb7A s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall(z u:state 64 F)q,
let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in
w2n q+88<=dimword 64 ->
evaluate(Y5b(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yv0 q/\
(memory u(q+n2w 24)%w=panSem.Word arr/\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len) /\
forall a,Yxa q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec")q/\Ya entry(strlit "arr")arr/\
Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len/\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption||reflexivity).
destruct Keys as(Q&A&Ps&Ns&Word).
destruct(YaAd entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val&_&Tag&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q(YaAW arr ptr len path plen)arr _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAY _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail).
- split;[exact Tag|].
exact(length_field_write entry u q(YaAW arr ptr len path plen)len _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAY _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail). }
destruct(YaHL(strlit "rec")s t hp fp sp out _ C Ptr O Ready Run)
as(q&u&Val&Mem& (Field&Tag&Len56) &_).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag Len56)]].
- rewrite Mem;exact Field.
- exact(Ycnl s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qalh.

Module Qali.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QpJ QcX QaT QaVH QaSj QaDb QaKx QaSx QaSo Qaet Qaeu QaKF QaCu QaSf QaSg QaSh Qa8G QB7 QaWC QrC Qo9 QaWD QDP Q0r QaWH Qa78 Qa17 Qhq Qa14 Qa1D Qa6z Qa1C Qa6 Qa1B Qa1A Qa79 Qa19 Qa16 Qak Qwl QaWI QaG QaK QaWW QaWY QaWU QaVc QaVK QN Qc5 Qac QU5 Qay QaWe QaWh QaWm Qa10 Qaw QaWc Qa0Z Qa0n QaP Qbf Qa75 QbL Qa0Y QcK Qa1J Qa0X Q8i QfR QaWd QaWK Qeg Qa0 QaD Qiw Qa18 QaZ Qa7A QaWA Qa11 QaO QaL1 Qoc Qws QaVI QaWB QfD QaWP Qm1 QaWs QaWO QaNI QaNL QaNM QaVb Qav Qae QT QU QQ QyM Qah QaWw.

Import QaWu QaWN Qo4 QaWL QaS Qad QZ QaWE QaWS QaWT QaWZ QaWn QaWo QaWp QaWM QaWx QaWt QaWv QBy Qal2 Qalh QaWJ.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Ydmc {F}(t:state 64 F)(hp:word 64)(out:panSem.v 64)(size:word 64):Prop:=
(forall node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] ->node=n2w 0 \/w2n hp<=w2n node) /\
(forall q,out=Yv0 q ->memory t(q+n2w 56)%w=panSem.Word size/\
(memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Theorem Ydmd {F}(s t:state 64 F)(hp fp sp input size:word 64)lo hi out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->Ydmc t hp out size.
Proof.
intros M Arena Order P N Low High Upper Run.
destruct(Ycnk s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty&End)|(count&entry&final&Map&Pointers&ArenaOrder&Size&Arr&Rows&Pe&Ne&Mem&G&Case)].
{ split;[intros node E;rewrite Empty in E;injection E as<-;now left|intros q E;rewrite Empty in E;unfold Yv0 in E;discriminate E]. }
destruct Case as[(-> &Pair)|(-> &Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=Yab hp(n2w 32))in*.
destruct(Yb7B entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm&end_arm&base&path&plen&flag&MappedArm&PtrArm&OrderArm&GrowArm&
OldCells&A&Ps&Ns&Compact&GArm&MArm&Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(Ycnl entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(YaH5 arm end_arm out Arm)as[Leaf|Extension].
+destruct(Ydjt arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia)Compact Ps Ns Leaf)
as(ptr&len&Answer&_).
split;[intros node E;rewrite Answer in E;injection E as<-;right;lia|intros q E;rewrite Answer in E;unfold Yv0 in E;discriminate E].
+destruct(Ydmb arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record&Answer&Record&Tag8&Len56).
split;[intros node E;rewrite Answer in E;unfold Yv0 in E;discriminate E|].
intros q E;rewrite Answer in E;unfold Yv0 in E;injection E as<-.
split;[rewrite Mem,MArm;exact Len56|].
intros T8;rewrite Mem,MArm,Tag8 in T8;injection T8 as T8;discriminate T8.
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=Yab hp(n2w 272))in*.
change(w2n hp+272<=w2n base)in Size.
destruct(Ydma entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record&Answer&Record&Link&Tag&Zeros&Len56).
split;[intros node E;rewrite Answer in E;unfold Yv0 in E;discriminate E|].
intros q E;rewrite Answer in E;unfold Yv0 in E;injection E as<-.
split;[rewrite Mem;exact Len56|].
intros _ br B;rewrite Mem,Link in B;injection B as<-;lia.
Qed.
End Qali.

Module Qalj.
Import Base.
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
Import QaWS Qa1D Qa6z Qa1C Qa6 Qa18 Qa1B Qa1A Qa0X QaWK QaWJ Qa1J QfR Q8i Qa0Z Qav Qae Qa79 Qa19 Qa16 QaWM QaWB QaVI QaO QyM Qo4 QaVb QaVc Qad QZ QT QQ QN QU QaD Qa0 Qak Qa75 Qwl QaWI Qbf QaG QaK QbL QaWL.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qal2 Qali QalL QSB.
Local Lemma decode_arm_shape:
YaHd=DecCall(strlit "d") (Comb[One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")]decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:
FLOOKUP Yi(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(Yh guestFn__decode_step,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame(m:Yyy)q f g:
YMl m q f ->YMl m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YMl];try reflexivity.
- intros A(_&B&_);rewrite A in B;discriminate B.
- intros(_&A&_)B;rewrite A in B;discriminate B.
- intros(I&_&A) (J&_&B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F)q top frame name w:
name<>YbJ ->name<>strlit "slot" ->name<>Ygv ->
FLOOKUP(locals s)(strlit "d")=Some(Yv0 q) ->
YMl(memory s)q frame ->w2n q+88<=dimword 64 ->
Ya s YbJ top ->Ya s name w ->
evaluate(YaAD,s)=(None,t) ->Ya t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(Ya4 _ _ _ _ Run)as(u&Link&More).
destruct(Ya4 _ _ _ _ More)as(v&PutTop&More').
destruct(Ya4 _ _ _ _ More')as(z&Select&PutMode).
destruct(Ybj _ _ _ _ Link)as(L&_).
destruct(YcX _ _ _ _ PutTop)as(value&Value& ->).
cbn[eval]in Value;rewrite L,D in Value;injection Value as<-.
set(entry:=set_var YbJ(ValWord q)u)in*.
assert(T:Ya entry YbJ q)by apply YaS.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn[set_var set_locals memory].
assert(Addr:eval s(Op Add[YaAC;Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaAC eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(YbH s u _(Var Local YbJ)q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
assert(Fields':YMl(memory entry)q frame).
{ destruct frame;cbn[YMl]in*;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(YaAG entry z q frame T Fields' Select)in PutMode.
destruct(YcX _ _ _ _ PutMode)as(value&_& ->).
apply(Yat _ Ygv value name w ltac:(congruence)).
apply(Yat _(strlit "slot") (ValWord(YaAF frame))name w ltac:(congruence)).
unfold entry;apply(Yat _ YbJ(ValWord q)name w ltac:(congruence)).
unfold Ya in*;rewrite L;exact W.
Qed.


 
Theorem Ydme {F}(s t:state 64 F)
(hp fp sp db top input size:word 64)lo hi frames:
Yzl s hp fp sp top frames 1 ->
Ya s(strlit "db")db ->
Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd Ylq,s)=(None,t) ->
(forall child,Ya t Ygv(n2w 0) ->Ya t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child) /\
(forall q,Ya t YbJ q ->Ya t Ygv(n2w 2) ->memory t(q+n2w 56)%w=panSem.Word size/\
(memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Proof.
intros(M&Ptrs&Order&Top&Mode&Chain&Owners&_)Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(YaHe s Mode),decode_arm_shape in Run.
destruct(Yhk _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&L&Call&Tail&Exit).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next&Grow&Post).
cbn[extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as<-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock s))in Call.
assert(P:Ya callee(strlit "p")input).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:Ya callee(strlit "n")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ydmd callee z hp fp sp input size lo hi val M Ptrs Order P N Low High Cap Call)as(NewNode&NewRec).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Leave:forall k w,k<>strlit "d" ->Ya u k w ->Ya t k w).
{ intros k w Diff W;rewrite Exit;apply YcJ;[congruence|exact W]. }
assert(Mode0:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
Ya t Ygv(n2w 0) /\Ya t(strlit "result")child).
{ intros child Answer;rewrite Answer in D;pose proof(YaHf entry u child D Tail)as U.
split;apply Leave;try discriminate;rewrite U.
- apply YaS.
- apply(Yat _ Ygv(ValWord(n2w 0)) (strlit "result")child ltac:(discriminate));apply YaS. }
assert(NotTwo:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->~Ya t Ygv(n2w 2)).
{ intros child Answer T2;destruct(Mode0 child Answer)as(T0&_);unfold Ya in T0,T2;rewrite T0 in T2;
injection T2 as T2;discriminate T2. }
assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->forall c,Ya t(strlit "result")c ->c=child).
{ intros child Answer c R;destruct(Mode0 child Answer)as(_&Rc);unfold Ya in R,Rc;rewrite Rc in R;injection R as ->;reflexivity. }
destruct Post as[(V&_)|[(child&V&_)|(f& (q&V&NZ&Floor&Room&Arena&Ord&PhysicalFields&Ch) &_)]].
- split;[intros c _ R;left;exact(Child(n2w 0)V c R)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- split;[intros c _ R;rewrite(Child child V c R);exact(NewNode child V)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- rewrite V in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(T:Ya entry YbJ top)
by(unfold entry;apply Yat;[discriminate|exact Top]).
destruct(Yb6u entry u(ValWord(n2w 1))q top D T Install)as(Link&Kept).
assert(Mode0':~Ya t Ygv(n2w 0)).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)PhysicalFields Ch Install)
as(_&_&Mode' &_).
intro T0;pose proof(Leave Ygv(n2w 2)ltac:(discriminate)Mode')as T2.
unfold Ya in T0,T2;rewrite T0 in T2;injection T2 as T2;discriminate T2. }
assert(TopQ:Ya t YbJ q).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)PhysicalFields Ch Install)
as(_&Top' &_).
exact(Leave YbJ q ltac:(discriminate)Top'). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;pose proof(w2n_lt sp);apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
split;[intros c T0;exfalso;exact(Mode0' T0)|].
intros q' Tq _;assert(q'=q)as ->by(unfold Ya in Tq,TopQ;rewrite TopQ in Tq;injection Tq as ->;reflexivity).
destruct(NewRec q V)as(L56&B16).
assert(Mt:forall a,a<>q ->memory t a=memory z a)by(intros a A;rewrite Exit;exact(Kept a A)).
split;[rewrite Mt by(apply Away;lia);exact L56|].
intros T8 br B;rewrite Mt in T8,B by(apply Away;lia);exact(B16 T8 br B).
Qed.
End Qalj.

Module Qalk.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qae Qak QN QT QU Qbf Qa0 QZ Qc5 QaK QaG QbL.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition hash_store(off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.

Local Lemma Ydmf {F}(s t:state 64 F)base digest ret:
Ya s(strlit "nd")base ->Ya s(strlit "hash")digest ->
w2n base+32<=dimword 64 ->
evaluate(YaAO guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0)))
(Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)=
(Some(panSem.Return ret),t))in Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&R1).
destruct(YcO _ _ _ _ _ _ R1)as(v&Put8&R2).
destruct(YcO _ _ _ _ _ _ R2)as(w&Put16&R3).
destruct(YcO _ _ _ _ _ _ R3)as(z&Put24&Exit).
pose proof(Ybd _ _ _(n2w 0)Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(YbH s u _(Const(n2w 0))_(n2w 0)Address eq_refl Put)as(_&Tag&_).
destruct(Ybj _ _ _ _ Put)as(Lu&_).
destruct(Ybj _ _ _ _ Put8)as(Lv&_).
destruct(Ybj _ _ _ _ Put16)as(Lw&_).
assert(U:Ya u(strlit "nd")base)by(unfold Ya;rewrite Lu;exact Nd).
assert(V:Ya v(strlit "nd")base)by(unfold Ya;rewrite Lv,Lu;exact Nd).
assert(W:Ya w(strlit "nd")base)by(unfold Ya;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn[loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(YbH u v _(Const(n2w 0))_(n2w 0) (Ybd _ _ _(n2w 8)U)eq_refl Put8)as(_&_&Keep8).
destruct(YbH v w _(Const(n2w 0))_(n2w 0) (Ybd _ _ _(n2w 16)V)eq_refl Put16)as(_&S16&Keep16).
destruct(YbH w z _ _ _ _(Ybd _ _ _(n2w 24)W)D Put24)as(_&_&Keep24).
rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _<-;split;[change(memory z base=panSem.Word(n2w 0))|change(memory z(base+n2w 16)%w=panSem.Word(n2w 0))].
- rewrite Keep24,Keep16,Keep8;[exact Tag| | |];
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- rewrite Keep24;[exact S16|];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.

Theorem Ydmg {F}(s t:state 64 F)base digest ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n Yz ->Ya s(strlit "hash")digest ->
evaluate(Yh guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args&pc&ls&rt&val&u&final& [= <-] &Look&Call&Tail& ->).
unfold lookup_code in Look;rewrite C,Yew in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdT st u(n2w 32)val C
eq_refl Call)as(addr&Hp&Room&High& -> &_&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(memory final base=panSem.Word(n2w 0) /\memory final(base+n2w 16)%w=panSem.Word(n2w 0)).
apply(Ydmf entry final base digest ret).
- apply YaS.
- apply Yat;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt Yz);lia.
- exact Tail.
Qed.
End Qalk.

Module Qall.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Qo9.
Import Parameters.
Import Qa75 Qa11 QaW9 Qalk.
Definition Ydmh {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->
ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0) /\memory s(ptr+n2w 16)%w=panSem.Word(n2w 0).

Theorem Ydmi {F} (s t:state 64 F)hp fp sp out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
Ydmh t out.
Proof.
intros M Ptr O E;unfold Yh in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&y&_&B& ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaG6 _ _ _ _ start y out(proj1 M)B)as(args&pc&ls&rt&v&z&_&L&Run&Rest).
set(input:=set_locals ls(dec_clock start))in*.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(YXr _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaFe _ _ _ _ input z v L(proj1 M)Run)as(tag&hash&len&total& ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y3N in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y51 _ _ _ _ _ _ _ Inline)as(w&x&sz&h& [= <-] &_&_& [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply Y3N in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y51 _ _ _ _ _ _ _ Empty)as(w&x&sz&h& [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as<-;contradiction. }
assert(C:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs&b&locals0&sh&val0&looked&a&_&DBL&DBR&Cont& ->).
rewrite C in DBL;pose proof(YaFl _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in*end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y3N in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(Y51 _ _ _ _ _ _ _ Hit)as(w&x&sz&h& [= <-] &_&_&H& -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as<-.
intros ptr Eq _;discriminate Eq. }
destruct(Ya8 _ _ _ _ _ _ _ _ Miss)as(argsH&pcH&lsH&rtH&node&alloc&final&Hargs&LH&Alloc&Ret& ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as<-.
destruct PostDB as(Map&_&P&Low&High).
assert(Code:code found=Yi)by exact(proj1 Map);rewrite Code in LH.
pose proof(YaG7 hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0) /\memory alloc(hp+n2w 16)%w=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP Yi(strlit "node_new_hashed")=Some
([(strlit "hash",One)],(Yh guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(Ydmg st alloc hp hash node
Code(proj1 P) (proj1(proj2 O))eq_refl Alloc)end. }
destruct Fresh as(-> &Room&Limit&_&Outside).
destruct(Y51 _ _ _ _ _ _ _ Ret)as(w&x&sz&h& [= <-] &X& [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as<-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End Qall.

Module Qalm.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaWW QaWY QaWU QaWM Qa7A Qa11 Qa18 Qa0n QaWK QaWJ QaVb QaVc QaVK QfR Q8i Qa0X Qav Qae Qad QQ QaO QaVI QyM Qo4 QaWB QN QT QU Qbf Qa0 QZ Qc5 QaD Qac QU5 Qay Qa75 QaWL QaP.

Import QalQ QRm Q0X.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import Qa7A QaWA Qa11 Qav Qae QQ QaO QyM QaL1 Qoc Qws QaVI QaWB QfD QZ Qo4 QT QaWL.
Import Ast.
Import QaWM QaSf QB7 Qal2 Qall QaWZ Qaeu QalL QSB QCz Qzv QVv QjO.
Theorem Ydmj {F}(s t:state 64 F)
(hp fp sp child:word 64)lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Yj6(w2n hp)live kinds ->holds(Ylz kinds live)(memory s) ->
holds(YLe lo hi kinds live)(memory s) ->YSQ s live kinds ->
evaluate(Yh guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->
exists next ks more,YaL t next fp sp/\YbI next fp sp/\
Yj6(w2n next)more ks/\holds(Ylz ks more)(memory t) /\
holds(YLe lo hi ks more)(memory t) /\YgC more child/\
(forall n,live n ->more n/\ks n=kinds n) /\Ycnw(w2n hp)live more/\YSQ t more ks/\
(forall n,more n ->~live n ->ks n=hashed_block).
Proof.
intros M Arena Order Layout Graph Values Extras Run.
destruct(Yb7I s t hp fp sp _ M Arena Order Run)as(Frame&Child).
pose proof(Ydmi s t hp fp sp _ M Arena Order Run)as TagC.
assert(Tag:forall ptr,_ ->ptr<>n2w 0 ->memory t ptr=panSem.Word(n2w 0))by(intros ptr E N0;exact(proj1(TagC ptr E N0))).
pose proof(Ydju s t hp live kinds Layout Extras Frame)as OldX.
pose proof Order as(HBase&HCap&_&_&_&HAl&_).
destruct(YaGA s t hp fp sp _ M Arena Order Run)
as(next&Grow&NextOrder&NextArena&_&Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+destruct Layout as(A&B);split;[intros n In;specialize(A n In);lia|exact B].
+exact(conj(Yco0 _ _ hp _ _ Layout Graph Frame)
(conj(YcnP _ _ hp lo hi _ _ Layout Values Frame)
(conj(or_introl eq_refl)(conj(fun n In=>conj In eq_refl)(conj(fun n In=>or_introl In)(conj OldX(fun n Mn Nn=>False_rect _(Nn Mn)))))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p&E&Fit)|(p&bytes&hash&E)];[injection E as<-;exact Fit|discriminate E]. }
destruct(Yco2(memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room
Graph Values Frame(Tag hp eq_refl Nonzero))as(Blocks&Structure&Payload).
exists next,(Yht kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+intros n In;split;[now left|].
unfold Yht;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit&_);specialize(Fit hp In);destruct(kinds hp);cbn[Ydl]in Fit;lia.
+split;[intros q[In| ->];[now left|right;lia]|].
pose proof NextOrder as(_&NHi&_).
split.
2:{ intros n[I| ->]NI;[contradiction|unfold Yht;destruct(decide(hp=hp));congruence]. }
apply(Ydjv t live kinds hp hashed_block OldX).
*intro In;destruct Layout as(Fit&_);specialize(Fit hp In);pose proof(YoT(kinds hp));lia.
*exact HAl.
*apply fresh_cache_domain;[exact HBase|lia|exact HAl].
*rewrite(proj2(TagC hp eq_refl Nonzero));cbn[theWord];change heapEnd with 33806089704;cbn;lia.
*exact Logic.I.
Qed.


Theorem Ydmk {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ywt s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays(memory s)top(frame::rest)kinds live ->
YnY s hp lo hi kinds live ->
Ya s YbJ top ->Ya s Ygv(n2w 2) ->Ya s(strlit "db")db ->
Ya s(strlit "slot")(n2w(Ycog frame)) ->
evaluate(snd Ylq,s)=(None,t) ->
(forall a,w2n sp<=w2n a ->a<>(top+n2w 80)%w ->memory t a=memory s a) /\
(forall child,Ya t Ygv(n2w 0) ->Ya t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(YaH9 s Mode)in Run.
assert(HpRange:w2n hp<=w2n Yz)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array&prev&_&Descriptor&_&_&_).
assert(Small:Ycog frame<Ycnq frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_&_&_& (Fits&_) &_);cbn;lia. }
destruct(YcoY s t hp fp sp db originals top rec_array n
(Ycnq frame)(Ycog frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee&mid&finish&value&input&size&Layout&DbC&Exit&InL&InH&
P&N&Call&Tail&Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in*.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in*.
assert(Code:code callee=Yi)by exact(eq_trans(f_equal(@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal(@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal(@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal(@globals _ _)Layout).
assert(Ptrs:YaL callee hp fp sp)by(unfold YaL;rewrite G;exact Arena).
destruct(YaGA callee mid hp fp sp value Map Ptrs Order Call)
as(next&Grow&NextOrder&Next&High&Choice).
assert(T:Ya enter YbJ top)
by(unfold Ya,enter,before,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];change(memory mid a=memory s a);rewrite<-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(YaHC enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_&Low&End&_);apply Yq;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_&Low&_);destruct NextOrder as(_&A&B&C&_);lia. }
destruct(Yb7I callee mid hp fp sp value Map Ptrs Order Call)as(Old&At).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
Ya finish key w ->Ya t key w).
{ intros key w Diff Arr W;rewrite Exit;apply YcJ;[congruence|apply YcJ;[congruence|exact W]]. }
split.
{ intros a A N80;rewrite Exit;change(memory finish a=memory s a);rewrite KeepMeta by exact N80;rewrite<-Mem;apply High;exact A. }
intros c T0 Rc.
destruct Choice as[(child&Result&ChildBound)|(p0&n0&hash&Result)].
- rewrite Result in R.
destruct(YaCf false enter finish top child(n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_&_&Child&_).
pose proof(Final(strlit "result")child ltac:(discriminate)ltac:(discriminate)Child)as Ct.
unfold Ya in Rc,Ct;rewrite Ct in Rc;injection Rc as<-.
destruct(At child Result)as[->| ->];[now left|right;lia].
- rewrite Result in Call.
destruct(Ycof callee mid input size p0 n0 hash Code P N Call)
as(ptr&len& -> & ->).
rewrite Result in R.
destruct(YaCf true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_&Md&_).
pose proof(Final Ygv _ ltac:(discriminate)ltac:(discriminate)Md)as Mt.
unfold Ya in T0,Mt;rewrite Mt in T0;injection T0 as T0;discriminate T0.
Qed.

Theorem Ydml {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ywt s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays(memory s)top(frame::rest)kinds live ->
YnY s hp lo hi kinds live ->YSQ s live kinds ->Yvk s(w2n hp)live kinds ->
Ya s YbJ top ->Ya s Ygv(n2w 2) ->Ya s(strlit "db")db ->
Ya s(strlit "slot")(n2w(Ycog frame)) ->
evaluate(snd Ylq,s)=(None,t) ->
exists next ks more descends,w2n hp<=w2n next/\
YaL t next fp sp/\YbI next fp sp/\
Ya t YbJ top/\Ya t Ygv(n2w(YaCe descends)) /\
witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\
active_witness_records t next lo hi ks more top(frame::rest) /\
separated_record_arrays(memory t)top(frame::rest)ks more/\
Ywt t db originals n lo hi/\
YnY t next lo hi ks more/\Ycoh t lo hi more descends/\
Ycnw(w2n hp)live more/\YUM s t hp/\(forall n0,live n0 ->ks n0=kinds n0) /\
Ya t(strlit "db")db/\(forall v,Ya s go_key v ->Ya t go_key v) /\YSQ t more ks/\Yvk t(w2n next)more ks/\
(forall L,Ywa s L live kinds ->Ywa t L more ks).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Extras Paths Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(YaH9 s Mode)in Run.
assert(HpRange:w2n hp<=w2n Yz)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array&prev&_&Descriptor&_&_&_).
assert(Small:Ycog frame<Ycnq frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_&_&_& (Fits&_) &_);cbn;lia. }
destruct(YcoY s t hp fp sp db originals top rec_array n
(Ycnq frame)(Ycog frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee&mid&finish&value&input&size&Layout&DbC&Exit&InL&InH&
P&N&Call&Tail&Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in*.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in*.
assert(Code:code callee=Yi)by exact(eq_trans(f_equal(@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal(@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal(@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal(@globals _ _)Layout).
assert(Ptrs:YaL callee hp fp sp)by(unfold YaL;rewrite G;exact Arena).
destruct(YaGA callee mid hp fp sp value Map Ptrs Order Call)
as(next&Grow&NextOrder&Next&High&Choice).
assert(T:Ya enter YbJ top)
by(unfold Ya,enter,before,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];change(memory mid a=memory s a);rewrite<-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(YaHC enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_&Low&End&_);apply Yq;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_&Low&_);destruct NextOrder as(_&A&B&C&_);lia. }
destruct(Yb7I callee mid hp fp sp value Map Ptrs Order Call)as(Old&_).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(Ycnv _ _ _ _ _ _ _ _ Chain Ceiling Seat(or_intror(or_intror eq_refl)))].
destruct(Ycnu top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)
as(Above&_);rewrite<-Mem;apply High;exact Above. }
assert(Incoming:YnY callee hp lo hi kinds live)by(unfold YnY;rewrite Mem;exact Forest).
destruct Incoming as(Blocks&Graph&Values).
assert(ExC:YSQ callee live kinds)by(unfold YSQ,YdR3,Ynf;rewrite Mem;exact Extras).
pose proof Order as(_&_&_&_&_&HpAl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dc&_&Bc&_).
assert(PathC:Yvk callee(w2n hp)live kinds).
{ intros q Q Pb;destruct(Paths q Q Pb)as(key&len&P1&P2&Sl&Dj);exists key,len;rewrite Mem.
split;[exact P1|split;[exact P2|split;[|exact Dj]]].
destruct Sl as[Z|(Kf&Pre)];[now left|right;split;[exact Kf|]].
intros q0 Q0;destruct(Pre q0 Q0)as(w&Lw&Sw);exists w;split;[|exact Sw].
unfold Yhn,mem_load_byte in*;assert(BL:be callee=be s)by(pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact X).
rewrite Mem,(proj2 Map),BL,<-(proj2 M);exact Lw. }
assert(Outcome:exists ks more descends,YnY mid next lo hi ks more/\YSQ mid more ks/\Yvk mid(w2n next)more ks/\
(forall q,more q ->~live q ->~Yug(ks q)) /\
(forall n0,live n0 ->more n0/\ks n0=kinds n0) /\Ycnw(w2n hp)live more/\
Ya finish YbJ top/\Ya finish Ygv(n2w(YaCe descends)) /\
Ycoh finish lo hi more descends/\
globals finish=globals mid/\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child&Result&ChildBound)|(p0&n0&hash&Result)].
- rewrite Result in Call,R.
destruct(Ydmj callee mid hp fp sp child lo hi kinds live
Map Ptrs Order Blocks Graph Values ExC Call)
as(end_heap&ks&more&Ptr&_&NewBlocks&NewGraph&NewValues&Live&Monotone&Growth&XMid&HashNew).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as<-.
destruct(YaCf false enter finish top child(n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop&Md&Child&Global&Ch&_).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|split;[exact XMid|split;[intros q Q Pb;destruct(classical_dec(live q))as[Lq|Nq];[exact(YdlH callee mid hp next live kinds more ks PathC Blocks HpAl Grow Dc Bc Old Growth(fun n0 H=>proj2(Monotone n0 H))q Lq Pb)|rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E]|]]].
split;[intros q Q Nq Pb;rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(Ycof callee mid input size p0 n0 hash Code P N Call)
as(ptr&len& -> & ->).
destruct(Bounds ptr len hash Result)as(L&H).
rewrite Result in R.
destruct(YaCf true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop&Md& (CurP&CurN) &Global&Ch&_).
exists kinds,live,true;split;[|split;[exact(Ydju callee mid hp live kinds Blocks ExC Old)|split;[intros q Q Pb;exact(YdlH callee mid hp next live kinds live kinds PathC Blocks HpAl Grow Dc Bc Old(fun n0 H=>or_introl H)(fun n0 H=>eq_refl)q Q Pb)|]]].
+split.
*destruct Blocks as(Fit&Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
*exact(conj(Yco0 _ _ hp _ _ Blocks Graph Old)
(YcnP _ _ hp lo hi _ _ Blocks Values Old)).
+split;[intros q Q Nq;contradiction|split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks&more&descends& (LayoutMid&GraphMid&ValuesMid) &XMid&PathMid&NewNP&
Extends&NewAbove&FinalTop&Md&Payload&Global&Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
Ya finish key w ->Ya t key w).
{ intros key w Diff Arr W;rewrite Exit;apply YcJ;[congruence|apply YcJ;[congruence|exact W]]. }
assert(NextT:YaL t next fp sp).
{ rewrite Exit;change(YaL finish next fp sp);unfold YaL;rewrite Global;exact Next. }
assert(Owned:Ywt t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
refine(Yclx s t db originals n lo hi hp Db(proj1 Arena)
_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(Ycly s t originals hp n lo hi DbSize
(proj2(Yclu s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(Ycns s t hp next lo hi kinds live ks more
top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(Ycnz s t hp lo hi kinds live ks more top(frame::rest)
Records Separated NewAbove(fun j J=>proj2(Extends j J))KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(YnY finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(Yco0 _ _ next _ _ LayoutMid GraphMid KeepNew)
(YcnP _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold Ya;rewrite(QaP.Ybk(strlit "db")YaH8 eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ split;[intros v V;unfold Ya;rewrite(QaP.Ybk go_key YaH8 eq_refl s t None Run Logic.I);exact V|].
split;[apply(Ydju mid t next more ks LayoutMid XMid);intros a Below;rewrite Exit;exact(KeepNew a Below)|].
pose proof NextOrder as(_&_&_&_&_&NAl&_).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw&_&Bw&_).
split.
{ intros q Q Pb;apply(YdlH mid t next next more ks more ks PathMid LayoutMid NAl(N.le_refl _));
[rewrite Dw,Dc,(proj2 Map),(proj2 M);reflexivity|rewrite Bw,Bc;pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact(eq_sym X)|intros a Below;rewrite Exit;exact(KeepNew a Below)|intros n0 H;now left|intros n0 H;reflexivity|exact Q|exact Pb]. }
intros L Ab.
assert(AbC:Ywa callee L live kinds)by(unfold Ywa;rewrite Mem;exact Ab).
assert(AbM:Ywa mid L more ks).
{ intros q Q Pb key len K Lq a A;destruct(classical_dec(live q))as[Lv|Nv].
- exact(YdlU callee mid hp L live kinds ks AbC Blocks Old(fun n0 H=>proj2(Extends n0 H))q Lv Pb key len K Lq a A).
- exfalso;exact(NewNP q Q Nv Pb). }
assert(KeepT:forall a,w2n a+8<=w2n next ->memory t a=memory mid a)by(intros a0 B0;rewrite Exit;exact(KeepNew a0 B0)).
intros q Q Pb key len K Lq a A;exact(YdlU mid t next L more ks ks AbM LayoutMid KeepT(fun n0 _=>eq_refl)q Q Pb key len K Lq a A). }
destruct descends.
+destruct Payload as(p&n0&CurP&CurN&L&H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+destruct Payload as(child&Returned&Live);exists child;split.
*apply Final;[discriminate|discriminate|exact Returned].
*exact Live.
Qed.
End Qalm.

Module Qaln.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaWT QaWZ QaWn QaWM QaWc QaWL QaWd QaVb QaWK Qa1J QcK Qa0Y Q8i QfR Qa0X Qav Qae Qa0Z Qa0n Qa18 Qad QyM Qo4 QU QaP Qbf QQ Qa75 QbL Qa0.

Open Scope N_scope.


Import QaWo Qa1J QalG QalP Qalj Qalm QalM Qali Qal2 QaSf Qa1D QKJ Qa6z.
Local Opaque evaluate.




Local Lemma witness_database_rows_fit {F}(s:state 64 F)db arr n lo hi end_db:
YMC s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_&_&_&_&_&_&_&Fit&_);exact Fit. Qed.

Lemma Ydmm m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ&_);cbn in A;contradiction.
- destruct A as(NZ&_);cbn in B;contradiction.
- destruct A as(_&_&_&Ff&prev&L&Ta);destruct B as(_&_&_&Fg&prev' &L' &Tb).
rewrite L in L';injection L' as<-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_&T2&_);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_&T2&_);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii&_&Ci);destruct Fg as(Ij&_&Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
End Qaln.

Module Qalo.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa10 Q7v Qjr QaWb QaWc QaWd QaWL QaWK Q8i Qa0X QfR Qav Qae QaWM QyM Qo4 QaD Qbf Qa0 QU QQ.
Import finite_map.
Import panSem.
Import QaWh QaWm QfR Qav Qae Qa0X QaWM QaWc QaWL QaWd QaWK QyM Qo4 QaWZ QaD QU QaP QQ Qaw QaZ QaWe QaWn Qal2 QalG QalO QalM QaSf Q8i QKJ Qa10 QaWb QZ Qws Qoc Qaeu QalP QalR QalL QSB Qa1E QalQ QRm Q0X.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Ydmn {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ top ->Ya s Ygv(n2w 0) ->
Ya s(strlit "result")child ->YgC live child ->
Ya s(strlit "db")db ->Ya s go_key(n2w 1) ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
YnY s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays(memory s)top(frame::rest)kinds live ->
YMC s db arr n lo hi end_db ->
YM0 0(w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
Ydl5 s top(frame::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->
Yvk s(w2n hp)live kinds ->record_paths s top(frame::rest)(w2n hp)live kinds ->
evaluate(snd Ylq,s)=(None,t) ->
exists next parent frames mode ks more,
w2n hp<=w2n next/\YaL t next fp sp/\YbI next fp sp/\
Ya t YbJ parent/\Ya t Ygv(n2w mode) /\
Ya t(strlit "db")db/\Ya t go_key(n2w 1) /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames/\
YnY t next lo hi ks more/\
active_witness_records t next lo hi ks more parent frames/\
separated_record_arrays(memory t)parent frames ks more/\
YMC t db arr n lo hi end_db/\
YM0 0(w2n end_db)ks more/\
((mode=0/\exists node,Ya t(strlit "result")node/\YgC more node) \/
(mode=2/\exists f tail,frames=f::tail/\Ya t(strlit "slot")(n2w(Ycog f)))) /\
Ydl5 t parent frames mode more ks hi/\
Yvk t(w2n next)more ks/\record_paths t parent frames(w2n next)more ks/\
(forall L,L<=w2n hp ->Ywa s L live kinds ->record_above s top(frame::rest)L ->
Ywa t L more ks/\record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Asm NZ HiE Paths RecP Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(DomT&_&BeT&_).
pose proof Chain as ChainC.
destruct(YdlQ s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)
as(entry&last&Arm&Exit&Map&Ptrs&Ch&Trees&Records' &Sep&Owned' &Locals&WritesE&AboveE).
destruct(evaluate_invariants _ _ _ _ Arm)as(DomA&_&BeA&_).
assert(DomL:memaddrs t=memaddrs last)by(rewrite Exit;reflexivity).
assert(BeL:be t=be last)by(rewrite Exit;reflexivity).
assert(MemL:memory t=memory last)by(rewrite Exit;reflexivity).
assert(DomE:memaddrs entry=memaddrs s)by(rewrite<-DomA,<-DomL;exact DomT).
assert(BeE:be entry=be s)by(rewrite<-BeA,<-BeL;exact BeT).
pose proof(w2n_lt hp)as HpL.
destruct(Ydle s entry hp live kinds(proj1 Forest)WritesE)as(ExE&HdE).
pose proof(Ydlc s entry(w2n hp)live kinds HpL DomE BeE ExE HdE Paths)as PathsE.
pose proof(Ydld s entry(w2n sp)top(frame::rest)(w2n hp)live kinds ChainC HpL RecP DomE BeE ExE(fun a A _ _ _=>AboveE a A))as RecPE.
assert(ExL:forall fl lv kd a,memory t a<>memory last a ->YvT lv kd a \/fl<=w2n a)
by(intros fl lv kd a Cg;exfalso;apply Cg;rewrite MemL;reflexivity).
assert(ToT:forall fl lv kd,fl<dimword 64 ->Yvk last fl lv kd ->Yvk t fl lv kd).
{ intros fl lv kd Cap Pl;apply(Ydlc last t fl lv kd Cap DomL BeL(ExL fl lv kd));[|exact Pl].
intros;rewrite MemL;split;reflexivity. }
assert(ToR:forall fl lv kd pa fs,fl<dimword 64 ->witness_chain(memory last)(w2n sp)scratchEnd pa fs ->
record_paths last pa fs fl lv kd ->record_paths t pa fs fl lv kd).
{ intros fl lv kd pa fs Cap Cl Rl;apply(Ydld last t(w2n sp)pa fs fl lv kd Cl Cap Rl DomL BeL(ExL fl lv kd)).
intros;rewrite MemL;reflexivity. }
assert(AsmE:Ydl5 entry top(frame::rest)0 live kinds hi).
{ destruct Asm as(XS&RecS&DupS&ResS).
pose proof(Ydl4(memory s)(memory entry)(w2n sp)top(frame::rest)ChainC(fun a A _ _ _=>AboveE a A))as Cells.
destruct(Ydl3 _ _ _ _ hi Cells RecS)as(RecE&BrsE).
split;[exact(YdlR s entry hp live kinds(proj1 Forest)XS WritesE)|split;[exact RecE|split;[rewrite BrsE;exact DupS|]]].
intros _ r R;pose proof(Locals(strlit "result")child ltac:(discriminate)Child)as CE.
unfold Ya in R,CE;rewrite CE in R;injection R as<-;rewrite BrsE;exact(ResS eq_refl child Child). }
assert(Final:forall name w,name<>strlit "hash" ->Ya last name w ->Ya t name w).
{ intros name w Ne W;rewrite Exit;apply YcJ;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,
active_witness_records last heap lo hi ks more parent frames ->
active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(Ycns last t heap heap lo hi ks more ks more parent frames Recorded);
[reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:YMC last db arr n lo hi end_db ->
YMC t db arr n lo hi end_db).
{ intros H;apply(Ycp0 last t db arr n lo hi end_db H);
[rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(CE:forall L,Ywa s L live kinds ->Ywa entry L live kinds).
{ intros L Ab nd In Pb kx lx Kx Lx ax Ax;rewrite(proj1(HdE nd In Pb))in Kx;rewrite(proj2(HdE nd In Pb))in Lx;exact(Ab nd In Pb kx lx Kx Lx ax Ax). }
assert(RAE:forall L,record_above s top(frame::rest)L ->record_above entry top(frame::rest)L).
{ intros L RA;exact(YdlV s entry(w2n sp)top(frame::rest)L ChainC RA(fun a A _ _ _=>AboveE a A)). }
assert(CL:forall L lv kd,Ywa last L lv kd ->Ywa t L lv kd)
by(intros L lv kd C0;unfold Ywa;rewrite MemL;exact C0).
assert(RL:forall L pa fs,witness_chain(memory last)(w2n sp)scratchEnd pa fs ->record_above last pa fs L ->record_above t pa fs L)
by(intros L pa fs C0 R0;exact(YdlV last t(w2n sp)pa fs L C0 R0(fun a _ _ _ _=>f_equal(fun m=>m a)MemL))).
rewrite(YaFt s top Mode Top(proj1 Chain))in Run.
assert(Db':Ya t(strlit "db")db).
{ unfold Ya;rewrite(QaP.Ybk(strlit "db")YaFr eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':Ya t go_key(n2w 1)).
{ unfold Ya;rewrite(QaP.Ybk go_key YaFr eq_refl s t None Run Logic.I).
exact Go. }
assert(T:Ya entry YbJ top)by exact(Locals YbJ top ltac:(discriminate)Top).
assert(Md:Ya entry Ygv(n2w 0))by exact(Locals Ygv(n2w 0)ltac:(discriminate)Mode).
assert(R:Ya entry(strlit "result")child)by exact(Locals(strlit "result")child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(YdlM entry last hp fp sp top child db arr end_db n lo hi
rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End AsmE HiE Arm)
as(parent&Rise&A&O&P&Mode' &Result&C&New&Active&S&Database&Disjoint&XL).
destruct(Ydla entry last hp fp sp top child lo hi rest kinds live Map Ptrs Order T R Live Ch Trees PathsE RecPE Arm)as(PT&RT&CT).
pose proof Ch as(_&LowE&_&_&saved&LinkE&_).
destruct(YaHj entry last hp fp sp top saved Map Ptrs Order T LinkE LowE Arm)as(PS&_).
assert(PE:parent=saved)by(unfold Ya in P,PS;rewrite P in PS;injection PS as E;exact E).
subst parent;rewrite LinkE in RT;cbn[theWord]in RT.
exists(Yab hp(n2w 56)),saved,rest,0,(Yht kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
split;[left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]]|].
split;[apply(YdlS last t saved rest 0 _ _ hi XL);[rewrite Exit;reflexivity|]|].
{ intros _ r Rt;pose proof(Final(strlit "result")hp ltac:(discriminate)Result)as Ht;unfold Ya in Rt,Ht;rewrite Ht in Rt;injection Rt as<-;exact Result. }
split;[exact(ToT _ _ _(w2n_lt _)PT)|split;[exact(ToR _ _ _ _ _(w2n_lt _)C RT)|]].
intros L _ Ab RA;destruct(CT L(CE L Ab)(RAE L RA))as(C1&R1);rewrite LinkE in R1;cbn[theWord]in R1.
exact(conj(CL _ _ _ C1)(RL _ _ _ C R1)).
- destruct(YdlP entry last hp fp sp top child db arr end_db n lo hi
slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End AsmE NZ HiE Arm)
as(parent&frames&mode&P&Mode' &A&C&New&Active&S&Database&Cases&XB).
destruct(Ydlg entry last hp fp sp top child lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Hi PathsE RecPE Arm)as(PT&CB&RF).
pose proof(ToT _ _ _ HpL PT)as PT'.
pose proof(ToR _ _ _ _ _ HpL C(proj1(RF parent frames P C)))as RT'.
assert(CT':forall L,L<=w2n hp ->Ywa s L live kinds ->record_above s top(BranchFrame slot::rest)L ->
Ywa t L live kinds/\record_above t parent frames L).
{ intros L _ Ab RA;exact(conj(CL _ _ _(CB L(CE L Ab)))(RL _ _ _ C(proj2(RF parent frames P C)L(RAE L RA)))). }
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> &node&Node&In)|(-> &j&Frames&Slot)].
+split;[left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]]|].
split;[apply(YdlS last t parent frames 0 _ _ hi XB);[rewrite Exit;reflexivity|]|exact(conj PT'(conj RT' CT'))].
intros _ r Rt;pose proof(Final(strlit "result")node ltac:(discriminate)Node)as Ht;unfold Ya in Rt,Ht;rewrite Ht in Rt;injection Rt as<-;exact Node.
+split;[right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|apply Final;[discriminate|exact Slot]]]|].
split;[apply(YdlS last t parent frames 2 _ _ hi XB);[rewrite Exit;reflexivity|intro E;discriminate E]|exact(conj PT'(conj RT' CT'))].
Qed.
End Qalo.

Module Qalp.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qav Qae Qaw QZ Qa14 Qa17 Qa77 Qa1A Qdt Qa16 Qo9 Qa6 Qjr QaWI Qwl Qa75 QaKN Q7v QaWJ Qalh.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma descriptor_field_write {F}(s t:state 64 F)q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(Yv0 q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(YaAU s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YTz;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma length_field_write {F}(s t:state 64 F)q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
(forall old,offset_value writes 56 old=panSem.Word len) ->
store_trace s q(Yv0 q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAU s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YTz;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma Ydmo {F}(s t:state 64 F)q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
(forall old,offset_value writes 64 old=panSem.Word len) ->
store_trace s q(Yv0 q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 64)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAU s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YTz;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma Ydmp {F}(s t:state 64 F)q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
(forall old,offset_value writes 72 old=panSem.Word len) ->
store_trace s q(Yv0 q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 72)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAU s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YTz;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Theorem Ydmq {F}(s t:state 64 F)hp fp sp arr ptr len path plen flag lo hi out:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
YuF s arr 2 lo hi ->
evaluate(YaH4,s)=(Some(panSem.Return out),t) ->
exists q,out=Yv0 q/\Ycnm t q arr 2 lo hi/\
memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len/\
memory t(q+n2w 64)%w=panSem.Word path/\memory t(q+n2w 72)%w=panSem.Word plen.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(Yb7A s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall(z u:state 64 F)q,
let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in
w2n q+88<=dimword 64 ->
evaluate(Y5b(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yv0 q/\
(memory u(q+n2w 24)%w=panSem.Word arr/\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len/\
memory u(q+n2w 64)%w=panSem.Word path/\memory u(q+n2w 72)%w=panSem.Word plen) /\
forall a,Yxa q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec")q/\Ya entry(strlit "arr")arr/\
Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len/\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption||reflexivity).
destruct Keys as(Q&A&Ps&Ns&Word).
destruct(YaAd entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val&_&Tag&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q(YaAW arr ptr len path plen)arr _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAY _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail).
- split;[exact Tag|].
split;[exact(length_field_write entry u q(YaAW arr ptr len path plen)len _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAY _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail)|].
split;[exact(Ydmo entry u q(YaAW arr ptr len path plen)path _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAY _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail)|].
exact(Ydmp entry u q(YaAW arr ptr len path plen)plen _ out
ltac:(repeat constructor)ltac:(reflexivity) (YaAY _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail). }
destruct(YaHL(strlit "rec")s t hp fp sp out _ C Ptr O Ready Run)
as(q&u&Val&Mem& (Field&Tag&Len56&K64&K72) &_).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag(conj Len56(conj K64 K72)))]].
- rewrite Mem;exact Field.
- exact(Ycnl s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qalp.

Module Qalq.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QpJ QcX QaT QaVH QaSj QaDb QaKx QaSx QaSo Qaet Qaeu QaKF QaCu QaSf QaSg QaSh Qa8G QB7 QaWC QaWD QDP Q0r QaWG Qa7g Qa0b Qo9 QrC QaWH Qa78 Qa17 Qhq Qa14 Qa1D Qa6z Qa1C Qa6 Qa1B Qa1A Qa79 Qa19 Qa16 Qak Qwl QaWI QaG QaK QaWW QaWY QaWU QaWJ QaVc QaVK QN Qc5 Qac QU5 Qay QaWe QaWh QaWm Qa10 Qaw QaWc Qa0Z Qa0n QaP Qbf Qa75 QbL Qa0Y QcK Qa1J Qa0X Q8i QfR QaWd QaWK Qeg Qa0 QaD Qiw Qa18 QaZ Qa7A QaWA Qa11 QaO QaL1 Qoc Qws QaVI QaWB QfD QaWP Qm1 QaWs QaWO QaNI QaNL QaNM QaVb Qav Qae QT QU QQ QyM Qah QaWw.

Import QaWu QaWN Qo4 QaWL QaS Qad QZ QaWE QaWS QaWT QaWZ QaWn QaWo QaWp QaWM QaWx QaWt QaWv QBy QalQ QRm Q0X.
Open Scope N_scope.
Import QaWS Qa1D Qa6z Qa1C Qa6 Qa18 Qa1B Qa1A Qa0X QaWK QaWJ Qa1J QfR Q8i Qa0Z Qav Qae Qa79 Qa19 Qa16 QaWM QaWB QaVI QaO QyM Qo4 QaVb QaVc Qad QZ QT QQ QN QU QaD Qa0 Qak Qa75 Qwl QaWI Qbf QaG QaK QbL QaWL Qal2 Qali QalL QSB Qalj Qalp QalR Qa77 Q0X QCz Q3g QalJ QalK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->Yj6 hp live kinds ->Yj6 upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:
Yj6(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\Yht kinds base kind node=kinds node.
Proof.
intros(Fit&_)Grow n In;split;[left;exact In|].
unfold Yht;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Ydl]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=Ycni.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:
FLOOKUP Yi(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(Yh guestFn_rlp_list_to_slices,
(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with|- (if ?test then _ else _)=_=>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.
Local Lemma Ydmr(m:Yyy)q f g:
YMl m q f ->YMl m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YMl];try reflexivity.
- intros A(_&B&_);rewrite A in B;discriminate B.
- intros(_&A&_)B;rewrite A in B;discriminate B.
- intros(I&_&A) (J&_&B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Theorem Ydms {F}(s t:state 64 F)
(hp fp sp input size:word 64)lo hi kinds live out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
YnY s hp lo hi kinds live ->YSQ s live kinds ->Yvk s(w2n hp)live kinds ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next ks more,Yo t next/\w2n hp<=w2n next/\
YnY t next lo hi ks more/\
(forall n,live n ->more n/\ks n=kinds n) /\
Ycnw(w2n hp)live more/\
YcoL t next lo hi ks more out/\YSQ t more ks/\Yvk t(w2n next)more ks/\
(forall L,L<=w2n hp ->Ywa s L live kinds ->Ywa t L more ks) /\
(forall q,out=Yv0 q ->YMl(memory t)q ExtensionFrame ->exists key len,
memory t(q+n2w 64)%w=panSem.Word key/\memory t(q+n2w 72)%w=panSem.Word len/\
(len=n2w 0 \/Yx2 t key len(w2n next)) /\Yij(YKO key(w2n len))(YvT more ks) /\
(forall a,YKO key(w2n len)a ->w2n hp<=w2n a)).
Proof.
intros M Arena Order P N Low High Upper(Layout&Graph&Values)Extras Paths Run.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&BeR&_).
pose proof(Yb7E s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(Ydju s t hp live kinds Layout Extras Keep)as OldX.
pose proof Order as(HBase&HCap&_&_&_&HAl&_).
assert(Below:forall n,live n ->w2n n+Ydl(kinds n)<=w2n hp)by exact(proj1 Layout).
pose proof(Yco0 _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(YcnP _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(YdlJ s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty&End)|(count&entry&final&Map&Pointers&ArenaOrder&Size&Arr&Rows&Pe&Ne&BeE&Mem&G&Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[left;exists(n2w 0);split;[exact Empty|left;reflexivity]|split;[exact OldX|]].
split;[intros q Q Pb;exact(YdlH s t hp hp live kinds live kinds Paths Layout HAl(N.le_refl _)DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|].
split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(YdlU s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|].
intros q0 Hq _;rewrite Empty in Hq;unfold Yv0 in Hq;discriminate Hq. }
destruct Case as[(-> &Pair)|(-> &Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=Yab hp(n2w 32))in*.
destruct(YdlE entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm&end_arm&base&path&plen&flag&MappedArm&PtrArm&OrderArm&GrowArm&
OldCells&A&Ps&Ns&Compact&GArm&MArm&Arm&PathEq&PathFit&PathNib&BeArm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(Ycnl entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(YaH5 arm end_arm out Arm)as[Leaf|Extension].
+destruct(YdlG arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia)Compact Ps Ns Leaf)
as(ptr&len&Answer&Value&Length&L&H&Tag&Cache16&K32&K40&LeafOld&LeafDom&LeafBe).
destruct(YaH7 arm end_arm base fp sp path plen flag input size out MappedArm
PtrArm OrderArm Compact Ps Ns Leaf)as(_&Room&Next&ONext&_).
set(next:=Yab base(n2w 64))in*.
set(ks:=Yht kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(Yco1(memory t)(memory t)base(w2n next)lo hi kinds live leaf_block
(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem,MArm;exact Tag)Logic.I
(YcnR(memory t)base lo hi ptr len
ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))
as(New&NewGraph&NewValue).
exists next,ks,more;split;[unfold Yo;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
split;[left;exists base;split;[exact Answer|right;right;reflexivity]|].
pose proof OrderArm as(BLo&_&_&_&_&BAl&_);pose proof ONext as(_&NHi&_).
split.
2:{ split;[|split;[|intros q0 Hq _;rewrite Answer in Hq;unfold Yv0 in Hq;discriminate Hq]].
2:{ intros Lb LeL Ab q[Q| ->]Pb kx lx Kx Lq ax Ax.
- refine(YdlU s t hp Lb live kinds(Yht kinds base leaf_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold Yht;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YoT(kinds base));lia|reflexivity].
- rewrite Mem,MArm,K32 in Kx;injection Kx as<-;rewrite Mem,MArm,K40 in Lq;injection Lq as<-.
pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path/\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
pose proof(YdlT path plen(w2n hp)ax HA8(proj1 Fit)(proj2 Fit)Ax);lia. }
pose proof OrderArm as(_&_&_&_&_&BAl2&_).
assert(MemT:forall a,memory t a=memory end_arm a)by(intro a;rewrite Mem,MArm;reflexivity).
intros q[Q| ->]Pb.
-- apply(YdlH s t hp next live kinds(fun n=>live n \/n=base)(Yht kinds base leaf_block)Paths Layout HAl ltac:(lia)DomR BeR Keep);
[intros r[R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold Yht;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YoT(kinds base));lia|reflexivity]|exact Q|exact Pb].
-- exists path,plen;split;[rewrite MemT;exact K32|split;[rewrite MemT;exact K40|split]].
++right;split;[subst path;lia|].
apply(YdlF arm t path(w2n plen)base);
[rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|
intros a A0;rewrite MemT;exact(LeafOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
++subst path;apply(YdlI list_end plen base live kinds _ _ hp);[lia|lia|exact Layout|exact HAl|intros r[R| ->];[now left|now right]|].
intros r R;try unfold ks;try unfold more;unfold Yht;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YoT(kinds base));lia|reflexivity]. }
apply(Ydjv t live kinds base leaf_block OldX).
*intro Lb;pose proof(Below base Lb);pose proof(YoT(kinds base));lia.
*exact BAl.
*apply fresh_cache_domain;[exact BLo|lia|exact BAl].
*rewrite Mem,MArm,Cache16;cbn[theWord];change heapEnd with 33806089704;change scratchStart with 2952790016 in HCap;lia.
*exact Logic.I.
+destruct(Ycnp arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record&Answer&Record&_).
destruct(YaHR arm end_arm base fp sp(n2w 0)[]hp input size path plen
(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)
as((fresh&Ret&_&_&_&End&_&Fields&_) &_).
rewrite Answer in Ret;unfold Yv0 in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold Yo;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)(conj Structure Payload))|
split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[|split;[exact OldX|split;[intros q Q Pb;exact(YdlH s t hp base live kinds live kinds Paths Layout HAl ltac:(lia)DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|
split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(YdlU s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|]]]].
2:{ intros q0 Hq _.
destruct(Ydmq arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out
(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(q1&A1&_&_&_&K64&K72).
rewrite Hq in A1;unfold Yv0 in A1;injection A1 as E;rewrite<-E in K64,K72.
pose proof(Yb7A arm end_arm base fp sp hp input size path plen(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm A Ps Ns Compact Extension)as ArmOld.
pose proof OrderArm as(_&_&_&_&_&BAl2&_).
exists path,plen;split;[rewrite Mem,MArm;exact K64|split;[rewrite Mem,MArm;exact K72|split]].
- right;split;[subst path;lia|].
apply(YdlF arm t path(w2n plen)base);
[rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|
intros a A0;rewrite Mem,MArm;exact(ArmOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
- split;[subst path;apply(YdlI list_end plen base live kinds live kinds hp);[lia|lia|exact Layout|exact HAl|intros r R;now left|intros r R;reflexivity]|].
intros a A0;pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path/\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
exact(YdlT path plen(w2n hp)a HA8(proj1 Fit)(proj2 Fit)A0). }
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
*unfold Ycnm,YuF,descriptor in*;rewrite Mem,MArm;exact Record.
*split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=Yab hp(n2w 272))in*.
change(w2n hp+272<=w2n base)in Size.
destruct(Ycno entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record&Answer&Record&Link&Tag&Zeros).
destruct(YaHO entry final base fp sp(n2w 0)[]hp input size out Map Pointers
ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh&Ret&_&_&_&End&ONext&Fields&_) &_).
rewrite Answer in Ret;unfold Yv0 in Ret;injection Ret as Match;subst fresh.
set(next:=Yab base(n2w 176))in*.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(YaHU base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:YHq(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold Ynf,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(Yco1(memory t)(memory t)base(w2n next)lo hi kinds live branch_block
(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem;exact Tag)NextEdges(YcnS _ _ _ _ Zero))
as(New&NewGraph&NewValue).
exists next,(Yht kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold Yo;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
split.
2: { pose proof ONext as(_&NHi&_).
assert(BAl:aligned 3 base)by(unfold base,Yab;apply aligned_align).
assert(Bnz:base<>n2w 0)by(intro Z;rewrite Z in Size;change(w2n(n2w 0:word 64))with 0 in Size;lia).
split.
2:{ split;[|split;[|intros q0 Hq Ff;rewrite Answer in Hq;unfold Yv0 in Hq;injection Hq as E;subst q0;
exact(match Ydmr(memory t)record ExtensionFrame(BranchFrame 0)Ff ltac:(rewrite Mem;exact Fields)with eq_refl=>Logic.I end)]].
2:{ intros Lb _ Ab q[Q| ->]Pb kx lx Kx Lq ax Ax.
- refine(YdlU s t hp Lb live kinds(Yht kinds base branch_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold Yht;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YoT(kinds base));lia|reflexivity].
- exfalso;unfold Yht in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
intros q[Q| ->]Pb.
- apply(YdlH s t hp next live kinds(fun n=>live n \/n=base)(Yht kinds base branch_block)Paths Layout HAl ltac:(lia)DomR BeR Keep);
[intros r[R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold Yht;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YoT(kinds base));lia|reflexivity]|exact Q|exact Pb].
- exfalso;unfold Yht in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
apply(Ydjv t live kinds base branch_block OldX).
*intro Lb;pose proof(Below base Lb);pose proof(YoT(kinds base));lia.
*exact BAl.
*apply fresh_cache_domain;[lia|lia|exact BAl].
*rewrite Mem;replace 16 with(8*2)by lia;rewrite Zeros by lia;cbn[theWord];change heapEnd with 33806089704;cbn;lia.
*intros j J;unfold Ynf,slot_address;rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;cbn[theWord];intro E;apply Bnz;symmetry;exact E. }
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+unfold Ycnm,YuF,descriptor in*;rewrite Mem;exact Record.
+split.
*exists base;split;[right;reflexivity|split;[unfold Yht;destruct(decide _);congruence|rewrite Mem;exact Link]].
*split;[rewrite Mem;exact Fields|].
intros q[Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
Import asm.
Local Lemma decode_arm_shape:
YaHd=DecCall(strlit "d") (Comb[One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")]decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:
FLOOKUP Yi(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(Yh guestFn__decode_step,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame(m:Yyy)q f g:
YMl m q f ->YMl m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YMl];try reflexivity.
- intros A(_&B&_);rewrite A in B;discriminate B.
- intros(_&A&_)B;rewrite A in B;discriminate B.
- intros(I&_&A) (J&_&B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F)q top frame name w:
name<>YbJ ->name<>strlit "slot" ->name<>Ygv ->
FLOOKUP(locals s)(strlit "d")=Some(Yv0 q) ->
YMl(memory s)q frame ->w2n q+88<=dimword 64 ->
Ya s YbJ top ->Ya s name w ->
evaluate(YaAD,s)=(None,t) ->Ya t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(Ya4 _ _ _ _ Run)as(u&Link&More).
destruct(Ya4 _ _ _ _ More)as(v&PutTop&More').
destruct(Ya4 _ _ _ _ More')as(z&Select&PutMode).
destruct(Ybj _ _ _ _ Link)as(L&_).
destruct(YcX _ _ _ _ PutTop)as(value&Value& ->).
cbn[eval]in Value;rewrite L,D in Value;injection Value as<-.
set(entry:=set_var YbJ(ValWord q)u)in*.
assert(T:Ya entry YbJ q)by apply YaS.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn[set_var set_locals memory].
assert(Addr:eval s(Op asm.Add[YaAC;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaAC eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(YbH s u _(Var Local YbJ)q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
assert(Fields':YMl(memory entry)q frame).
{ destruct frame;cbn[YMl]in*;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(YaAG entry z q frame T Fields' Select)in PutMode.
destruct(YcX _ _ _ _ PutMode)as(value&_& ->).
apply(Yat _ Ygv value name w ltac:(congruence)).
apply(Yat _(strlit "slot") (ValWord(YaAF frame))name w ltac:(congruence)).
unfold entry;apply(Yat _ YbJ(ValWord q)name w ltac:(congruence)).
unfold Ya in*;rewrite L;exact W.
Qed.
Theorem Ydmt {F}(s t:state 64 F)
(hp fp sp db originals top input size:word 64)n lo hi frames kinds live:
Yzl s hp fp sp top frames 1 ->
Ywt s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays(memory s)top frames kinds live ->
YnY s hp lo hi kinds live ->YSQ s live kinds ->Yvk s(w2n hp)live kinds ->record_paths s top frames(w2n hp)live kinds ->
Ya s(strlit "db")db ->
Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd Ylq,s)=(None,t) ->
exists next scratch top' frames' mode ks more,
w2n hp<=w2n next/\Yzl t next fp scratch top' frames' mode/\
Ywt t db originals n lo hi/\
active_witness_records t next lo hi ks more top' frames' /\
separated_record_arrays(memory t)top' frames' ks more/\
YnY t next lo hi ks more/\
Ycnw(w2n hp)live more/\YUM s t hp/\
(forall n0,live n0 ->ks n0=kinds n0) /\
(forall k w,k<>YbJ ->k<>Ygv ->k<>strlit "result" ->k<>strlit "slot" ->
Ya s k w ->Ya t k w) /\
((mode=0/\exists child,Ya t(strlit "result")child/\YgC more child) \/
(mode=2/\exists f,frames'=f::frames/\
(f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAF f))) /\YSQ t more ks/\Yvk t(w2n next)more ks/\
record_paths t top' frames'(w2n next)more ks/\
(forall L,L<=w2n hp ->Ywa s L live kinds ->record_above s top frames L ->
Ywa t L more ks/\record_above t top' frames' L).
Proof.
intros(M&Ptrs&Order&Top&Mode&Chain&Owners&_)Owned Size Rows Separated Forest Extras Paths RecP
Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(YaHe s Mode),decode_arm_shape in Run.
destruct(Yhk _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&L&Call&Tail&Exit).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next&Grow&Post).
cbn[extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as<-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock s))in Call.
assert(P:Ya callee(strlit "p")input).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:Ya callee(strlit "n")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)
by(exact(Yb7E callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(Ydms callee z hp fp sp input size lo hi kinds live val
M Ptrs Order P N Low High Cap Forest Extras Paths Call)
as(forest_heap&ks&more&Heap&_& (Blocks&Graph&Values) &Extends&NewAbove&Fields&ExtZ&PathZ&CellZ&RecZ).
destruct(Yb6v s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)
as(ScratchKeep&_).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(Ycnu top frames(memory s)(w2n sp)scratchEnd a
Chain ltac:(vm_compute;discriminate)A);lia. }
assert(Map:mapped t)by exact(YQ _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
pose proof Order as(_&_&_&_&_&HAl&_).
assert(RecOld:(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->record_paths t top frames(w2n next)more ks).
{ intros Old;apply(YdlY s t hp next(w2n sp)top frames live kinds more ks Chain RecP HAl Grow Dom Endian Old NewAbove(fun n0 H=>proj2(Extends n0 H)));
intros a A _ _ _;exact(ScratchKeep a A). }
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->Ya s k w ->Ya entry k w).
{ intros k w Diff W;unfold entry;apply Yat;[congruence|exact W]. }
assert(T:Ya entry YbJ top)by exact(EntryWord YbJ top ltac:(discriminate)Top).
assert(Leave:forall k w,k<>strlit "d" ->Ya u k w ->Ya t k w).
{ intros k w Diff W;rewrite Exit;apply YcJ;[congruence|exact W]. }
match goal with|- ?goal=>assert(Finish:forall scratch new_top new_frames mode,
YaL t next fp scratch ->YbI next fp scratch ->
Yo z next ->
witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->
branch_owners(memory t)new_top new_frames(w2n next) ->
Ya t YbJ new_top ->Ya t Ygv(n2w mode) ->
YaHx t next new_frames mode ->
(forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->
active_witness_records t next lo hi ks more top frames/\
separated_record_arrays(memory t)top frames ks more/\
(active_witness_records t next lo hi ks more new_top new_frames ->
separated_record_arrays(memory t)new_top new_frames ks more ->
(forall k w,k<>YbJ ->k<>Ygv ->k<>strlit "result" ->k<>strlit "slot" ->
Ya s k w ->Ya t k w) ->
((mode=0/\exists child,Ya t(strlit "result")child/\YgC more child) \/
(mode=2/\exists f,new_frames=f::frames/\
(f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAF f))) ->
record_paths t new_top new_frames(w2n next)more ks ->
(forall L,L<=w2n hp ->Ywa s L live kinds ->record_above s top frames L ->record_above t new_top new_frames L) ->
goal))end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
pose proof Order' as(_&_&_&_&_&NextAl&_).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw&_&Bw&_);destruct(evaluate_invariants _ _ _ _ Call)as(Dc&_&Bc&_).
assert(DomZ:memaddrs t=memaddrs z)by(rewrite Dw,Dc;reflexivity).
assert(BeZ:be t=be z)by(rewrite Bw,Bc;reflexivity).
assert(HeapEq:forest_heap=next).
{ unfold Yo in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(Ycns s t hp next lo hi kinds live ks more
top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(Ycnz s t hp lo hi kinds live ks more
top frames Rows Separated NewAbove(fun n0 H=>proj2(Extends n0 H))KeepRecords)|].
intros Active Sep Locals Choice RecT RAT.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(Yclx s t db originals n lo hi hp Owned(proj1 Ptrs)
_ Dom Endian _ _).
+exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+intros a _ Fits;exact(Old a Fits).
+refine(Ycly s t originals hp n lo hi Size
(proj2(Yclu s db originals n lo hi Owned))_).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj(fun n0 H=>proj2(Extends n0 H))(conj Locals(conj Choice(conj(Ydju z t next more ks Blocks ExtZ Keep)
(conj(fun q Q Pb=>YdlH z t next next more ks more ks PathZ Blocks NextAl(N.le_refl _)DomZ BeZ Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)
(conj RecT(fun L Le Ab RA=>conj(fun q Q Pb kx lx Kx Lx ax Ax=>YdlU z t next L more ks ks(CellZ L Le Ab)Blocks Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lx ax Ax)(RAT L Le Ab RA))))))))))].
exact(conj Blocks(conj(Yco0 _ _ next _ _ Blocks Graph Keep)
(YcnP _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with|- ?goal=>
assert(ReturnChild:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
w2n child+32<=w2n next ->YaL z next fp sp ->YbI next fp sp ->
witness_chain(memory z)(w2n sp)scratchEnd top frames ->
branch_owners(memory z)top frames(w2n next) ->goal)
end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(YaHf entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:YaL t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:Ya t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ Ygv(ValWord(n2w 0)) (strlit "result")child
ltac:(discriminate));apply YaS. }
assert(Result:YgC more child).
{ destruct Fields as[(child' &Ans&In)|(f&rec&arr&Ans&_)];
rewrite Answer in Ans;[injection Ans as<-;exact In|unfold Yv0 in Ans;discriminate Ans]. }
assert(Top':Ya t YbJ top).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ Ygv(ValWord(n2w 0))YbJ top ltac:(discriminate)).
apply(Yat _(strlit "result") (ValWord child)YbJ top ltac:(discriminate));exact T. }
assert(Mode':Ya t Ygv(n2w 0))
by(apply Leave;[discriminate|rewrite U;apply YaS]).
destruct(Finish sp top frames 0 End Ord(proj1 Arena)
ltac:(rewrite Mem;exact Ch)ltac:(rewrite Mem;exact Own)Top' Mode'
ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal(fun m=>m a)Mem))
as(Active&Sep&Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]|
apply RecOld;intros a A;rewrite Mem;exact(KeepOld a A)|
intros L _ _ RA;exact(YdlV s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A))].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold Ya,YcQ,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(Yat _ Ygv(ValWord(n2w 0))k w ltac:(congruence)).
apply(Yat _(strlit "result") (ValWord child)k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V&Arena&Ord&Ch&Own)|
[(child&V&Fit&Arena&Ord&Ch&Own)|(f& (q&V&NZ&Floor&Room&Arena&Ord&PhysicalFields&Ch) &Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child&Ans&_)|(frame&record&arr&Ans&Fresh&Extent&Desc&Branch&Frame&SepNew)].
{ rewrite V in Ans;unfold Yv0 in Ans;discriminate Ans. }
rewrite V in Ans;unfold Yv0 in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame(memory z)q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record&Ans&Own&OldOwn).
rewrite V in Ans;unfold Yv0 in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold Yo in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaAH entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)
as(Ch' &Top' &Mode' &Slot&G&_).
pose proof(YaHK entry u(ValWord(n2w 1))q top
(w2n sp)scratchEnd frames f(w2n next)D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)
as Own'.
destruct(Yb6u entry u(ValWord(n2w 1))q top D T Install)as(Link&Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_&B&A&C&_);lia. }
assert(End:YaL t next fp q).
{ rewrite Exit;change(YaL u next fp q);unfold YaL;rewrite G;exact Arena. }
assert(TopFinal:Ya t YbJ q)by exact(Leave YbJ q ltac:(discriminate)Top').
assert(MdFinal:Ya t Ygv(n2w 2))by exact(Leave Ygv(n2w 2)ltac:(discriminate)Mode').
assert(SlotFinal:Ya t(strlit "slot")(YaAF f))
by exact(Leave(strlit "slot") (YaAF f)ltac:(discriminate)Slot).
destruct(Finish q q(f::frames)2 End Ord(proj1 Arena)
ltac:(rewrite Exit;exact Ch')ltac:(rewrite Exit;exact Own')TopFinal MdFinal
ltac:(left;split;[reflexivity|discriminate])KeepNew)as(Old&SepOld&Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
apply Finish'.
+change(exists a prev,w2n a+16*Ycnq f<=w2n next/\
Ycnm t q a(Ycnq f)lo hi/\
Ycnr t ks more q f/\memory t q=panSem.Word prev/\
active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
*destruct Desc as(A&B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
--
exact(Ycnl z t arr(Ycnq f)next lo hi KeepNew Extent B).
*split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br&In&K&Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+exists arr,top;split.
*rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
*split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
*rewrite Exit;unfold Ya,YcQ,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
*apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields
ltac:(pose proof(w2n_lt sp);lia)T(EntryWord k w Diff W)Install).
+right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
+assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_paths];split.
*intros ->.
destruct(RecZ q V PhysicalFields)as(key&len&K64&K72&Sl&Dj&_).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw&_&Bw&_);destruct(evaluate_invariants _ _ _ _ Call)as(Dc&_&Bc&_).
pose proof Ord as(_&_&_&_&_&NAl&_).
destruct(YdlX z t next next key len more ks more ks NAl(N.le_refl _)ltac:(rewrite Dw,Dc;reflexivity)
ltac:(rewrite Bw,Bc;reflexivity)KeepNew(fun n I=>or_introl I)(fun n I=>eq_refl)Sl Dj)as(Sl' &Dj').
exists key,len;split;[|split;[|exact(conj Sl' Dj')]];rewrite Exit;cbn[YcQ set_locals memory];
rewrite Kept by(apply Away;lia);[exact K64|exact K72].
*rewrite LinkT;cbn[theWord];apply RecOld;intros a A;rewrite KeepNew by lia;exact(KeepOld a A).
+intros L LeL Ab RA.
assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_above];split.
*intros ->kx lx Kx Lx ax Ax.
destruct(RecZ q V PhysicalFields)as(key&len&K64&K72&_&_&Up).
rewrite Exit in Kx,Lx;cbn[YcQ set_locals memory]in Kx,Lx;rewrite Kept in Kx,Lx by(apply Away;lia).
assert(E1:panSem.Word kx=panSem.Word key)by(rewrite<-Kx,<-K64;reflexivity);injection E1 as ->.
assert(E2:panSem.Word lx=panSem.Word len)by(rewrite<-Lx,<-K72;reflexivity);injection E2 as ->.
pose proof(Up ax Ax);lia.
*rewrite LinkT;cbn[theWord];exact(YdlV s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A)).
Qed.
End Qalq.

Module Qalr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaWT QaWZ QaWn QaWM QaWc QaWL QaWd QaVb QaWK Qa1J QcK Qa0Y Q8i QfR Qa0X Qav Qae Qa0Z Qa0n Qa18 Qad QyM Qo4 QU QaP Qbf QQ Qa75 QbL Qa0.

Import QalQ QRm Q0X.
Open Scope N_scope.


Import QaWo QalG QalP Qalj Qalm QalM Qali Qal2 QaSf Qa1D QKJ Qa6z QaWT QaWZ QaWn QaWM QaWc QaWL QaWd QaVb QaWK Qa1J QcK Qa0Y Q8i QfR Qa0X Qav Qae Qa0Z Qa0n Qa18 Qad QyM Qo4 QU QaP Qbf QQ Qa75 QbL Qa0.
Import Ast.
Import Qa0Y QcK Qa0X QaWM Qav Qae Q8i QfR QaWd QaVb QaWL QaWK QyM Qo4 QT QU Qad QQ Qeg Qa0 QaD Qiw Qa18 QaZ QaWo QaWp Qa1J QalG Qaln Qal2 Qalo Qalq QalR QalL QSB Qalm.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ydmu {F}(s:state 64 F)db arr end_db n lo hi fp(L:N):Prop:=
exists hp sp top frames mode kinds live,
witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live/\Ydl5 s top frames mode live kinds hi/\
Yvk s(w2n hp)live kinds/\record_paths s top frames(w2n hp)live kinds/\
L<=w2n hp/\Ywa s L live kinds/\record_above s top frames L.
Definition Ydmv {F}(s:state 64 F)(end_db fp:word 64)lo hi(L:N):Prop:=
exists hp sp kinds live root,
YaL s hp fp sp/\YbI hp fp sp/\
YnY s hp lo hi kinds live/\
YM0 0(w2n end_db)kinds live/\
Ya s go_key(n2w 0) /\Ya s(strlit "result")root/\YgC live root/\YSQ s live kinds/\
Yvk s(w2n hp)live kinds/\Ywa s L live kinds.
Local Lemma witness_database_rows_fit {F}(s:state 64 F)db arr n lo hi end_db:
YMC s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_&_&_&_&_&_&_&Fit&_);exact Fit. Qed.

Lemma Ydmw {F}(s t:state 64 F)top frames floor live kinds:floor<dimword 64 ->
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
record_paths s top frames floor live kinds ->record_paths t top frames floor live kinds.
Proof.
intros Cap Mem D Be;revert top;induction frames as[|f rest IH];intros top RP;[exact Logic.I|].
destruct RP as(Head&RR);cbn[record_paths];rewrite Mem;split;[|exact(IH _ RR)].
intros E;destruct(Head E)as(key&len&P&L&Sl&Dj);exists key,len;split;[exact P|split;[exact L|split;[|exact Dj]]].
apply(Ydlb s t key len floor live kinds Cap D Be);[intros a Ch;exfalso;apply Ch;rewrite Mem;reflexivity|exact Sl|exact Dj].
Qed.
Theorem Ydmx {F}(s t:state 64 F)db arr end_db n lo hi fp Lf:
Ydmu s db arr end_db n lo hi fp Lf ->hi<=heapEnd ->sourceBase<=w2n end_db ->
evaluate(snd Ylq,s)=(None,t) ->
Ydmu t db arr end_db n lo hi fp Lf \/Ydmv t end_db fp lo hi Lf.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&
[M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload] &Asm&Paths&RecP&LeL&CA&RA)HiE Base Run.
pose proof Ord as(_&_&_&_&_&HAl&_).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&BeR&_).
assert(NZ:forall q,live q ->q<>n2w 0).
{ intros q L Z;subst q;destruct(DbRange _ L)as[X|X];[pose proof(YoT(kinds(n2w 0)));lia|
change(w2n(n2w 0:word 64))with 0 in X;change sourceBase with 2701131776 in Base;lia]. }
pose proof(YdlL s hp lo hi kinds live top frames Records)as BrsLive.
assert(Fresh:forall c,w2n hp<=w2n c ->~List.In c(record_brs(memory s)top frames)).
{ intros c C I;pose proof(BrsLive c I)as L;pose proof(proj1(proj1 Forest)c L);pose proof(YoT(kinds c));lia. }
pose proof Asm as(X&RecS&DupS&ResS).
assert(Map:mapped t)by exact(YQ _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)
by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:Ywt s db arr n lo hi).
{ apply(Ycoz _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:YUM s t hp ->YMC t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycp0 s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> &child&Result&Live)|[(-> &p&length&P&N&Lo&Hi)|(-> &frame&rest& -> &Slot)]].
- destruct frames as[|frame rest].
+change(top=n2w 0)in Chain;subst top.
rewrite(YaAA s Mode Top)in Run.
destruct(YcX _ _ _ _ Run)as(value& [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply YaS|]]]]].
split;[exact(Yat _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|split;[exact Live|split;[exact X|split;[exact Paths|exact CA]]]].
+destruct(Ydmn s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Asm NZ HiE Paths RecP Run)
as(next&parent&frames&mode&ks&more&Rise&P&O&T&Md&D&G&Ch&Trees&
Rs&S&Database&Sep&Choice&XT&PT&RT&CT).
left;exists next,sp,parent,frames,mode,ks,more.
split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' &RA');exact(conj XT(conj PT(conj RT(conj LeN(conj CA' RA')))))].
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:Yzl s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(Ycow s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(Ydmt s t hp fp sp db arr top p length n lo hi frames kinds live
Config Owned DbFit Records Ranges Forest X Paths RecP DbWord P N Lo Hi Cap Run)
as(next&scratch&parent&frames' &mode&ks&more&Rise&
(_&Ptr&Ord' &T&Md&Ch&_&_) &_&Rs&S&Trees&Added&Old&Same&Locals&Choice&XT&PT&RT&CT).
destruct(Ydme s t hp fp sp db top p length lo hi frames Config DbWord P N Lo Hi Cap Run)as(New0&New2).
destruct(Yb6v s t hp fp sp top frames M Arena Ord Top Mode Chain
(Ycow s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(Above&_).
pose proof(Ydl4(memory s)(memory t)(w2n sp)top frames Chain(fun a A _ _ _=>Above a A))as Cells.
destruct(Ydl3 _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
left;exists next,scratch,parent,frames',mode,ks,more.
split.
2:{ split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' &RA');exact(conj PT(conj RT(conj LeN(conj CA' RA'))))].
split;[exact XT|].
destruct Choice as[(-> &child&Child&_)|(-> &f& -> &Shape&_)].
- assert(parent=top)as ->.
{ destruct(Yb6v s t hp fp sp top frames M Arena Ord Top Mode Chain
(Ycow s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_& [(_&Tt)|(q&Tq&M2&_)]).
- unfold Ya in T,Tt;rewrite Tt in T;injection T as<-;reflexivity.
- unfold Ya in Md,M2;rewrite Md in M2;injection M2 as M2;discriminate M2. }
assert(frames'=frames)as ->.
{ apply(Ydmm(memory t)(w2n scratch)(w2n sp)scratchEnd top);[exact Ch|].
apply(YH9 frames(memory s)(memory t)(w2n sp)(w2n sp)scratchEnd top(N.le_refl _)ltac:(vm_compute;discriminate));[|exact Chain].
intros a(A&_);exact(Above a A). }
split;[exact RecT|split;[rewrite BrsEq;exact DupS|]].
intros _ r R;destruct(New0 r Md R)as[Z|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')].
- destruct(New2 parent T Md)as(L56&B16).
destruct(Yb6v s t hp fp sp top frames M Arena Ord Top Mode Chain
(Ycow s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_& [(M0&_)|(q&Tq&M2&Lq&Room&_)]).
{ unfold Ya in Md,M0;rewrite Md in M0;injection M0 as M0;discriminate M0. }
assert(q=parent)as ->by(unfold Ya in T,Tq;rewrite T in Tq;injection Tq as ->;reflexivity).
split;[split;[exists length;split;[exact L56|lia]|rewrite Lq;exact RecT]|].
split;[|intro E;discriminate E].
cbn[record_brs];rewrite Lq;cbn[theWord];rewrite BrsEq.
destruct Shape as[->| ->];[exact DupS|].
pose proof Ch as(_&_&_& (_&T8&_) &_).
destruct(memory t(parent+n2w 16)%w)as[br]eqn:B;cbn[theWord app].
apply NoDup_cons;[exact(Fresh br(B16 T8 br eq_refl))|exact DupS]. }
constructor;try assumption;try lia.
+exact(Locals go_key(n2w 1)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Go).
+exact(Locals(strlit "db")db ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)DbWord).
+exact(KeepDb Old).
+exact(Ycnx 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct Choice as[Child|(-> &f&Frames&Shape&Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(Ydml s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest X Paths Top Mode DbWord Slot Run)
as(next&ks&more&descends&Rise&P&O&T&Md&Ch&Rs&S&_&Trees&
NewPayload&Added&Old&Same&DbWord' &Go' &XT&PT&CT).
destruct(Ydmk s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)as(KeepR&New0).
pose proof(Ydl4(memory s)(memory t)(w2n sp)top(frame::rest)Chain(fun a A _ _ N80=>KeepR a A N80))as Cells.
destruct(Ydl3 _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
left;exists next,sp,top,(frame::rest),(YaCe descends),ks,more.
split.
2:{ split;[|split;[exact PT|]].
2:{ split;[apply(YdlY s t hp next(w2n sp)top(frame::rest)live kinds more ks Chain RecP HAl Rise DomR BeR Old Added Same);
intros a A _ _ N80;exact(KeepR a A N80)|].
split;[lia|split;[exact(CT Lf CA)|exact(YdlV s t(w2n sp)top(frame::rest)Lf Chain RA(fun a A _ _ N80=>KeepR a A N80))]]. }
split;[exact XT|split;[exact RecT|split;[rewrite BrsEq;exact DupS|]]].
intros Z r R;destruct(New0 r ltac:(rewrite<-Z;exact Md)R)as[Zr|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')]. }
constructor;try assumption;try lia.
+exact(Go' _ Go).
+exact(KeepDb Old).
+exact(Ycnx 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct descends.
*right;left;exact(conj eq_refl NewPayload).
*left;exact(conj eq_refl NewPayload).
Qed.
Lemma Ydmy {F}(s t:state 64 F)top frames L:memory t=memory s ->record_above s top frames L ->record_above t top frames L.
Proof.
intros Mem;revert top;induction frames as[|f rest IH];intros top RA;[exact Logic.I|].
destruct RA as(H&R);cbn[record_above];rewrite Mem;split;[exact H|exact(IH _ R)].
Qed.
Lemma Ydmz {F}(s:state 64 F)db arr end_db n lo hi fp L:
Ydmu s db arr end_db n lo hi fp L ->
Ydmu(dec_clock s)db arr end_db n lo hi fp L.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv&Asm&Paths&RecP&Tail).
exists hp,sp,top,frames,mode,kinds,live.
destruct Tail as(LeL&CA&RA).
split;[|exact(conj Asm(conj Paths(conj(Ydmw s(dec_clock s)top frames(w2n hp)live kinds(w2n_lt hp)eq_refl eq_refl eq_refl RecP)(conj LeL(conj CA(Ydmy s(dec_clock s)top frames L eq_refl RA))))))].
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycns s(dec_clock s)hp hp lo hi kinds live kinds live
top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Theorem Ydn0 {F}(s t:state 64 F)db arr end_db n lo hi fp L:
Ydmu s db arr end_db n lo hi fp L ->hi<=heapEnd ->sourceBase<=w2n end_db ->
evaluate(witness_scan,s)=(None,t) ->
Ydmv t end_db fp lo hi L.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build HiE Base Run.
pose proof Build as(_&_&_&_&_&_&_& [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _] &_).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Guard:eval s(fst Ylq)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn[ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd Ylq,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(YaUS _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(Ydmx(dec_clock s)u db arr end_db n lo hi fp L
(Ydmz _ _ _ _ _ _ _ _ _ Build)HiE Base Body)as[Next|Finished].
+pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn[dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next HiE Base Run).
+destruct Finished as(hp&sp&ks&more&root&Arena&Ord&Forest&Sep&Stop&R&Live&XT&PT&CA).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(YaAB u Stop)in Run;injection Run as<-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R(conj Live(conj XT(conj PT CA))))))))).
Qed.
Definition Ydn1 {F}(s:state 64 F)program(initial fp:word 64)lo hi:Prop:=
forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->
exists hp sp kinds live root,
ret=ValWord root/\YaL t hp fp sp/\YbI hp fp sp/\
YnY t hp lo hi kinds live/\YM0 0(w2n initial)kinds live/\YgC live root/\
YSQ t live kinds/\Yvk t(w2n hp)live kinds/\Ywa t(w2n initial)live kinds.

Local Lemma Ydn2 {F} p(s:state 64 F)initial fp lo hi:
after_declarations s p(fun u=>Ydn1 u(drop_declarations p)initial fp lo hi) ->
Ydn1 s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg&u&V&Eval& ->).
exact(IH p _(H _ V)ret u Eval).
Qed.

Theorem Ydn3 {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ywt s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
Ya s(strlit "db")db ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
Ydn1 s(Yh guestFn__decode_witness_node_body)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply Ydn2.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with
(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Ydn1.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp PV curn NV mode[= <-]slot[= <-]go[= <-].
cbn[eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as<-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as<-.
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(T:Ya entry YbJ(n2w 0)).
{ unfold entry,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry Ygv(n2w 1)).
{ unfold entry,Ya,Ygv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:Ydmu entry db arr hp n lo hi fp(w2n hp)).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
split.
2:{ split;[split;[split;[intros q[]|intros q[]]|split;[exact Logic.I|split;[constructor|intro E;discriminate E]]]|split;[intros q[]|split;[exact Logic.I|split;[lia|split;[intros q[]|exact Logic.I]]]]]. }
constructor.
- exact M.
- exact Arena.
- exact Order.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+split;[intros node[]|intros a b[]].
+split;[intros node[]|intros node off[]].
- exact Logic.I.
- exact Logic.I.
- apply(Ycp0 s entry db arr n lo hi hp
(Ycoy s db arr n lo hi hp Db(proj1 Arena)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:Y4l entry(Yon(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:YaUQ entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad&_);discriminate Bad.
- destruct(Ydn0 entry u db arr hp n lo hi fp(w2n hp)Build
ltac:(destruct Order as(_&HC&_);change heapEnd with 33806089704;change scratchStart with 2952790016 in HC;lia)(proj1 Order)Loop)
as(next&scratch&kinds&live&root&Pointers&ArenaOrder&Forest&Sep&_&Result&Live&XT&PT&CA).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep(conj Live(conj XT(conj PT CA)))))))).
Qed.
End Qalr.

Module Qals.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWR QaWM QaWa Qa7Q QfR Qav Qae QZ QaK QaG Qad QaZ Qaw QU QT QN Qa0 QaD Qbf QaB Qbo QJ Qac Qo0 QdI Qbc QyM Qo4 QaVI QaO QaS QaWB.
Import panSem.
Import QaWR QaWq Qav Qae QaVK QaVb QaWV QrC QaWM QyM Qo4 QaVI QaO QaWL QQ QT QU QaS QaNM Qad QaWr QaWs Qalg Qal2 QalP Qaeu Qoc Qws.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition root_hash_copy:prog 64:=
Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].

Local Definition root_hash_bind:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq root_hash_copy
(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).

Local Definition root_hash_guard:exp 64:=
Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).

Local Lemma witness_suffix_shape:
YcoI=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F)dst src:
code s=Yi ->Ya s(strlit "h")dst ->Ya s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)32.
Proof.
intros C D H Space Run.
destruct(Yc1 s t None _ _ Run)as(b&ls&rt&rv&z& (args&A&L&_) &Call&Frame&Locals).
cbn[extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Destination:Ya callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY|+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(YW9 callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(Yl t)=globals(Yl callee));rewrite Frame.
exact(YNx callee z _ C Call).
- intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.
Theorem Ydn4 {F}(s t:state 64 F) (hp node hash:word 64)lo hi kinds live ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "nd")node ->Ya s(strlit "root_hash")hash ->
YgC live node ->YnY s hp lo hi kinds live ->YSQ s live kinds ->
evaluate(YcoI,s)=(Some(panSem.Return ret),t) ->
YSQ t live kinds.
Proof.
intros C Hp Limit Nd Hash Live Forest XS Run.
rewrite witness_suffix_shape in Run.
destruct(YaD(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd")))s t ret eq_refl Run)as(u&Cache&Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn[eval];rewrite Nd;cbn[ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite YnV in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as<-.
destruct(Yb8F s t(strlit "nd")node ret Nd Return)as(-> & ->).
exact XS.
- rewrite YrY in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(Yhk _ _ _ _ _ _ _ Cache)as(args&b&ls&rt&v&z&finish&A&L&Alloc&Tail& ->).
injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Bytes:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YdT callee z(n2w 32)v C Bytes Alloc)as(allocated&Old&Room&Top& -> &Mem&Global).
change(Yo s allocated)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(Yab hp(n2w 32)))as WordLimit.
set(entry:=set_var(strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:Ya entry(strlit "h")hp)by apply YaS.
assert(Hs:Ya entry(strlit "root_hash")hash)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:Ya entry(strlit "nd")node)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(Ya4 _ _ _ _ Tail)as(copied&Copy&Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc&CopyG&Keep).
assert(Nc:Ya copied(strlit "nd")node)by(unfold Ya;rewrite Loc;exact Node).
assert(Who:Ya copied(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbH copied finish _(Var Local(strlit "h"))_ hp
(Ybd copied _ _(n2w 24)Nc)Who Put)as(_&_&Write).
unfold increment in Write.
destruct(Ybj _ _ _ _ Put)as(Same&StoreG).
assert(Ret:Ya(YcQ s finish(strlit "h"))(strlit "nd")node).
{ apply YcJ;[discriminate|unfold Ya;rewrite Same;exact Nc]. }
destruct(Yb8F _ t(strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout&Graph&Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
pose proof(Ydju s copied hp live kinds Layout XS OldHeap)as Xc.
apply(YdlR copied finish hp live kinds Layout Xc).
intros a Changed;exists node;split;[exact In|].
destruct(decide(a=(node+n2w 24)%w))as[E|E];[exact E|exfalso;apply Changed;apply Write;exact E].
Qed.
End Qals.

Module Qalt.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL Qbc QV0 QV1 Q2n Qfo QFu Qnu QaS7 QaS6 QaSD QzL QzV Qan Qa1 QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY QcS Qg7 Qa3 ProtectedGlobal.
Import Qa7c Qa7e Q2N Qa6 QaK Qa7f Qgs Qhq Qwl Q3M QfU QU5 QTv Qay QKJ Qa7g Q8y QrC QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c Qa8a Qjr Qa8d Qa8f Qa85 QmB Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ Qaf QG QN QT QU QbD QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QQ QJT QDU QJS Qak QKf QFI Qp4 Qqg Qds Qh1 QK6 Qck QaT QcP QaM QHd Qao QLl QLt QLs Qan QfE Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QaG QHv Qfu QM5 QMC QMW QtE QtF QtH QtK QaY Qzv Qi0 QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QfD QyM QaO QpJ QcX QaT QaVH QT QN QU QaSj Qad QaDb QaKx QaSx QaSo QaVI Qaet.
Import alignment.
Import Parameters SourceSemantics.
Import Qaet Qaeu QaKF QaCu QaSf QaSg QaSh QfD Qa8G QB7 Qoc QaVI.
Open Scope N_scope.
Import QBy Qal2 Qals QaVb QaNM QaWs.
Local Opaque evaluate Yi.
Theorem Ydn5 {F}(s:state 64 F)(ws hp:word64)lo hi kinds live:
w2n YG<=lo ->hi<=w2n ws ->aligned 3 ws ->w2n ws<=w2n hp ->w2n hp<=w2n Yz ->
(forall n,live n ->w2n ws<=w2n n) ->(forall n,live n ->YSw(kinds n)<>None ->sourceBase<=w2n n/\aligned 3 n/\w2n n+Ydl(kinds n)<=w2n Yz) ->
holds(YLe lo hi kinds live)(memory s) ->holds(YdRD hp kinds live)(memory s).
Proof.
intros Low Top Al Room Cap High Nodes Slices n off In Key.
pose proof(Nodes n In ltac:(rewrite Key;discriminate))as(Base&Aln&Fit).
assert(Fields:w2n n+off+16<=w2n Yz/\off mod 8=0).
{ destruct(kinds n);cbn[YSw Ydl]in Key,Fit;try discriminate;injection Key as<-;split;[lia|reflexivity|lia|reflexivity]. }
assert(Dom:forall o,o mod 8=0 ->w2n n+o+8<=w2n Yz ->ordinaryDomain(n+n2w o)%w).
{ intros o Om Ob;assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;change(dimword 64)with 18446744073709551616;change(w2n Yz)with 2952790016 in Ob;lia).
apply Y7f;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Ob;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Aln;change(w2n n mod 8=0)in Aln.
change((w2n n+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Aln,Om;reflexivity. }
split;[apply Dom;lia|split;[apply Dom;[rewrite N.add_mod by discriminate;rewrite(proj2 Fields);reflexivity|lia]|]].
pose proof(Slices n off In Key)as Span;cbn[holds YLe]in Span.
set(ptr:=theWord(memory s(n+n2w off)%w))in*;set(len:=theWord(memory s(n+n2w(off+8))%w))in*.
apply aligned_iff in Al;change(w2n ws mod 8=0)in Al.
destruct Span as[(O& ->)|(L&H)].
- split;[change heapEnd with 33806089704;cbn;lia|intro Pos;discriminate Pos].
- split;[change heapEnd with 33806089704;change(w2n Yz)with 2952790016 in Cap;lia|intros Pos].
pose proof(YdRH ptr len(w2n ws)ltac:(lia)Al)as E.
assert(A:w2n(byte_align ptr)<=w2n ptr)by(rewrite YdRE;pose proof(N.mul_div_le(w2n ptr)8 ltac:(discriminate));lia).
assert(Sa:w2n YG<=w2n(byte_align ptr)).
{ rewrite YdRE;change(w2n YG)with 2701132496 in*.
assert(T:2701132496/8*8<=w2n ptr/8*8)by(apply N.mul_le_mono_r,N.div_le_mono;lia);exact T. }
split;[|split;[exact Sa|split;[lia|intros m Im;left;pose proof(High m Im);lia]]].
apply Y7f;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Sa;lia|
pose proof(High n In);pose proof(YdRG ptr len Pos);change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Fit;lia|unfold byte_align;apply aligned_align].
Qed.
 
Theorem Ydn6 {F}(t:state 64 F)(floor bound hp:word64)lo hi kinds live:
YnY t bound lo hi kinds live ->YM0 0(w2n floor)kinds live ->YSQ t live kinds ->
Yo t hp ->w2n bound<=w2n hp ->w2n floor<=w2n hp ->w2n hp<=w2n Yz ->
w2n YG<=lo ->hi<=w2n floor ->w2n YG+16<=w2n floor ->aligned 3 floor ->
YJW t hp live kinds.
Proof.
intros(Blocks&Graph&Slices)Sep(Cache&Edges)Hp Grow Room Cap Low Top Floor Al.
assert(High:forall n,live n ->w2n floor<=w2n n).
{ intros n In;destruct(Sep n In)as[Z|Z];[pose proof(YoT(kinds n));lia|exact Z]. }
split;[exact Hp|split;[split;[intros n In;pose proof(proj1 Blocks n In);lia|exact(proj2 Blocks)]|split;[exact Graph|]]].
split;[intros n In;pose proof(High n In);lia|split;[|split;[exact Cache|exact Edges]]].
apply(Ydn5 t floor hp lo hi kinds live Low Top Al Room Cap High);[|exact Slices].
intros n In _;pose proof(High n In);pose proof(proj1 Blocks n In);split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Floor;lia|split;[exact(proj1(Cache n In))|lia]].
Qed.
 
End Qalt.

Module Qalu.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWR QaWM QaWa Qa7Q QfR Qav Qae QZ QaK QaG Qad QaZ Qaw QU QT QN Qa0 QaD Qbf QaB Qbo QJ Qac Qo0 QdI Qbc QyM Qo4 QaVI QaO QaS QaWB.
Import panSem.
Import QaWR QaWV QrC QyM QaVI QaO QaS QaWr QaWs QiS Qa7Q Qav Qae QaWd QaVb QaVc QaVK QaWL Qad QcK QaWM QaZ Qa0 QU QT QN QQ Qbf QZ QaD Qay Qak Qa7N Qo4 Qaw.

Import QaWq QaWp Qal2 Qaeu Qoc Qws Qalr QalR QalL QSB Q0X QalP Qals Qalg Qalt QBy QCz Q3g Qzv QjO QVv QalG Qaa QaSf Qan QaNM.
Import alignment.
Import QalQ QRm Q0X.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:
evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCr eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs/\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_&&_)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(YaCr _ _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(YaCr _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply YaCs;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:
Yo s hp ->w2n hp<=w2n Yz ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Ywt s db arr n lo hi ->Ywt t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Yclx s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(Ycly s t arr hp n lo hi Fits
(proj2(Yclu s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.

Local Definition root_hash_copy:prog 64:=
Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].

Local Definition root_hash_bind:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq root_hash_copy
(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).

Local Definition root_hash_guard:exp 64:=
Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).

Local Lemma witness_suffix_shape:
YcoI=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F)dst src:
code s=Yi ->Ya s(strlit "h")dst ->Ya s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)32.
Proof.
intros C D H Space Run.
destruct(Yc1 s t None _ _ Run)as(b&ls&rt&rv&z& (args&A&L&_) &Call&Frame&Locals).
cbn[extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Destination:Ya callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY|+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(YW9 callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(Yl t)=globals(Yl callee));rewrite Frame.
exact(YNx callee z _ C Call).
- intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.

Local Lemma Ydn7 {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite<-IH].
destruct Edge;try reflexivity;
match goal with Run:evaluate(_,_)=_|- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))end.
Qed.
Lemma Ydn8 {F}(s:state 64 F)f1 f2 live kinds:f1<=f2 ->Yvk s f1 live kinds ->Yvk s f2 live kinds.
Proof.
intros Le Sep n In Pb;destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj);exists key,len.
split;[exact P|split;[exact L|split;[destruct Sl as[Z|(Kf&Pre)];[now left|right;split;[lia|exact Pre]]|exact Dj]]].
Qed.
 
Lemma Ydn9 {F}(s t:state 64 F)(hp:word 64)live kinds:
Yj6(w2n hp)live kinds ->aligned 3 hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) ->
Yvk s(w2n hp)live kinds ->Yvk t(w2n hp)live kinds.
Proof.
intros Blocks Al D Be W Sep n In Pb;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall m o,live m ->o+8<=Ydl(kinds m) ->o<>24 ->memory t(m+n2w o)%w=memory s(m+n2w o)%w).
{ intros m o Im Fit O;pose proof(proj1 Blocks m Im)as MF.
destruct(decide(memory t(m+n2w o)%w=memory s(m+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
assert(Lo:w2n(m+n2w o)%w+8<=w2n hp)by(rewrite Yq by lia;lia).
destruct(W _ Lo Ch)as(k&Ik&Eq);destruct(decide(m=k))as[->|Ne].
- pose proof(YoT(kinds k));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- exact(Ydl6 hp m k live kinds o 24 Blocks Im Ik Ne Fit ltac:(pose proof(YoT(kinds k));lia)Eq). }
destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj).
assert(R:48<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
exists key,len;rewrite !Keep by first[exact In|lia];split;[exact P|split;[exact L|split;[|exact Dj]]].
destruct Sl as[Z|(Kf&Pre)];[now left|right;split;[exact Kf|]].
intros j J;destruct(Pre j J)as(w&Lb&Sm);exists w;split;[|exact Sm].
unfold Yhn,mem_load_byte in*;rewrite D,Be.
assert(A:w2n(byte_align(key+n2w j)%w)+8<=w2n hp).
{ rewrite YdRE.
assert(Pk:w2n(key+n2w j)%w=w2n key+j)by(apply Yq;lia).
rewrite Pk;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
assert(Bd:w2n hp=w2n hp/8*8)by(pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia).
assert(Q:(w2n key+j)/8<w2n hp/8)by(apply N.div_lt_upper_bound;[discriminate|lia]).
lia. }
destruct(decide(memory t(byte_align(key+n2w j)%w)=memory s(byte_align(key+n2w j)%w)))as[Same|Ch];[rewrite Same;exact Lb|exfalso].
destruct(W _ A Ch)as(m&Im&Eq).
apply(Dj(byte_align(key+n2w j)%w));[exists j;split;[exact J|reflexivity]|exists m;split;[exact Im|]].
rewrite Eq;pose proof(proj1 Blocks m Im);pose proof(YoT(kinds m));rewrite Yq by lia;lia.
Qed.
Lemma YdnA {F}(s t:state 64 F)(hp:word 64)lo live kinds:
Yj6(w2n hp)live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) ->
Ywa s lo live kinds ->Ywa t lo live kinds.
Proof.
intros Blocks W Ab n In Pb kx lx Kx Lx;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall m o,live m ->o+8<=Ydl(kinds m) ->o<>24 ->memory t(m+n2w o)%w=memory s(m+n2w o)%w).
{ intros m o Im Fit O;pose proof(proj1 Blocks m Im)as MF.
destruct(decide(memory t(m+n2w o)%w=memory s(m+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
assert(Lo:w2n(m+n2w o)%w+8<=w2n hp)by(rewrite Yq by lia;lia).
destruct(W _ Lo Ch)as(k&Ik&Eq);destruct(decide(m=k))as[->|Ne].
- pose proof(YoT(kinds k));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- exact(Ydl6 hp m k live kinds o 24 Blocks Im Ik Ne Fit ltac:(pose proof(YoT(kinds k));lia)Eq). }
assert(R:48<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
rewrite Keep in Kx,Lx by first[exact In|lia].
exact(Ab n In Pb kx lx Kx Lx).
Qed.
Theorem YdnB {F}(s t:state 64 F) (hp node hash:word 64)live ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "nd")node ->Ya s(strlit "root_hash")hash ->
YgC live node ->
evaluate(YcoI,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->live node/\a=(node+n2w 24)%w.
Proof.
intros C Hp Limit Nd Hash Live Run.
rewrite witness_suffix_shape in Run.
destruct(YaD(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd")))s t ret eq_refl Run)as(u&Cache&Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn[eval];rewrite Nd;cbn[ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite YnV in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as<-.
destruct(Yb8F s t(strlit "nd")node ret Nd Return)as(-> & ->).
intros a _ Ch;exfalso;apply Ch;reflexivity.
- rewrite YrY in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(Yhk _ _ _ _ _ _ _ Cache)as(args&b&ls&rt&v&z&finish&A&L&Alloc&Tail& ->).
injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Bytes:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YdT callee z(n2w 32)v C Bytes Alloc)as(allocated&Old&Room&Top& -> &Mem&Global).
change(Yo s allocated)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(Yab hp(n2w 32)))as WordLimit.
set(entry:=set_var(strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:Ya entry(strlit "h")hp)by apply YaS.
assert(Hs:Ya entry(strlit "root_hash")hash)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:Ya entry(strlit "nd")node)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(Ya4 _ _ _ _ Tail)as(copied&Copy&Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc&CopyG&Keep).
assert(Nc:Ya copied(strlit "nd")node)by(unfold Ya;rewrite Loc;exact Node).
assert(Who:Ya copied(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbH copied finish _(Var Local(strlit "h"))_ hp
(Ybd copied _ _(n2w 24)Nc)Who Put)as(_&_&Write).
unfold increment in Write.
destruct(Ybj _ _ _ _ Put)as(Same&StoreG).
assert(Ret:Ya(YcQ s finish(strlit "h"))(strlit "nd")node).
{ apply YcJ;[discriminate|unfold Ya;rewrite Same;exact Nc]. }
destruct(Yb8F _ t(strlit "nd")node ret Ret Return)as(-> & ->).
intros a Below Ch;split;[exact In|].
destruct(decide(a=(node+n2w 24)%w))as[E|E];[exact E|exfalso;apply Ch].
change(memory finish a=memory s a);rewrite Write by exact E.
rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left].
Qed.
Theorem YdnC {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ywt s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
Ya s(strlit "db")db ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
Ydn1 s(Yh guestFn__decode_witness_node_mpt)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap ret t Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&Tail& ->).
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(args&pc&ls&shape&value&mid&Args&Look&Call&Finish).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node_body")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Dbc:Ywt callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(Ydn3 callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)
as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In&XT&PT&CA).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(Ret:Ya returning(strlit "nd")root)
by(unfold returning,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yb8F returning z(strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep(conj In(conj XT(conj PT CA)))))))).
Qed.

Theorem YdnD {F}(s t:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi ret:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ywt s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
Ya s(strlit "db")db ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->
exists next kinds live root,
ret=ValWord root/\YaL t next fp sp/\YbI next fp sp/\
YnY t next lo hi kinds live/\YM0 0(w2n hp)kinds live/\YgC live root/\
YSQ t live kinds/\Yvk t(w2n next)live kinds/\Ywa t(w2n hp)live kinds.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&mark&z&u& [= <-] &Look&Call&Rest& ->).
rewrite(proj1 M)in Look.
destruct(mark_result pc ls rt s z sp mark Look(proj2(proj2 Arena))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&exit&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(vs&block&bindings&shape&item&parsed&Args&Lookup&Parse&After).
assert(A:extra.OPT_MMAP(eval start)
[Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n");Var Local(strlit "mark")]=
Some[ValWord db;ValWord input;ValWord size;ValWord sp]).
{ unfold start;cbn[extra.OPT_MMAP eval set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,DB,P,N;reflexivity. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],
(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Parse with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Dbc:Ywt callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(YdnC callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)
as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In&XT&PT&CA).
assert(NoReturn:forall(a b:state 64 F)w,
evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<>
(Some(panSem.Return w),b)).
{ intros a b w H.
destruct(YbC _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_).
discriminate Bad. }
destruct(Ydq _ _ _ _ _ NoReturn After)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel Logic.I)
as(args' &pc' &ls' &rt' &value&done0&Args' &Look' &Ran&_& ->).
set(before:=set_var(strlit "nd")(ValWord root)(set_locals(locals start)parsed))in*.
assert(Mark:Ya before(strlit "mark")sp).
{ unfold before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn[extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as<-.
unfold before in Look';cbn[set_var set_locals code]in Look'.
rewrite(proj1(YQ _ _ _ _ Parse M))in Look'.
destruct(YaCu _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(R:Ya returning(strlit "nd")root).
{ unfold returning,before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yb8F returning exit(strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(YaL done0 next fp sp).
destruct Ptrs as(Hp&Fp&_);unfold YaL;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base&Limit&_&_&_&Al&_).
destruct Order as(_&_&Floor&Between&High' &_&Fp&Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|split;[exact Sep|split;[exact In|]]].
+change(YnY done0 next lo hi kinds live);unfold YnY in*.
rewrite Mem;exact Forest.
+split;[change(YSQ done0 live kinds);unfold YSQ,YdR3,Ynf in*;rewrite Mem;exact XT|].
destruct(evaluate_invariants _ _ _ _ Ran)as(Dr&_&Br&_).
split;[apply(Ydlc parsed done0(w2n next)live kinds(w2n_lt next));
[rewrite Dr;reflexivity|rewrite Br;reflexivity|intros a Ch;exfalso;apply Ch;rewrite Mem;reflexivity|intros;rewrite Mem;split;reflexivity|exact PT]|].
change(Ywa done0(w2n hp)live kinds);unfold Ywa in*;rewrite Mem;exact CA.
Qed.

Theorem YdnE {F}(s t:state 64 F)
(hp fp sp db hash arr:word 64)n lo hi ret:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ywt s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->
Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists bound kinds live root,ret=ValWord root/\YaJ(w2n bound)(globals t) /\
YnY t bound lo hi kinds live/\YM0 0(w2n hp)kinds live/\YgC live root/\
YSQ t live kinds/\Yvk t(w2n bound)live kinds/\Ywa t(w2n hp)live kinds.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(YcQe s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node[]|split;[now left|split;[split;[intros node[]|intros node[]]|split;[intros node[]|intros node[]]]]]].
split;[split;[intros node[]|intros a b[]]|split;[intros node[]|intros node off[]]].
- destruct(YcoK s t db hash arr n lo hi ret
(proj1 M)D Hash(Yclu s db arr n lo hi Db)Run Nonzero)
as(en&decoded&p&length&child&post&closed&Reach&DbWord&P&N&Low&High&Decode&
Frame&Nd&H&C&Mem&G&Tail&Memory&GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:Ywt en db arr n lo hi).
{ exact(YcoQ s en hp fp sp db arr n lo hi
(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map&Ord&Pointers&_&_).
destruct(YdnD en decoded hp fp sp db arr p length n lo hi child
Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)
as(next&kinds&live&root& -> &Ptrs&O&Forest&Sep&In&XT&PT&CA).
assert(Heap:Yo post next)by(unfold Yo;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:YnY post next lo hi kinds live)by(unfold YnY;rewrite Mem;exact Forest).
assert(XP:YSQ post live kinds)by(unfold YSQ,YdR3,Ynf in*;rewrite Mem;exact XT).
pose proof(Ydn4 post closed next root hash lo hi kinds live ret
C Heap(proj1(proj2 O))Nd H In AtPost XP Tail)as XC.
destruct(YcpZ post closed next root hash lo hi kinds live ret
C Heap(proj1(proj2 O))Nd H In AtPost Tail)as(-> &End&Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|split;[exact Sep|split;[exact In|split;[unfold YSQ,YdR3,Ynf in*;rewrite Memory;exact XC|]]]].
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(DomRun&_&BeRun&_);destruct(evaluate_invariants _ _ _ _ Decode)as(Dd&_&Bd0&_).
pose proof(YdnB post closed next root hash live _ C Heap(proj1(proj2 O))Nd H In Tail)as SF.
pose proof O as(_&_&_&_&_&NAl&_).
split;[|apply(YdnA decoded t next(w2n hp)live kinds(proj1 Forest));[|exact CA];
intros a A Ch;rewrite Memory,<-Mem in Ch;destruct(SF a A Ch)as(Il&E);exists root;exact(conj Il E)].
apply(Ydn9 decoded t next live kinds(proj1 Forest)NAl);
[rewrite DomRun,Dd,(proj2 M),(proj2 Map);reflexivity|rewrite BeRun,Bd0,(Ydn7 _ _ _ _ Reach);reflexivity|
intros a A Ch;rewrite Memory,<-Mem in Ch;destruct(SF a A Ch)as(Il&E);exists root;exact(conj Il E)|exact PT]. }
unfold YnY;rewrite Memory;exact End.
Qed.
End Qalu.

Module Qalv.
Import Base.
Import words.
Import panSem.
Import QalX QRm Qal6 QSB Q0X Q3g QaO Qalu.
Open Scope N_scope.

Theorem YdnF {F}(s:state 64 F) (hp handle:word 64)lo end_ live kinds:
w2n handle<=w2n hp ->Yvk s(w2n handle)live kinds ->
Ywa s lo live kinds ->
YgE s(w2n hp)(OutsideInterval lo(w2n handle)end_)live kinds.
Proof.
intros Room Paths Above;split;[exact(Ydn8 s _ _ live kinds Room Paths)|].
intros n In K key len P L a Cell;split;[exact(Above n In K key len P L a Cell)|left].
destruct(Paths n In K)as(k&l&P' &L' &Sl&_).
rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
exact(YcF0 key len _ a Fit(w2n_lt handle)Cell).
Qed.

Lemma YdnG {F}(s:state 64 F)floor lo left_edge right_edge live kinds a:
YgE s floor(OutsideInterval lo left_edge right_edge)live kinds ->
Ydk5 s live kinds a ->
lo<=w2n a/\(w2n a<left_edge \/right_edge<=w2n a).
Proof. intros(_&Zone)(n&k&l&In&K&P&L&Cell);exact(Zone n In K k l P L a Cell). Qed.
End Qalv.

Module Qalw.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qal5 Qalf QalX Qale Qalv Qal4 Qal6 QSB QRm QJ Qaf QG QQ QEQ QqC QaY QU QN QT QBC Q0X QaLl.
Open Scope N_scope.

Lemma YdnH {F}(s t:state 64 F)floor next(hp:word 64)region live kinds more ks:
YgE s floor region live kinds ->YQO region<=w2n hp ->
YdmX s t hp live kinds more ks ->Yvk t next more ks ->
YgE t next region more ks.
Proof.
intros(_&Before)Limit Origin Sep;split;[exact Sep|].
intros n In K key len P L a Cell.
assert(End:Ydk5 t more ks a)by(exists n,key,len;auto).
destruct(Origin a End)as[(old&k&l&Was&Kind&Ptr&Len&At)|Fresh].
- exact(Before old Was Kind k l Ptr Len a At).
- apply Ydm8;lia.
Qed.
Theorem YdnI {F}(start st before:state 64 F)handle hp out root sec live kinds vp vn region:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->Ymf st handle hp out root sec live kinds ->
YzI hp handle kinds live vp vn ->YgE st(w2n hp)region live kinds ->
YQO region<=w2n hp ->child_run setter_body st Y1W before ->
Ya before(strlit "m")handle/\exists next len,Ymf before handle next out root sec live kinds/\
YzI next handle kinds live vp vn/\
FLOOKUP(locals before)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len]) /\
YQO region<=w2n hp/\aligned 3 hp/\YcJb before(w2n next)live kinds hp len/\
w2n hp<=w2n next/\YgE before(w2n next)region live kinds.
Proof.
intros M B Visit H G V Paths Room Child.
destruct(YdmY start st before handle hp out root sec live kinds vp vn M B Visit H G V Child)
as(Handle&next&len&End&Value&Key&_&Al&Buf&Grow&Origins).
split;[exact Handle|];exists next,len;split;[exact End|split;[exact Value|split;[exact Key|split;[exact Room|split;[exact Al|split;[exact Buf|]]]]]].
split;[exact Grow|];apply(YdnH st before _ _ hp region live kinds live kinds Paths Room Origins).
destruct End as(_&_&_&_&_&_&_&_&_&_&_&Sep&_);exact Sep.
Qed.
End Qalw.

Module Qalx.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import Qal4 Qal3 QalS QalT QalU QalV QalW QCz Qzv QVv QjO QaLQ QaME QBy Qab Qad Qa6J Qa6K Qqg QG6 Qsc QaML Qyg Qp4 QSB Q0X QaKx.
 
Lemma YdnJ {F}(s:state 64 F)(key len pl:word 64)floor:
floor<dimword 64 ->(len=n2w 0 \/Yx2 s key len floor) ->w2n pl<=w2n len ->(len-pl)%w<>n2w 0 ->
exists i,i<16/\w2n(byte_align(key+pl)%w)<floor/\eval s(LoadByte(panLang.Const(key+pl)%w))=Some(ValWord(n2w i)).
Proof.
intros Cap[Z|(Fit&Bytes)]Le Nz.
- subst len;exfalso;apply Nz;change(w2n(n2w 0:word 64))with 0 in Le;
assert(pl=n2w 0)by(rewrite<-(n2w_w2n pl);f_equal;lia);subst pl;word_ring.
- assert(Lt:w2n pl<w2n len).
{ destruct(N.eq_dec(w2n pl)(w2n len))as[E|E];[exfalso;apply Nz;assert(pl=len)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n len),E;reflexivity);subst;word_ring|lia]. }
pose proof(Bytes(w2n pl)Lt)as B;rewrite n2w_w2n in B.
destruct(YboC s _ B)as(i&I&R);exists i;split;[exact I|split;[|exact R]].
unfold byte_align;rewrite w2n_align;change(w2n(key+pl)%w/8*8<floor).
assert(P:w2n(key+pl)%w=w2n key+w2n pl)by(rewrite<-(n2w_w2n pl);rewrite Yq by lia;rewrite n2w_w2n;reflexivity).
rewrite P;pose proof(N.mul_div_le(w2n key+w2n pl)8 ltac:(lia));lia.
Qed.
Lemma YdnK {F}(s t:state 64 F)h hp out sec live kinds:
memory t=memory s ->globals t=globals s ->Ymg s h hp out sec live kinds ->Ymg t h hp out sec live kinds.
Proof. intros Mem G P;unfold Ymg,Yo in*;rewrite Mem,G;exact P. Qed.
Lemma YdnL {F}(s t:state 64 F)key len floor:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->(len=n2w 0 \/Yx2 s key len floor) ->(len=n2w 0 \/Yx2 t key len floor).
Proof. intros Mem D Be;unfold Yx2,YyM,YboA,Yhn;rewrite Mem,D,Be;auto. Qed.
 


Lemma YdnM:YUI=If(Cmp asm.Equal(Var Local(strlit "el"))(Var Local(strlit "rl")))
(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "ek");Var Local(strlit "rk");Var Local(strlit "el")]
(If(Cmp asm.NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))YcHz panLang.Skip))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
 
End Qalx.

Module Qaly.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO.
Import alignment.
Import Qal4 Qal3 QalS QalT QalU QBy QfD Qoc Qws Qad QaSf QalG Qa0 QalV QalX QalR QRm QalW Qaf.
 
Theorem YdnN {F}(s t:state 64 F)h hp out sec live kinds node v vl vp vn lo:
Ymg s h hp out sec live kinds ->live node ->kinds node=branch_block ->
Ya s(strlit "br")node ->Ya s v vp ->Ya s vl vn ->YgE s(w2n hp)lo live kinds ->
evaluate(YcDQ(strlit "br")v vl,s)=(None,t) ->YgE t(w2n hp)lo live kinds.
Proof.
intros Pool In Kn N Vp Vn Paths Run;pose proof Pool as(_&_&_&_&_&_&Blocks&_).
unfold YcDQ in Run;destruct(Ya4 _ _ _ _ Run)as(u&W1&W2).
destruct(header_store s u(strlit "br")node 160(Var Local v)vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "br")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u vl vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u t(strlit "br")node 168(Var Local vl)vn Nu Vu W2)as(Lt&Gt&S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
apply(YdmK s t hp node lo live kinds[160;168]Blocks In);[|exact D|exact Be| |exact Paths].
- intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[Ydl];lia|intros[E|E];discriminate E|cbn[Ydl];lia|intros[E|E];discriminate E].
- intros a Ch;rewrite S2,S1 in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction].
Qed.
Theorem YdnO {F}(start s t:state 64 F)h hp out sec live kinds node lf k l v vl key len vp vn i lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDP lf k l v vl)s ->
Ymg s h hp out sec live kinds ->live node ->kinds node=branch_block ->YzI hp h kinds live vp vn ->
Ya s(strlit "br")node ->Ya s k key ->Ya s l len ->Ya s v vp ->Ya s vl vn ->
lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->
eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w ->
evaluate(YcDP lf k l v vl,s)=(None,t) ->
YgE t(w2n(Yab hp(n2w 64)))lo(fun x=>live x \/x=hp)(Yht kinds hp leaf_block).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Paths Ks Run.
pose proof(YHU _ _ _ _ _ _ _ Run)as Ck.
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&ret&z&u&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")(YcDO k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[YcDO extra.OPT_MMAP eval]in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
assert(Hc:Ya callee(strlit "nib")(key+n2w 1)%w/\Ya callee(strlit "nlen")(len-n2w 1)%w/\
Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pac:YgE callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:Yp9 callee(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w)by exact Ks.
pose proof(YdmH start callee z h hp out sec live kinds _ _ vp vn ret lo M B AtLeaf Pc V H1 H2 H3 H4 Pac Ksc Alloc)as Pz.
destruct(Ydlx start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> &G&Below&Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:Ya entry(strlit "br")node)by(unfold entry;apply Yat;[congruence|exact Br]).
assert(Kk:Ya entry k key)by(unfold entry;apply Yat;[congruence|exact K]).
assert(Leaf:Ya entry lf hp)by apply YaS.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(YcDN s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(YcDM entry _ _ node key i Nb Kk KeyByte)as Addr.
destruct(YbH _ _ _(Var Local lf)_ _ Addr Leaf Write)as(_&Cell&Away).
destruct(evaluate_invariants _ _ _ _ Write)as(Dw&_&Bw&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
assert(KsN:Yht kinds hp leaf_block node=branch_block).
{ pose proof Pool as(_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks node In)as NF;pose proof(w2n_lt hp).
unfold Yht;destruct(decide(node=hp))as[->|_];[rewrite Kn in NF;cbn in NF;lia|exact Kn]. }
change(YgE u(w2n(Yab hp(n2w 64)))lo(fun x=>live x \/x=hp)(Yht kinds hp leaf_block)).
assert(Pe:YgE entry(w2n(Yab hp(n2w 64)))lo(fun x=>live x \/x=hp)(Yht kinds hp leaf_block))by exact Pz.
apply(YdmK entry u(Yab hp(n2w 64))node lo _ _[32+i*8]Blocks'(or_introl In));[|exact Dw|exact Bw| |exact Pe].
- intros o[<-|[]];rewrite KsN;split;[cbn[Ydl];lia|intros[E|E];discriminate E].
- intros a Ch;destruct(decide(a=slot_address node i))as[->|Ne];[exists(32+i*8);split;[cbn;tauto|reflexivity]|exfalso;exact(Ch(Away a Ne))].
Qed.
Lemma YdnP(len:word 64):len<>n2w 0 ->(len-n2w 1)%w=n2w(w2n len-1).
Proof.
intros Nz;assert(P:1<=w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
assert(E:len=(n2w(w2n len-1)+n2w 1)%w)by(rewrite word_add_n2w;replace(w2n len-1+1)with(w2n len)by lia;rewrite n2w_w2n;reflexivity).
rewrite E at 1;word_ring.
Qed.
Definition YdnQ {F}(s:state 64 F)floor lo live kinds k l:=exists key len,
Ya s k key/\Ya s l len/\Yp9 s floor lo live kinds key len.
 
Theorem YdnR {F}(start s t:state 64 F)(h kb hp out sec:word 64)live kinds node lf k l v vl lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Y8o lf k l v vl)s ->
Ymg s h hp out sec live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "br")node ->
lf<>strlit "br" ->lf<>k ->Ydm0 s h kb hp live kinds k l v vl ->w2n kb<=w2n hp ->
YgE s(w2n hp)lo live kinds ->YdnQ s(w2n hp)lo live kinds k l ->
evaluate(Y8o lf k l v vl,s)=(None,t) ->
exists next more ks,Ymg t h next out sec more ks/\w2n hp<=w2n next/\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\
locals t=locals s/\memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n node ->memory t a=memory s a) /\
YgE t(w2n next)lo more ks.
Proof.
intros M B At Pool In Kn Br FB FK(key&len&vp&vn&K&L&Vp&Vn&V&Key)KbHp Paths(key' &len' &K' &L' &Ks)Run.
assert(key'=key)as ->by(unfold Ya in K,K';rewrite K in K';injection K' as E;exact(eq_sym E)).
assert(len'=len)as ->by(unfold Ya in L,L';rewrite L in L';injection L' as E;exact(eq_sym E)).
pose proof(QfR.branch_guard s l len(n2w 0)L)as G.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
unfold Y8o in Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite YrY in Run by exact G.
destruct(Ydm2 s t h hp out sec live kinds node v vl vp vn Pool In Kn V Br Vp Vn Run)as(P&Lt&D&Be&Fr).
pose proof(YdnN s t h hp out sec live kinds node v vl vp vn lo Pool In Kn Br Vp Vn Paths Run)as PT.
exists hp,live,kinds;split;[exact P|split;[lia|split;[intros n I;now left|split;[intros n I;auto|]]]].
exact(conj Lt(conj D(conj Be(conj Fr PT)))).
- rewrite YnV in Run by exact G.
assert(Z1:len<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
destruct(Key Z1)as(i&I&Low&Byte).
cbn in AtB.
pose proof(w2n_lt hp)as HpL.
assert(Ks1:Yp9 s(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w).
{ rewrite(YdnP len Z1).
apply YdmE;[exact HpL|exact Ks|].
destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Z1;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
destruct(Ydm3 start s t h hp out sec live kinds node lf k l v vl key len vp vn i M B AtB Pool In Kn V Br K L Vp Vn FB FK(N.lt_le_trans _ _ _ Low KbHp)I Byte Run)
as(P&Lt&D&Be&Fr).
pose proof(YdnO start s t h hp out sec live kinds node lf k l v vl key len vp vn i lo M B AtB Pool In Kn V Br K L Vp Vn FB FK(N.lt_le_trans _ _ _ Low KbHp)I Byte Paths Ks1 Run)as PT.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
exists(Yab hp(n2w 64)),(fun x=>live x \/x=hp),(Yht kinds hp leaf_block).
split;[exact P|split;[pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P)))))))hp(or_intror eq_refl));lia|]].
split;[intros n[I'| ->];[now left|right;lia]|].
split;[intros n I';split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(YoT(kinds hp));lia|reflexivity]]|].
exact(conj Lt(conj D(conj Be(conj Fr PT)))).
Qed.
Theorem YdnS {F}(start s t:state 64 F)h hp out sec live kinds ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->
Ymg s h hp out sec live kinds ->
Ydm0 s h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
Ydm0 s h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
YgE s(w2n hp)lo live kinds ->
YdnQ s(w2n hp)lo live kinds(strlit "k1")(strlit "l1") ->YdnQ s(w2n hp)lo live kinds(strlit "k2")(strlit "l2") ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\exists next more ks,Ymg t h next out sec more ks/\more hp/\ks hp=branch_block/\
w2n hp<=w2n next/\(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\YgE t(w2n next)lo more ks.
Proof.
intros M B At Pool First Second Paths(key1&len1&Kk1&Ll1&Sk1)(key2&len2&Kk2&Ll2&Sk2)Run.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ymg en h hp out sec live kinds)by exact Pool.
assert(Pa:YgE en(w2n hp)lo live kinds)by exact Paths.
destruct(YTn start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(hq&Ptr&_&_&HAl0).
pose proof Pool as(Hp0&_);unfold Yo in Hp0;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Ptr in Hp0;injection Hp0 as Eq;subst hq.
pose proof(YdmI start en z h hp out sec live kinds val lo M B Enter Pe Pa Alloc)as PathsZ.
destruct(Ydly start en z h hp out sec live kinds val M B Enter Pe Alloc)as(-> &G0&Below0&Slots&Pool0).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=Y8o(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=Y8o(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaD one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaD two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yab hp(n2w 176))in*;set(live0:=fun n=>live n \/n=hp);set(ks0:=Yht kinds hp branch_block).
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof Pool0 as(_&_&_&_&_&_&Blocks0&_).
assert(Room0:w2n hp+176<=w2n h0)by(pose proof(proj1 Blocks0 hp(or_intror eq_refl))as X;unfold ks0,Yht in X;destruct(decide _)as[_|No];[exact X|contradiction]).
assert(R0:live0 hp)by(right;reflexivity).
assert(T0:ks0 hp=branch_block)by(unfold ks0,Yht;destruct(decide _);congruence).
assert(Grow0:forall n,live0 n ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same0:forall n,live n ->ks0 n=kinds n).
{ intros n I;unfold ks0,Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia|reflexivity]. }
assert(MemE:forall a,w2n a<w2n hp ->memory entry a=memory s a)by(intros a Lo;exact(Below0 a Lo)).
assert(F1:Ydm0 entry h hp h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ apply(Ydm1 s entry h hp hp h0 live kinds live0 ks0 _ _ _ _ First);
[intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate|exact Dz|exact Bz|exact MemE|lia|exact Grow0|exact Same0]. }
assert(F2:Ydm0 entry h hp h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ apply(Ydm1 s entry h hp hp h0 live kinds live0 ks0 _ _ _ _ Second);
[intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate|exact Dz|exact Bz|exact MemE|lia|exact Grow0|exact Same0]. }
assert(KS1:YdnQ entry(w2n h0)lo live0 ks0(strlit "k1")(strlit "l1")).
{ exists key1,len1;split;[apply Loc;[discriminate|exact Kk1]|split;[apply Loc;[discriminate|exact Ll1]|]].
apply(YdmC s entry hp h0 lo live kinds live0 ks0 key1 len1 HAl0 ltac:(lia)Dz Bz);[intros a A0;apply MemE;lia|exact Grow0|exact Same0|exact Sk1]. }
assert(PE:YgE entry(w2n h0)lo live0 ks0)by exact PathsZ.
destruct(YdnR start entry x h hp h0 out sec live0 ks0 hp _ _ _ _ _ lo M B At1 Pool0 R0 T0 Br ltac:(discriminate)ltac:(discriminate)F1 ltac:(lia)PE KS1 A)
as(h1&live1&ks1&P1&G1&Grow1&Old1&L1&D1&Be1&Fr1&PX).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:Ydm0 x h hp h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ apply(Ydm1 entry x h hp h0 h1 live0 ks0 live1 ks1 _ _ _ _ F2);
[intros name w _ W;unfold Ya;rewrite L1;exact W|exact D1|exact Be1|exact Fr1|exact G1|exact Grow1|intros n I;exact(proj2(Old1 n I))]. }
destruct(Old1 hp R0)as(R1&T1').
assert(Grow01:forall n,live1 n ->live n \/w2n hp<=w2n n).
{ intros n I;destruct(Grow1 n I)as[I0|U];[destruct(Grow0 n I0)as[I1|U'];[now left|right;lia]|right;lia]. }
assert(Same01:forall n,live n ->ks1 n=kinds n)by(intros n I;rewrite(proj2(Old1 n(or_introl I)));exact(Same0 n I)).
assert(KS2:YdnQ x(w2n h1)lo live1 ks1(strlit "k2")(strlit "l2")).
{ exists key2,len2;split;[unfold Ya;rewrite L1;apply Loc;[discriminate|exact Kk2]|split;[unfold Ya;rewrite L1;apply Loc;[discriminate|exact Ll2]|]].
apply(YdmC s x hp h1 lo live kinds live1 ks1 key2 len2 HAl0 ltac:(lia));
[rewrite D1;exact Dz|rewrite Be1;exact Bz|intros a A0;rewrite Fr1 by lia;apply MemE;lia|exact Grow01|exact Same01|exact Sk2]. }
destruct(YdnR start x y h hp h1 out sec live1 ks1 hp _ _ _ _ _ lo M B At2 P1 R1 ltac:(rewrite T1';exact T0)Bx ltac:(discriminate)ltac:(discriminate)X2 ltac:(lia)PX KS2 B2)
as(h2&live2&ks2&P2&G2&Grow2&Old2&L2&D2&Be2&Fr2&PY).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2].
destruct(Old2 hp R1)as(R2&T2).
split;[exact P2|split;[exact R2|split;[rewrite T2,T1';exact T0|split;[lia|split]]]].
- intros n I;destruct(Grow2 n I)as[I1|U];[destruct(Grow1 n I1)as[I0|U];[destruct I0 as[I0| ->];[now left|right;lia]|right;lia]|right;lia].
- split.
+intros n I;destruct(Old2 n(proj1(Old1 n(or_introl I))))as(J&K2);split;[exact J|rewrite K2,(proj2(Old1 n(or_introl I)));exact(Same0 n I)].
+split;[intros a Lo;change(memory y a=memory s a);rewrite Fr2 by exact Lo;rewrite Fr1 by exact Lo;exact(MemE a Lo)|exact PY].
Qed.
End Qaly.

Module Qalz.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME Qa6J Qa6K Qqg QG6 Qsc QaML Qyg Qp4 QSB Q0X QaKx Qalx Qaly QalX QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qab Qa7B Qa6 QalW QalV QalU QaSf QalG Qal4 Qal3 QalS QalT QBy Qad.
Definition YdnT {F}(t:state 64 F)(h hp out sec:word 64)live kinds r lo:=exists hp' more ks,
Ymg t h hp' out sec more ks/\YgC more r/\w2n hp<=w2n hp' /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\YgE t(w2n hp')lo more ks.
Lemma YdnU {F}(t:state 64 F)h hp out sec live kinds r lo:
Ymg t h hp out sec live kinds ->YgC live r ->YgE t(w2n hp)lo live kinds ->YdnT t h hp out sec live kinds r lo.
Proof. intros P R W;exists hp,live,kinds;split;[exact P|split;[exact R|split;[lia|split;[intros;now left|split;[intros;auto|exact W]]]]]. Qed.
Lemma YdnV {F}(t:state 64 F)h hp hp1 out sec live kinds live1 kinds1 r lo:
w2n hp<=w2n hp1 ->(forall n,live1 n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->live1 n/\kinds1 n=kinds n) ->
YdnT t h hp1 out sec live1 kinds1 r lo ->YdnT t h hp out sec live kinds r lo.
Proof.
intros G1 Up1 Old1(hp' &more&ks&P&R&G&Up&Old&W);exists hp',more,ks;split;[exact P|split;[exact R|split;[lia|split]]].
- intros n Mn;destruct(Up n Mn)as[I|U];[destruct(Up1 n I)as[J|U'];[now left|right;lia]|right;lia].
- split;[|exact W].
intros n I;destruct(Old1 n I)as(I1&K1);destruct(Old n I1)as(I2&K2);split;[exact I2|rewrite K2,K1;reflexivity].
Qed.
Lemma YdnW {F}(s t:state 64 F)floor lo live kinds:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YgE s floor lo live kinds ->YgE t floor lo live kinds.
Proof. intros Mem D Be;unfold YgE,Yvk,Ywa,Yx2,YyM,YboA,Yhn;rewrite Mem,D,Be;auto. Qed.
Lemma YdnX {F}(s t:state 64 F)floor lo live kinds key len:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yp9 s floor lo live kinds key len ->Yp9 t floor lo live kinds key len.
Proof. intros Mem D Be;unfold Yp9,Yx2,YyM,YboA,Yhn;rewrite Mem,D,Be;auto. Qed.
Lemma YdnY(a b:word 64):w2n b<=w2n a ->(a-b)%w=n2w(w2n a-w2n b).
Proof.
intros Le;assert(E:a=(n2w(w2n a-w2n b)+b)%w)by(rewrite<-(n2w_w2n b)at 2;rewrite word_add_n2w;replace(w2n a-w2n b+w2n b)with(w2n a)by lia;rewrite n2w_w2n;reflexivity).
rewrite E at 1;word_ring.
Qed.
Theorem YdnZ {F}(start s t:state 64 F)h hp out sec live kinds x y z nib len child ret lo:
let call:=panLang.Call None(strlit "node_new_ext")[x;y;z]in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
Ymg s h hp out sec live kinds ->YgC live child ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds nib len ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\w2n hp<=w2n r/\YdnT t h hp out sec live kinds r lo.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE&_&BeE&_).
destruct(YcJ1 s t _ _ ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Cn).
assert(Pe:Ymg entry h hp out sec live kinds)by exact Pool.
assert(Pa:YgE entry(w2n hp)lo live kinds)by exact Paths.
assert(Ka:Yp9 entry(w2n hp)lo live kinds nib len)by exact Ks.
pose proof(YdmJ start entry u h hp out sec live kinds nib len child ret lo M B Site Pe Ch N Len Cn Pa Ka Run)as PU.
destruct(evaluate_invariants _ _ _ _ Run)as(DR&_&BeR&_).
destruct(Ydm5 start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(-> &_&_&Pu).
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
exists hp;split;[reflexivity|split;[lia|]].
exists(Yab hp(n2w 56)),(fun x=>live x \/x=hp),(Yht kinds hp extension_block).
split;[unfold Ymg,Yo in*;rewrite(f_equal fst MG:memory t=memory u),(f_equal snd MG:globals t=globals u);exact Pu|].
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pu)))))))hp(or_intror eq_refl))as Fit.
split;[right;right;reflexivity|split;[lia|split;[intros n[I| ->];[now left|right;lia]|]]].
split;[intros n I;split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia|reflexivity]]|].
apply(YdnW u t _ _ _ _(f_equal fst MG:memory t=memory u));[rewrite DE,DR;reflexivity|rewrite BeE,BeR;reflexivity|exact PU].
Qed.
Theorem Ydna {F}(start s t:state 64 F)h hp out sec live kinds nib pl br ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y27 s ->
Ymg s h hp out sec live kinds ->live br ->
Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds nib pl ->
evaluate(Y27,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\(r=br \/w2n hp<=w2n r) /\YdnT t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in Y27 in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\(r=br \/w2n hp<=w2n r) /\YdnT t h hp out sec live kinds r lo).
{ intro R;destruct(YlZ s t(Var Local(strlit "br"))br ret Z R)as(-> & ->);exists br;split;[reflexivity|split;[now left|]].
apply YdnU;[exact Pool|now right|exact Paths]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8q s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(YdnZ start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail)as(r&Rr&Hr&Gr);exists r;exact(conj Rr(conj(or_intror Hr)Gr)).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem Ydnb {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ3 s ->
Ymg s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzI hp h kinds live vp vn ->
((el-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(ek+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) ->
((rl-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(rk+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->
aligned 3 hp ->YgE s(w2n hp)lo live kinds ->
Yp9 s(w2n hp)lo live kinds ek el ->Yp9 s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(YcJ3,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\w2n hp<=w2n r/\YdnT t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof Mem as((_&Values&_) &_).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48&D56&_).
pose proof(Ydlr h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in YcJ3 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y27,s)=(Some(panSem.Return ret),t))in E.
pose proof(YZU _ _ _ _ _ _ _ _ E)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&Args&L&Run&End& ->).
assert(Enter:QJ.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt)by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))
by(apply Ydm6;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))
by(apply Ydm6;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn[extra.OPT_MMAP]in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
assert(I1:Ydm0 callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:Ydm0 callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:YdnQ callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(YdnY el pl Le1);rewrite<-(n2w_w2n pl)at 1;exact(YdmE s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:YdnQ callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(YdnY rl pl Le2);rewrite<-(n2w_w2n pl)at 1;exact(YdmE s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:YgE callee(w2n hp)lo live kinds)by exact Paths.
destruct(YdnS start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)
as(-> &next&more&ks&P&R&T&G&Up&Old&Frz&PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ&_&BZ&_).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state)in*end.
assert(Site:reached QG.entry_call start Y27 en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:Ya en(strlit "ek")ek/\Ya en(strlit "pl")pl/\Ya en(strlit "br")hp).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A&Pq&C).
assert(Pen:Ymg en h next out sec more ks)by exact P.
assert(PE:YgE en(w2n next)lo more ks)by exact PZ.
assert(KE:Yp9 en(w2n next)lo more ks ek pl).
{ change(Yp9 z(w2n next)lo more ks ek pl).
apply(YdmC callee z hp next lo live kinds more ks ek pl HAl G DZ BZ);
[intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(YdmF s _ lo live kinds ek el pl KsE Le1)]. }
destruct(Ydna start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End)as(r& -> &Fr&Gr).
exists r;split;[reflexivity|split;[destruct Fr as[->|Fr];lia|]].
exact(YdnV u h hp next out sec live kinds more ks r lo G Up Old Gr).
Qed.
Theorem Ydnc {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7w s ->
Ymg s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzI hp h kinds live vp vn ->
aligned 3 hp ->YgE s(w2n hp)lo live kinds ->
Yp9 s(w2n hp)lo live kinds ek el ->Yp9 s(w2n hp)lo live kinds rk rl ->
evaluate(Y7w,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\w2n hp<=w2n r/\YdnT t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old&_);pose proof KsR as(Incoming&_).
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPg(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6K.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0s en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:Ymg after h hp out sec live kinds)by exact(YdnK s after h hp out sec live kinds Mem G Pool).
pose proof(YdnL s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(YdnL s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->Ya s k w ->Ya after k w).
{ intros k w Ne W;unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W. }
pose proof(YdnW s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(YdnX s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(YdnX s after _ _ _ _ _ _ Mem D BE KsR)as RA.
apply(Ydnb start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);
try(apply Lw;[discriminate 1|assumption]).
- unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(YdnJ after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(YdnJ after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
Qed.
Lemma Ydnd {F}(s t:state 64 F)n ptr len ret:
Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(YcHz,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s/\be t=be s/\forall a,memory t a<>memory s a ->a=(n+n2w 48)%w \/a=(n+n2w 56)%w.
Proof.
intros N P L E;destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_);split;[exact D|split;[exact Be|]].
unfold YcHz in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(YlZ v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
intros a Ch;change(memory v a<>memory s a)in Ch;rewrite S2,S1 in Ch.
destruct(decide(a=(n+n2w 56)%w))as[->|_];[now right|];destruct(decide(a=(n+n2w 48)%w))as[->|_];[now left|contradiction].
Qed.
Theorem Ydne {F}(start s t:state 64 F)h hp out sec live kinds node rk rl ptr len ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->
Ydll s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->
aligned 3 hp ->YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds rk rl ->
Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\(r=node \/w2n hp<=w2n r) /\YdnT t h hp out sec live kinds r lo.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(Ydlv s h ptr len hp out sec live kinds)St)as(Pool&V).
destruct(Ydm9 s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek&el&K&Lk&KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yzc s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yzc a node 40 el v Na Lk A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&Pv&Ln).
change(evaluate(Seq YUI Y7w,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YUI Y7w)en)in Site.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Sen:Ydll en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YUI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-.
rewrite YdnM in Probe;apply YcI5 in Probe.
destruct(Ya8 _ _ _ _ _ _ _ _ Probe)as(vs&pc&ls&rt&vq&z' &u' &Args&Look&Compare&Tail& ->).
apply YcI5 in Tail;rewrite C in Look.
pose proof(YPg(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock en))z' _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Wl:forall k w,k<>strlit "eq" ->Ya en k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:Ydll entry h ptr len hp out sec live kinds).
{ unfold Ydll,Yo in*;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:Ya entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:Ya entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:Ya entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(Ydnd entry u' node ptr len ret WN WPv WL Tail)as(Dt&Bt&Wt).
destruct(Ydlp entry u' h ptr len hp out sec live kinds node ret Se In Kn
WN WPv WL Tail)as(-> &Su&_).
exists node;split;[reflexivity|split;[now left|]].
apply YdnU;[exact(proj1(proj1(Ydlv _ h ptr len hp out sec live kinds)Su))|now right|].
destruct(evaluate_invariants _ _ _ _ Compare)as(Dc&_&Bc&_).
pose proof St as(_&_&_&_&_&_&Blocks&_).
assert(PEn:YgE entry(w2n hp)lo live kinds).
{ apply(YdnW en entry _ _ _ _(f_equal fst Obs:memory entry=memory en));[exact Dc|exact Bc|exact WP]. }
apply(YdmK entry u' hp node lo live kinds[48;56]Blocks In);[|exact Dt|exact Bt| |exact PEn].
+intros o[<-|[<-|[]]];rewrite Kn;split;cbn[Ydl];try lia;intros _;split;discriminate.
+intros a0 Ch;destruct(Wt a0 Ch)as[->| ->];[exists 48|exists 56];split;cbn;tauto.
- destruct(YcL1 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Pm:Ymg mid h hp out sec live kinds)by(apply(YdnK en mid h hp out sec live kinds Mem G);exact Pool).
refine(match Ydnc start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn _ _ _ _ _ _ _ _ _ _ _ _ _ with ex_intro _ r(conj Rr(conj Hr Gr))=>ex_intro _ r(conj Rr(conj(or_intror Hr)Gr))end);
try(unfold Ya;rewrite Loc;assumption).
+exact V.
+exact HAl.
+exact(YdnW en mid _ _ _ _ Mem D BE WP).
+exact(YdnX en mid _ _ _ _ _ _ Mem D BE KsE).
+exact(YdnX en mid _ _ _ _ _ _ Mem D BE KsR).
+exact Run.
Qed.
End Qalz.

Module Qam0.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME Qa6J Qa6K Qqg QG6 Qsc QaML Qyg Qp4 QSB Q0X QaKx Qalx QalX QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qab Qa7B Qa6 QalW QalV QalU QaSf QalG Qal4 Qal3 QalS QalT QBy Qad Qalz QaKI Q4Z QalJ QalL Qaly.
 
Definition slot_expr(brn:mlstring)(ie:exp 64):exp 64:=Op asm.Add[Var Local brn;panLang.Const(n2w 32);Panop Mul[ie;panLang.Const(n2w 8)]].
Lemma Ydnf {F}(s:state 64 F)brn ie node i:
Ya s brn node ->eval s ie=Some(ValWord(n2w i)) ->eval s(slot_expr brn ie)=Some(ValWord(slot_address node i)).
Proof.
intros B R;unfold slot_expr;cbn[eval extra.OPT_MMAP];rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Theorem Ydng {F}(s t:state 64 F)h hp out sec live kinds node brn ie cn c i lo:
Ymg s h hp out sec live kinds ->live node ->kinds node=branch_block ->i<16 ->
Ya s brn node ->eval s ie=Some(ValWord(n2w i)) ->Ya s cn c ->YgC live c ->c<>node ->
YgE s(w2n hp)lo live kinds ->
evaluate(panLang.Store(slot_expr brn ie)(Var Local cn),s)=(None,t) ->
Ymg t h hp out sec live kinds/\YgE t(w2n hp)lo live kinds/\locals t=locals s/\
memaddrs t=memaddrs s/\be t=be s/\(forall a,a<>slot_address node i ->memory t a=memory s a).
Proof.
intros Pool In Kn I Br Ie Cn Ch Ne Paths Run.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(Ydnf s brn ie node i Br Ie)as Addr.
destruct(YbH _ _ _(Var Local cn)_ _ Addr Cn Run)as(_&Cell&Away).
destruct(Ybj _ _ _ _ Run)as(Loc&Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp)as HpL.
assert(MemT:forall a,memory t a=if decide(a=slot_address node i)then panSem.Word c else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
split;[|split;[|split;[exact Loc|split;[exact D|split;[exact Be|intros a Na;exact(Away a Na)]]]]].
- apply(Ydlz s t h hp out sec live kinds Pool Gl).
+exact(Ydlu h hp kinds live node i c(memory s)(memory t)Blocks In Kn I Ch Ne Mem MemT).
+apply Away;unfold slot_address;intro E;apply(Ydln h hp node kinds live(32+i*8)Blocks In(Ap node In)Room);
[rewrite Kn;cbn[Ydl];lia|exact E].
- apply(YdmK s t hp node lo live kinds[32+i*8]Blocks In);[|exact D|exact Be| |exact Paths].
+intros o[<-|[]];rewrite Kn;split;[cbn[Ydl];lia|intros[E|E];discriminate E].
+intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
Qed.


Lemma Ydnh {F}(s:state 64 F)a b x y:
Ya s a x ->Ya s b y ->eval s(LoadByte(Op asm.Add[Var Local a;Var Local b]))=eval s(LoadByte(panLang.Const(x+y)%w)).
Proof. intros X Y;cbn[eval extra.OPT_MMAP];rewrite X,Y;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition Ydni(ie:exp 64)(cn:string):prog 64:=panLang.Store(slot_expr(strlit "br")ie)(Var Local(strlit cn)).
Definition ext_A:prog 64:=If(Cmp asm.Equal(Var Local(strlit "sal"))(panLang.Const(n2w 1)))
(Ydni(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))"child")panLang.Skip.
Definition ext_B:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 1))(Var Local(strlit "sal")))
(DecCall(strlit "ex")One(strlit "node_new_ext")[Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl");panLang.Const(n2w 1)];
Op asm.Sub[Var Local(strlit "sal");panLang.Const(n2w 1)];Var Local(strlit "child")]
(Ydni(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))"ex"))panLang.Skip.
Definition Ydnj:prog 64:=DecCall(strlit "lf")One(strlit "node_new_leaf")[Op asm.Add[Var Local(strlit "rk");Var Local(strlit "pl");panLang.Const(n2w 1)];
Op asm.Sub[Var Local(strlit "kal");panLang.Const(n2w 1)];Var Local(strlit "vptr");Var Local(strlit "vlen")](Ydni(Var Local(strlit "idx"))"lf").
Definition Ydnk:prog 64:=If(Cmp asm.NotEqual(panLang.Load One(slot_expr(strlit "br")(Var Local(strlit "idx"))))(panLang.Const(n2w 0)))
(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 11)])panLang.Skip.
Definition ext_C:prog 64:=If(Cmp asm.Equal(Var Local(strlit "kal"))(panLang.Const(n2w 0)))(YcDQ(strlit "br")(strlit "vptr")(strlit "vlen"))
(Dec(strlit "idx")One(LoadByte(Op asm.Add[Var Local(strlit "rk");Var Local(strlit "pl")]))(Seq Ydnk Ydnj)).
Definition Ydnl:prog 64:=Dec(strlit "kal")One(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])(Seq ext_C(panLang.Return(Var Local(strlit "br")))).
Definition Ydnm:prog 64:=Dec(strlit "sal")One(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])(Seq ext_A(Seq ext_B Ydnl)).
Definition Ydnn:prog 64:=
Dec(strlit "seg")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32)]))
(Dec(strlit "sl")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 40)]))
(Dec(strlit "child")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))
(DecCall(strlit "br")One(strlit "node_new_branch")[]Ydnm))).
Lemma Ydno:Yh guestFn__split_extension=Ydnn.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydnp(rk pl rl:word 64):w2n pl<w2n rl ->
(rk+(pl+n2w 1))%w=(rk+n2w(w2n pl+1))%w/\((rl-pl)-n2w 1)%w=n2w(w2n rl-(w2n pl+1)).
Proof.
intros Lt;split;[rewrite<-(n2w_w2n pl)at 1;rewrite word_add_n2w;reflexivity|].
rewrite(YdnY rl pl ltac:(lia)).
rewrite(YdnY(n2w(w2n rl-w2n pl))(n2w 1));rewrite !w2n_n2w,!N.mod_small;try(pose proof(w2n_lt rl);change(dimword 64)with 18446744073709551616 in*;lia).
f_equal;lia.
Qed.
 
Theorem witness_ext_C {F}(start s t:state 64 F)h hp out sec live kinds br rk rl pl vp vn lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ext_C s ->
Ymg s h hp out sec live kinds ->live br ->kinds br=branch_block ->YzI hp h kinds live vp vn ->
Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "pl")pl ->Ya s(strlit "kal")(rl-pl)%w ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->w2n pl<=w2n rl ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds rk rl ->
evaluate(ext_C,s)=(None,t) ->
exists next more ks,Ymg t h next out sec more ks/\w2n hp<=w2n next/\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\YgE t(w2n next)lo more ks/\
(forall k w,k<>strlit "idx" ->k<>strlit "lf" ->Ya s k w ->Ya t k w) /\
memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br Rk Pl Kal Vp Vn Le Paths Ks Run.
pose proof(QfR.branch_guard s _ _(n2w 0)Kal)as G.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
pose proof(w2n_lt hp)as HpL.
unfold ext_C in Run.
destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Z.
- rewrite YrY in Run by exact G.
destruct(Ydm2 s t h hp out sec live kinds br _ _ vp vn Pool In Kn V Br Vp Vn Run)as(P&Lt&D&Be&FrT).
pose proof(YdnN s t h hp out sec live kinds br _ _ vp vn lo Pool In Kn Br Vp Vn Paths Run)as PT.
exists hp,live,kinds;split;[exact P|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact PT|]]]]].
split;[intros k w _ _ W;unfold Ya;rewrite Lt;exact W|exact(conj D(conj Be FrT))].
- rewrite YnV in Run by exact G.
cbn in AtB.
assert(Z1:(rl-pl)%w<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
assert(Lt:w2n pl<w2n rl).
{ destruct(N.eq_dec(w2n pl)(w2n rl))as[E|E];[exfalso;apply Z1;assert(pl=rl)as ->by(rewrite<-(n2w_w2n pl),<-(n2w_w2n rl),E;reflexivity);word_ring|lia]. }
pose proof Ks as(Sl&_).
destruct(YdnJ s rk rl pl(w2n hp)HpL Sl Le Z1)as(i&I&Low&Byte).
destruct(YdU _ _ _ _ _ _ Run)as(vi&u&Vi&Body& ->).
rewrite(Ydnh s _ _ rk pl Rk Pl),Byte in Vi;injection Vi as<-.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in Body.
pose proof(reached_child _ _ _ _ _ _ AtB(dec_run _ _ _ _ s _ ltac:(rewrite(Ydnh s _ _ rk pl Rk Pl);exact Byte)eq_refl))as At1.
destruct(Ya4 _ _ _ _ Body)as(u1&Guard&Leaf).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(YMt _ _ s1 u1 C Guard)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Guard))as AtL.
assert(W1:forall k w,k<>strlit "idx" ->Ya s k w ->Ya s1 k w)by(intros k w Ne W;unfold s1;apply Yat;[congruence|exact W]).
pose proof(YHU _ _ _ _ _ _ _ Leaf)as Ck.
destruct(Yhk _ _ _ _ _ _ _ Leaf)as(vs&b&ls&sh&ret&z&u2&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s1(strlit "node_new_leaf")_ b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ AtL(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
assert(Rk1:Ya s1(strlit "rk")rk)by(apply W1;[discriminate|exact Rk]).
assert(Pl1:Ya s1(strlit "pl")pl)by(apply W1;[discriminate|exact Pl]).
assert(Kal1:Ya s1(strlit "kal")(rl-pl)%w)by(apply W1;[discriminate|exact Kal]).
assert(Vp1:Ya s1(strlit "vptr")vp)by(apply W1;[discriminate|exact Vp]).
assert(Vn1:Ya s1(strlit "vlen")vn)by(apply W1;[discriminate|exact Vn]).
cbn[extra.OPT_MMAP eval]in Args;rewrite Rk1,Pl1,Kal1,Vp1,Vn1 in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in Look;change(code s1)with(code s)in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
destruct(Ydnp rk pl rl Lt)as(E1&E2).
assert(Hc:Ya callee(strlit "nib")(rk+(pl+n2w 1))%w/\Ya callee(strlit "nlen")((rl-pl)-n2w 1)%w/\
Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
assert(Pac:YgE callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:Yp9 callee(w2n hp)lo live kinds(rk+(pl+n2w 1))%w((rl-pl)-n2w 1)%w).
{ rewrite E1,E2;change(Yp9 s(w2n hp)lo live kinds(rk+n2w(w2n pl+1))%w(n2w(w2n rl-(w2n pl+1)))).
apply YdmE;[exact HpL|exact Ks|lia]. }
pose proof(YdmH start callee z h hp out sec live kinds _ _ vp vn ret lo M B AtLeaf Pc V H1 H2 H3 H4 Pac Ksc Alloc)as Pz.
destruct(Ydlx start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> &G0&Below&Pool').
set(entry:=set_var(strlit "lf")(ValWord hp)(set_locals(locals s1)z))in Write.
assert(Pe:Ymg entry h(Yab hp(n2w 64))out sec(fun x=>live x \/x=hp)(Yht kinds hp leaf_block))by exact Pool'.
assert(PE:YgE entry(w2n(Yab hp(n2w 64)))lo(fun x=>live x \/x=hp)(Yht kinds hp leaf_block))by exact Pz.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[Ydl]in BF.
assert(KsB:Yht kinds hp leaf_block br=branch_block)by(unfold Yht;destruct(decide(br=hp))as[->|_];[lia|exact Kn]).
assert(Be:Ya entry(strlit "br")br)by(unfold entry;apply Yat;[discriminate|apply W1;[discriminate|exact Br]]).
assert(Ie:eval entry(Var Local(strlit "idx"))=Some(ValWord(n2w i)))
by(cbn[eval];unfold entry;change(Ya(set_var(strlit "lf")(ValWord hp)(set_locals(locals s1)z))(strlit "idx")(n2w i));apply Yat;[discriminate|change(Ya s1(strlit "idx")(n2w i));apply YaS]).
assert(Lf:Ya entry(strlit "lf")hp)by apply YaS.
destruct(Ydng entry u2 h _ out sec _ _ br _ _ _ hp i lo Pe(or_introl In)KsB I Be Ie Lf(or_intror(or_intror eq_refl))ltac:(intro E;subst br;lia)PE Write)
as(Pu&PathU&Lu&Du&Bu&FrS).
exists(Yab hp(n2w 64)),(fun x=>live x \/x=hp),(Yht kinds hp leaf_block).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp(or_intror eq_refl))as Fit.
split;[exact Pu|split;[lia|split;[intros n[I'| ->];[now left|right;lia]|split]]].
+intros n I';split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(YoT(kinds hp));lia|reflexivity]].
+split;[exact PathU|split].
*intros k w N1 N2 W.
apply YcJ;[congruence|].
apply YcJ;[congruence|].
unfold Ya;rewrite Lu;unfold entry;apply Yat;[congruence|apply W1;[exact N1|exact W]].
*destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
split;[change(memaddrs u2=memaddrs s);rewrite Du;exact Dz|split;[change(be u2=be s);rewrite Bu;exact Bz|]].
intros a A;change(memory u2 a=memory s a);rewrite FrS;[apply Below;lia|].
intro E0;subst a;unfold slot_address in A;rewrite Yq in A by lia;lia.
Qed.
Lemma Ydnq {F}(s:state 64 F)g p q t:
(exists w,eval s g=Some(ValWord w)) ->evaluate(If g p q,s)=(None,t) ->
exists w,eval s g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then p else q),s)=(None,t).
Proof.
intros(w&G)E;exists w;split;[exact G|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E;destruct(negb _);exact E.
Qed.
Lemma Ydnr {F}(s:state 64 F)c k w e:Ya s k w ->(e=Var Local k) ->
forall x,(x=Cmp c e(panLang.Const(n2w 1)) \/x=Cmp c(panLang.Const(n2w 1))e) ->exists v,eval s x=Some(ValWord v).
Proof. intros H ->x[->| ->];cbn[eval];rewrite H;eexists;reflexivity. Qed.
 
Theorem witness_ext_A {F}(s t:state 64 F)h hp out sec live kinds br seg pl child sal i lo:
Ymg s h hp out sec live kinds ->live br ->kinds br=branch_block ->i<16 ->
Ya s(strlit "br")br ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "sal")sal ->
Ya s(strlit "child")child ->YgC live child ->child<>br ->
eval s(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i)) ->YgE s(w2n hp)lo live kinds ->
evaluate(ext_A,s)=(None,t) ->
Ymg t h hp out sec live kinds/\YgE t(w2n hp)lo live kinds/\locals t=locals s/\
memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros Pool In Kn I Br Seg Pl Sal Ch Lc Ne Byte Paths Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[Ydl]in BF;pose proof(w2n_lt hp).
unfold ext_A in Run;destruct(Ydnq s _ _ _ t(Ydnr s _ _ _ _ Sal eq_refl _(or_introl eq_refl))Run)as(w&_&R).
destruct(negb _).
- destruct(Ydng s t h hp out sec live kinds br _ _ _ child i lo Pool In Kn I Br
ltac:(rewrite(Ydnh s _ _ seg pl Seg Pl);exact Byte)Ch Lc Ne Paths R)as(P&Pt&L&D&Be&Fr).
split;[exact P|split;[exact Pt|split;[exact L|split;[exact D|split;[exact Be|]]]]].
intros a A;apply Fr;intro E;subst a;unfold slot_address in A;rewrite Yq in A by lia;lia.
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as<-.
split;[exact Pool|split;[exact Paths|split;[reflexivity|split;[reflexivity|split;[reflexivity|reflexivity]]]]].
Qed.
 
Theorem witness_ext_B {F}(start s t:state 64 F)h hp out sec live kinds br seg sl pl child i lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ext_B s ->
Ymg s h hp out sec live kinds ->live br ->kinds br=branch_block ->i<16 ->
Ya s(strlit "br")br ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "sal")(sl-pl)%w ->
Ya s(strlit "child")child ->YgC live child ->w2n pl<w2n sl ->
w2n(byte_align(seg+pl)%w)<w2n hp ->eval s(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i)) ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds seg sl ->
evaluate(ext_B,s)=(None,t) ->
exists next more ks,Ymg t h next out sec more ks/\w2n hp<=w2n next/\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\YgE t(w2n next)lo more ks/\
(forall k w,k<>strlit "ex" ->Ya s k w ->Ya t k w) /\memaddrs t=memaddrs s/\be t=be s/\
(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn I Br Seg Pl Sal Ch Lc Lt KeyLow Byte Paths Ks Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[Ydl]in BF;pose proof(w2n_lt hp)as HpL.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold ext_B in Run;destruct(Ydnq s _ _ _ t(Ydnr s _ _ _ _ Sal eq_refl _(or_intror eq_refl))Run)as(w&G&R).
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
destruct(negb _).
2:{ rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as<-.
exists hp,live,kinds;split;[exact Pool|split;[lia|split;[intros n I';now left|split;[intros n I';auto|split;[exact Paths|]]]]].
split;[intros;assumption|split;[reflexivity|split;[reflexivity|reflexivity]]]. }
pose proof(YHU _ _ _ _ _ _ _ R)as Ck.
destruct(Yhk _ _ _ _ _ _ _ R)as(vs&b&ls&sh&ret&z&u&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s(strlit "node_new_ext")_ b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtExt.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
destruct(Ydnp seg pl sl Lt)as(E1&E2).
assert(Hc:Ya callee(strlit "nib")(seg+(pl+n2w 1))%w/\Ya callee(strlit "nlen")((sl-pl)-n2w 1)%w/\Ya callee(strlit "child")child).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3).
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
assert(Pac:YgE callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:Yp9 callee(w2n hp)lo live kinds(seg+(pl+n2w 1))%w((sl-pl)-n2w 1)%w).
{ rewrite E1,E2;change(Yp9 s(w2n hp)lo live kinds(seg+n2w(w2n pl+1))%w(n2w(w2n sl-(w2n pl+1)))).
apply YdmE;[exact HpL|exact Ks|lia]. }
pose proof(YdmJ start callee z h hp out sec live kinds _ _ child ret lo M B AtExt Pc Lc H1 H2 H3 Pac Ksc Alloc)as Pz.
destruct(Ydm5 start callee z h hp out sec live kinds _ _ child ret M B AtExt Pc Lc H1 H2 H3 Alloc)as(-> &G0&Below&Pool').
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals s)z))in Write.
assert(Pe:Ymg entry h(Yab hp(n2w 56))out sec(fun x=>live x \/x=hp)(Yht kinds hp extension_block))by exact Pool'.
assert(PE:YgE entry(w2n(Yab hp(n2w 56)))lo(fun x=>live x \/x=hp)(Yht kinds hp extension_block))by exact Pz.
assert(KsB:Yht kinds hp extension_block br=branch_block)by(unfold Yht;destruct(decide(br=hp))as[->|_];[lia|exact Kn]).
assert(We:forall k w0,k<>strlit "ex" ->Ya s k w0 ->Ya entry k w0)by(intros k w0 Nk W;unfold entry;apply Yat;[congruence|exact W]).
assert(SegE:Ya entry(strlit "seg")seg)by(apply We;[discriminate|exact Seg]).
assert(PlE:Ya entry(strlit "pl")pl)by(apply We;[discriminate|exact Pl]).
assert(BrE:Ya entry(strlit "br")br)by(apply We;[discriminate|exact Br]).
assert(Ie:eval entry(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))=Some(ValWord(n2w i))).
{ rewrite(Ydnh entry _ _ seg pl SegE PlE).
rewrite(YcDN s entry _ Dz Bz);[exact Byte|change(memory z(byte_align(seg+pl)%w)=memory s(byte_align(seg+pl)%w));apply Below;exact KeyLow]. }
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
destruct(Ydng entry u h _ out sec _ _ br _ _ _ hp i lo Pe(or_introl In)KsB I BrE Ie Ex(or_intror(or_intror eq_refl))ltac:(intro E;subst br;lia)PE Write)
as(Pu&PathU&Lu&Du&Bu&Fu).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp(or_intror eq_refl))as Fit.
exists(Yab hp(n2w 56)),(fun x=>live x \/x=hp),(Yht kinds hp extension_block).
split;[exact Pu|split;[lia|split;[intros n[I'| ->];[now left|right;lia]|split]]].
- intros n I';split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(YoT(kinds hp));lia|reflexivity]].
- split;[exact PathU|split;[|split;[change(memaddrs u=memaddrs s);rewrite Du;exact Dz|split;[change(be u=be s);rewrite Bu;exact Bz|]]]].
+intros k w0 Nk W;apply YcJ;[congruence|];unfold Ya;rewrite Lu;exact(We k w0 Nk W).
+intros a A;change(memory u a=memory s a);rewrite Fu;[apply Below;lia|].
intro E;subst a;unfold slot_address in A;rewrite Yq in A by lia;lia.
Qed.
 
Theorem Ydns {F}(start s t:state 64 F)h hp out sec live kinds node rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__split_extension)s ->
Ymg s h hp out sec live kinds ->aligned 3 hp ->live node ->kinds node=extension_block ->YzI hp h kinds live vp vn ->
Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n rl ->
(forall key len,memory s(node+n2w 32)%w=panSem.Word key ->memory s(node+n2w 40)%w=panSem.Word len ->w2n pl<w2n len) ->
evaluate(Yh guestFn__split_extension,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\YdnT t h hp out sec live kinds hp lo/\
memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n hp ->memory t a=memory s a).
Proof.
intros M B At Pool HAl In Kn V N Rk Rl Pl Vp Vn Paths KsR LeR LtL E.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
destruct(Ydm9 s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg&sl&K32&K40&KsS).
pose proof(LtL seg sl K32 K40)as LtS.
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
assert(Lc:YgC live child).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHq]in Ed;rewrite K48 in Ed;exact Ed. }
pose proof KsS as(SlS&_).
assert(Z1:(sl-pl)%w<>n2w 0).
{ intro E0;rewrite(YdnY sl pl ltac:(lia))in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt sl);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(YdnJ s seg sl pl(w2n hp)HpL SlS ltac:(lia)Z1)as(i&I&KeyLow&Byte).
rewrite Ydno in At,E;unfold Ydnn in At,E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v1&u1&A1&_&At1&E1& ->).
pose proof(Yzc s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yat;[discriminate|exact N]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v2&u2&A2&_&At2&E2& ->).
pose proof(Yzc a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in*.
assert(N2:Ya a2(strlit "node")node)by(unfold a2;apply Yat;[discriminate|exact N1]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 E2)as(v3&u3&A3&_&At3&E3& ->).
pose proof(Yzc a2 node 48 child v3 N2 K48 A3)as ->.
set(a3:=set_var(strlit "child")(ValWord child)a2)in*.
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "child" ->Ya s k w ->Ya a3 k w).
{ intros k w X Y Z W;unfold a3,a2,a1;apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
destruct(YrX _ _ _ _ _ _ _ _ _ _ At3 E3)as(vs&pc&ls&rt&val&z&u4&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as C.
change(lookup_code(code a3)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;change(code a3)with(code s)in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ymg en h hp out sec live kinds)by exact Pool.
assert(Pa:YgE en(w2n hp)lo live kinds)by exact Paths.
pose proof(YdmI start en z h hp out sec live kinds val lo M B Enter Pe Pa Alloc)as PathsZ.
destruct(Ydly start en z h hp out sec live kinds val M B Enter Pe Alloc)as(-> &G0&Below0&Slots&Pool0).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
set(h0:=Yab hp(n2w 176))in*;set(live0:=fun n=>live n \/n=hp);set(ks0:=Yht kinds hp branch_block).
pose proof Pool0 as(_&_&_&_&_&_&Blocks0&_).
assert(Room0:w2n hp+176<=w2n h0)by(pose proof(proj1 Blocks0 hp(or_intror eq_refl))as X;unfold ks0,Yht in X;destruct(decide _)as[_|No];[exact X|contradiction]).
assert(T0:ks0 hp=branch_block)by(unfold ks0,Yht;destruct(decide _);congruence).
assert(Grow0:forall n,live0 n ->live n \/w2n hp<=w2n n)by(intros n[I0| ->];[now left|right;lia]).
assert(Same0:forall n,live n ->ks0 n=kinds n).
{ intros n I0;unfold ks0,Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I0);pose proof(YoT(kinds hp));lia|reflexivity]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(e4:=st)in*end.
assert(W4:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e4 k w).
{ intros k w X W;unfold e4,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W. }
assert(Br4:Ya e4(strlit "br")hp)by(unfold e4,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sl4:Ya e4(strlit "sl")sl)by(apply W4;[discriminate|unfold a3;apply Yat;[discriminate|apply YaS]]).
assert(Pl4:Ya e4(strlit "pl")pl)by(apply W4;[discriminate|apply W3;[discriminate..|exact Pl]]).
unfold Ydnm in Site,Tail.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v5&u5&A5&_&At5&E5& ->).
cbn[eval extra.OPT_MMAP]in A5;rewrite Sl4,Pl4 in A5;cbn in A5;injection A5 as<-.
set(a5:=set_var(strlit "sal")(ValWord(sl-pl)%w)e4)in*.
assert(W5:forall k w,k<>strlit "sal" ->Ya e4 k w ->Ya a5 k w)by(intros k w X W;unfold a5;apply Yat;[congruence|exact W]).
destruct(YaD ext_A _ a5 u5 ret eq_refl E5)as(u6&RA&T6).
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ RA))as Rest6.
destruct(YaD ext_B _ u6 u5 ret eq_refl T6)as(u7&RB&T7).
pose proof(reached_child _ _ _ _ _ _ Rest6(seq_left_run _ _ _))as AtB.
pose proof(reached_child _ _ _ _ _ _ Rest6(seq_right_run _ _ _ _ RB))as AtT.
assert(Seg5:Ya a5(strlit "seg")seg)by(apply W5;[discriminate|apply W4;[discriminate|unfold a3,a2;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]]).
assert(Pl5:Ya a5(strlit "pl")pl)by(apply W5;[discriminate|exact Pl4]).
assert(Br5:Ya a5(strlit "br")hp)by(apply W5;[discriminate|exact Br4]).
assert(Sal5:Ya a5(strlit "sal")(sl-pl)%w)by apply YaS.
assert(Ch5:Ya a5(strlit "child")child)by(apply W5;[discriminate|apply W4;[discriminate|apply YaS]]).
assert(Byte5:eval a5(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i))).
{ rewrite(YcDN s a5 _ Dz Bz);[exact Byte|change(memory z(byte_align(seg+pl)%w)=memory s(byte_align(seg+pl)%w));apply Below0;exact KeyLow]. }
assert(Lc0:YgC live0 child)by(destruct Lc as[Z|I0];[now left|right;left;exact I0]).
assert(ChNe:child<>hp).
{ intro E0;subst child;destruct Lc as[Z|I0];
[pose proof Pool as(_&_&Rm&_);rewrite Z in Rm;change(w2n(n2w 0:word 64))with 0 in Rm;lia|
pose proof(proj1 Blocks hp I0);pose proof(YoT(kinds hp));lia]. }
assert(P5:Ymg a5 h h0 out sec live0 ks0)by exact Pool0.
assert(Q5:YgE a5(w2n h0)lo live0 ks0)by exact PathsZ.
destruct(witness_ext_A a5 u6 h h0 out sec live0 ks0 hp seg pl child(sl-pl)%w i lo P5(or_intror eq_refl)T0 I Br5 Seg5 Pl5 Sal5 Ch5 Lc0 ChNe Byte5 Q5 RA)
as(P6&Q6&L6&D6&B6&F6).
assert(W6:forall k w,Ya a5 k w ->Ya u6 k w)by(intros k w W;unfold Ya;rewrite L6;exact W).
assert(Byte6:eval u6(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i))).
{ rewrite(YcDN a5 u6 _ D6 B6);[exact Byte5|apply F6;exact KeyLow]. }
assert(Mem6:forall a,w2n a<w2n hp ->memory u6 a=memory s a).
{ intros a A0;rewrite F6 by exact A0;change(memory z a=memory s a);exact(Below0 a A0). }
assert(Dm6:memaddrs u6=memaddrs s)by(rewrite D6;exact Dz).
assert(Be6:be u6=be s)by(rewrite B6;exact Bz).
assert(KS6:Yp9 u6(w2n h0)lo live0 ks0 seg sl).
{ apply(YdmC s u6 hp h0 lo live kinds live0 ks0 seg sl HAl ltac:(lia)Dm6 Be6);[intros a A0;apply Mem6;lia|exact Grow0|exact Same0|exact KsS]. }
destruct(witness_ext_B start u6 u7 h h0 out sec live0 ks0 hp seg sl pl child i lo M B AtB P6(or_intror eq_refl)T0 I
(W6 _ _ Br5)(W6 _ _ Seg5)(W6 _ _ Pl5)(W6 _ _ Sal5)(W6 _ _ Ch5)Lc0 LtS ltac:(lia)Byte6 Q6 KS6 RB)
as(h1&live1&ks1&P7&G7&Up7&Old7&Q7&W7&D7&B7&F7).
destruct(Old7 hp(or_intror eq_refl))as(R7&T7').
unfold Ydnl in AtT,T7.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ AtT T7)as(v8&u8&A8&_&At8&E8& ->).
assert(Rl7:Ya u7(strlit "rl")rl)by(apply W7;[discriminate|apply W6,W5;[discriminate|apply W4;[discriminate|apply W3;[discriminate..|exact Rl]]]]).
assert(Pl7:Ya u7(strlit "pl")pl)by(apply W7;[discriminate|apply W6;exact Pl5]).
cbn[eval extra.OPT_MMAP]in A8;rewrite Rl7,Pl7 in A8;cbn in A8;injection A8 as<-.
set(a8:=set_var(strlit "kal")(ValWord(rl-pl)%w)u7)in*.
assert(W8:forall k w,k<>strlit "kal" ->Ya u7 k w ->Ya a8 k w)by(intros k w X W;unfold a8;apply Yat;[congruence|exact W]).
destruct(YaD ext_C _ a8 u8 ret eq_refl E8)as(u9&RC&T9).
pose proof(reached_child _ _ _ _ _ _ At8(seq_left_run _ _ _))as AtC.
assert(Grow07:forall n,live1 n ->live n \/w2n hp<=w2n n).
{ intros n I0;destruct(Up7 n I0)as[J|U];[destruct(Grow0 n J)as[J'|U'];[now left|right;lia]|right;lia]. }
assert(Same07:forall n,live n ->ks1 n=kinds n)by(intros n I0;rewrite(proj2(Old7 n(or_introl I0)));exact(Same0 n I0)).
assert(Mem8:forall a,w2n a<w2n hp ->memory a8 a=memory s a).
{ intros a A0;change(memory u7 a=memory s a);rewrite F7 by exact A0;exact(Mem6 a A0). }
assert(Dm8:memaddrs a8=memaddrs s)by(change(memaddrs u7=memaddrs s);rewrite D7;exact Dm6).
assert(Be8:be a8=be s)by(change(be u7=be s);rewrite B7;exact Be6).
assert(KR8:Yp9 a8(w2n h1)lo live1 ks1 rk rl).
{ apply(YdmC s a8 hp h1 lo live kinds live1 ks1 rk rl HAl ltac:(lia)Dm8 Be8);[intros a A0;apply Mem8;lia|exact Grow07|exact Same07|exact KsR]. }
assert(V8:YzI h1 h ks1 live1 vp vn)by exact(Ydlq hp h1 h kinds ks1 live live1 vp vn V ltac:(lia)Grow07 Same07).
assert(Has8:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "child" ->k<>strlit "br" ->k<>strlit "sal" ->k<>strlit "ex" ->k<>strlit "kal" ->
Ya s k w ->Ya a8 k w).
{ intros k w X1 X2 X3 X4 X5 X6 X7 W;apply W8;[exact X7|apply W7;[exact X6|apply W6,W5;[exact X5|apply W4;[exact X4|apply W3;[exact X1|exact X2|exact X3|exact W]]]]]. }
assert(Br8:Ya a8(strlit "br")hp)by(apply W8;[discriminate|apply W7;[discriminate|apply W6;exact Br5]]).
assert(Rk8:Ya a8(strlit "rk")rk)by(apply Has8;[discriminate..|exact Rk]).
assert(Pl8:Ya a8(strlit "pl")pl)by(apply W8;[discriminate|exact Pl7]).
assert(Kal8:Ya a8(strlit "kal")(rl-pl)%w)by apply YaS.
assert(Vp8:Ya a8(strlit "vptr")vp)by(apply Has8;[discriminate..|exact Vp]).
assert(Vn8:Ya a8(strlit "vlen")vn)by(apply Has8;[discriminate..|exact Vn]).
destruct(witness_ext_C start a8 u9 h h1 out sec live1 ks1 hp rk rl pl vp vn lo M B AtC P7 R7 ltac:(rewrite T7';exact T0)V8
Br8 Rk8 Pl8 Kal8 Vp8 Vn8 LeR Q7 KR8 RC)as(h2&live2&ks2&P9&G9&Up9&Old9&Q9&W9&D9&B9&F9).
assert(Br9:Ya u9(strlit "br")hp)by(apply W9;[discriminate|discriminate|apply W8;[discriminate|apply W7;[discriminate|apply W6;exact Br5]]]).
destruct(YlZ u9 _(Var Local(strlit "br"))hp ret Br9 T9)as(-> & ->).
split;[reflexivity|split].
- exists h2,live2,ks2;split;[exact P9|split;[right;apply(proj1(Old9 hp R7))|split;[lia|split]]].
+intros n I0;destruct(Up9 n I0)as[J|U];[exact(Grow07 n J)|right;lia].
+split;[|exact Q9].
intros n I0;destruct(Old9 n(proj1(Old7 n(or_introl I0))))as(J&K9);split;[exact J|rewrite K9;exact(Same07 n I0)].
- split;[change(memaddrs u9=memaddrs s);rewrite D9;exact Dm8|split;[change(be u9=be s);rewrite B9;exact Be8|]].
intros a A0;change(memory u9 a=memory s a);rewrite F9 by exact A0;exact(Mem8 a A0).
Qed.
End Qam0.

Module Qam1.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME Qa6J Qa6K Qqg QG6 Qsc QaML Qyg Qp4 QSB Q0X QaKx Qalx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qab Qa7B Qa6 QalW QalG Qal4 QBy Qad Qalz QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR.
 
Theorem Ydnt h hp kinds live n c(m m':Yyy):
Yj6(w2n hp)live kinds ->live n ->kinds n=extension_block ->YgC live c ->c<>n ->
holds(YMZ h hp kinds live)m ->
(forall a,m' a=if decide(a=(n+n2w 48)%w)then panSem.Word c else m a) ->
holds(YMZ h hp kinds live)m'.
Proof.
intros Blocks In Kn Child Ne((G&V&C&E&B) &A)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48] ->o+8<=Ydl(kinds n))by(intros o Io;rewrite Kn;cbn[Ydl];destruct Io as[<-|[]];lia).
pose proof(Ydlh hp n live kinds[48]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>48 ->~List.In o[48])by(intros o O[E'|[]];lia).
assert(N48:m'(n+n2w 48)%w=panSem.Word c)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag&Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(YoT(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[YHq]in Ed|-*;try exact Ed.
+destruct(decide(k=n))as[->|Nk];[rewrite N48;exact Child|].
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros j J;unfold Ynf,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(YceP _ _ _ Cell)as(k&off&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K&_)|(K&_)];rewrite Kn in K;discriminate K|now left]].
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YoT(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+destruct(decide(k=n))as[->|Nk];[rewrite N48;cbn[theWord];exact Ne|].
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros j J;unfold Ynf,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[Ydl];lia|now left].
- intros k off Ik Key;pose proof(Ych0 _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;discriminate Key|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
 


 
Theorem Ydnu {F}(s t:state 64 F)h hp out sec live kinds slot r lo:
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->YgC live r ->
(slot<>n2w 0 ->exists parent,live parent/\((kinds parent=extension_block/\slot=(parent+n2w 48)%w) \/
(kinds parent=branch_block/\exists i,i<16/\slot=slot_address parent i)) /\r<>parent) ->
evaluate(Y4m,s)=(None,t) ->
Ymg t h hp out sec live kinds/\YgE t(w2n hp)lo live kinds/\
memaddrs t=memaddrs s/\be t=be s/\
((slot=n2w 0/\locals t=locals s|+ (strlit "result",ValWord r)) \/(slot<>n2w 0/\locals t=locals s/\memory t slot=panSem.Word r)).
Proof.
intros Pool Paths Sl R Lr Parent Run.
pose proof(QfR.branch_guard s _ _(n2w 0)Sl)as G.
unfold Y4m in Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
destruct(bool_decide(slot=n2w 0))eqn:Z.
- rewrite YrY in Run by exact G.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite R in Run.
destruct(is_valid_value _ _ _ _)eqn:Vv in Run;[|discriminate Run];injection Run as<-.
split;[exact Pool|split;[exact Paths|split;[reflexivity|split;[reflexivity|left]]]].
split;[apply(proj1(bool_decide_spec _));exact Z|reflexivity].
- rewrite YnV in Run by exact G.
assert(Nz:slot<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
destruct(Parent Nz)as(p&Ip&Pk&Ne).
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks p Ip)as PF;pose proof(w2n_lt hp)as HpL.
destruct(YbH _ _(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r Sl R Run)as(_&Cell&Away).
destruct(Ybj _ _ _ _ Run)as(Loc&Gl).
assert(MemT:forall a,memory t a=if decide(a=slot)then panSem.Word r else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
destruct Pk as[(Kp& ->)|(Kp&i&I& ->)].
+assert(Np:r<>p)by exact Ne.
split;[|split;[|split;[exact D|split;[exact Be|right;split;[exact Nz|split;[exact Loc|exact Cell]]]]]].
*apply(Ydlz s t h hp out sec live kinds Pool Gl).
-- exact(Ydnt h hp kinds live p r(memory s)(memory t)Blocks Ip Kp Lr Np Mem MemT).
-- apply Away;intro E0;apply(Ydln h hp p kinds live 48 Blocks Ip(Ap p Ip)Room);[rewrite Kp;cbn[Ydl];lia|exact E0].
*apply(YdmK s t hp p lo live kinds[48]Blocks Ip);[|exact D|exact Be| |exact Paths].
-- intros o[<-|[]];rewrite Kp;split;[cbn[Ydl];lia|intros _;split;discriminate].
-- intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction].
+assert(Np:r<>p)by exact Ne.
split;[|split;[|split;[exact D|split;[exact Be|right;split;[exact Nz|split;[exact Loc|exact Cell]]]]]].
*apply(Ydlz s t h hp out sec live kinds Pool Gl).
-- exact(Ydlu h hp kinds live p i r(memory s)(memory t)Blocks Ip Kp I Lr Np Mem MemT).
-- apply Away;unfold slot_address;intro E0;apply(Ydln h hp p kinds live(32+i*8)Blocks Ip(Ap p Ip)Room);[rewrite Kp;cbn[Ydl];lia|exact E0].
*apply(YdmK s t hp p lo live kinds[32+i*8]Blocks Ip);[|exact D|exact Be| |exact Paths].
-- intros o[<-|[]];rewrite Kp;split;[cbn[Ydl];lia|intros[E0|E0];discriminate E0].
-- intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
Qed.
Definition lv(n:string):exp 64:=Var Local(strlit n).
Definition key_at:exp 64:=Op asm.Add[lv "key";lv "level"].
Definition key_rest:exp 64:=Op asm.Sub[lv "klen";lv "level"].
Definition Ydnv(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(Some(Local,strlit "r"),None))(strlit f)args.
Definition Ydnw:prog 64:=Ydnv "node_new_leaf"[key_at;key_rest;lv "vptr";lv "vlen"].
Definition Ydnx:prog 64:=Ydnv "_insert_into_leaf"[lv "node";key_at;key_rest;lv "vptr";lv "vlen"].
Definition Ydny:prog 64:=Seq(Assign Local(strlit "r")(lv "node"))
(Seq(Assign Local(strlit "next_node")(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 48)])))
(Seq(Assign Local(strlit "next_slot")(Op asm.Add[lv "node";panLang.Const(n2w 48)]))
(Seq(Assign Local(strlit "next_level")(Op asm.Add[lv "level";lv "pl"]))(Assign Local(strlit "go")(panLang.Const(n2w 1)))))).
Definition Ydnz:prog 64:=DecCall(strlit "br")One(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]
(If(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))(Ydnv "node_new_ext"[lv "seg";lv "pl";lv "br"])(Assign Local(strlit "r")(lv "br"))).
Definition Ydo0:prog 64:=Dec(strlit "seg")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 32)]))
(Dec(strlit "sl")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 40)]))
(DecCall(strlit "pl")One(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]
(If(Cmp asm.Equal(lv "pl")(lv "sl"))Ydny Ydnz))).
Definition Ydo1:prog 64:=Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 160)])(lv "vptr"))
(Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 168)])(lv "vlen"))(Assign Local(strlit "r")(lv "node"))).
Definition Ydo2:prog 64:=Dec(strlit "idx")One(LoadByte key_at)
(Seq(Assign Local(strlit "r")(lv "node"))
(Seq(Assign Local(strlit "next_node")(panLang.Load One(slot_expr(strlit "node")(lv "idx"))))
(Seq(Assign Local(strlit "next_slot")(slot_expr(strlit "node")(lv "idx")))
(Seq(Assign Local(strlit "next_level")(Op asm.Add[lv "level";panLang.Const(n2w 1)]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))))).
Definition Ydo3:prog 64:=If(Cmp asm.Equal(lv "level")(lv "klen"))Ydo1 Ydo2.
Definition Ydo4:prog 64:=Dec(strlit "k")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 0)]))
(Seq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)
(Seq YXq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))Ydnx
(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))Ydo0 Ydo3)))).
Definition Ydo5:prog 64:=If(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))Ydnw Ydo4.


 
Lemma Ydo6 {F} g args(s t:state 64 F)w:code s=Yi ->eval s g=Some(ValWord w) ->w<>n2w 0 ->
evaluate(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)<>(None,t).
Proof.
intros C G Nz E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E.
assert(Ne:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide _)eqn:B;[apply(proj1(bool_decide_spec _))in B;contradiction|reflexivity]).
rewrite Ne in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];rewrite C in E;unfold lookup_code in E.
rewrite mpt_fail_lookup in E;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate _)as[[r|]z]eqn:B;[destruct r|];try discriminate E.
eapply Ya7w;exact B.
Qed.
End Qam1.

Module Qam2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
 
Definition Ydo7(p:prog 64):bool:=match p with
|If(Cmp _(Var Local k)_)(panLang.Call(Some(Some(Local,r),None))f _)_=>bool_decide(k=strlit "node") &&bool_decide(f=strlit "node_new_leaf")
|_=>false end.
Example choice_writers_exclusion:forallb(YaG Ydo7 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example choice_init_exclusion:forallb(YaG Ydo7 Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydo8 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Ydo7 p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT Ydo7 Yje choice_init_exclusion YfX(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel Ydo7 choice_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Theorem Ydo9 {F}(start s:state 64 F)p heap:mapped start ->base_addr start=n2w sourceBase ->
Ydo7 p=true ->reached QG.entry_call start p s ->Yo s heap ->aligned 3 heap/\sourceBase<=w2n heap.
Proof.
intros M Base Mark Path Hp;destruct(Ydo8 start s p M Base Mark Path)as(q&Ptr&Lo&_&A).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-;exact(conj A Lo).
Qed.
End Qam2.

Module Qam3.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa0 Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp.
Definition Y2y {F}(s:state 64 F)(h hp out sec:word 64)live kinds lo(key klen level vp vn node:word 64):=
Ymg s h hp out sec live kinds/\YgE s(w2n hp)lo live kinds/\YzI hp h kinds live vp vn/\
Yp9 s(w2n hp)lo live kinds key klen/\w2n level<=w2n klen/\
Ya s(strlit "key")key/\Ya s(strlit "klen")klen/\Ya s(strlit "level")level/\
Ya s(strlit "vptr")vp/\Ya s(strlit "vlen")vn/\Ya s(strlit "node")node/\YgC live node.
Definition YdoA {F}(t:state 64 F)(more:word 64->Prop)ks(ns nn node:word 64):=
more node/\((ks node=extension_block/\ns=(node+n2w 48)%w) \/(ks node=branch_block/\exists i,i<16/\ns=slot_address node i)) /\
memory t ns=panSem.Word nn/\YgC more nn/\nn<>node.
Definition YdoB {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(key klen level vp vn node:word 64):=
exists hp' more ks r,
Ymg t h hp' out sec more ks/\YgE t(w2n hp')lo more ks/\w2n hp<=w2n hp' /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\
Ya t(strlit "r")r/\YgC more r/\(r=node \/w2n hp<=w2n r) /\
(forall k w,(k=strlit "slot" \/k=strlit "result") ->Ya s k w ->Ya t k w) /\
((Ya t(strlit "go")(n2w 0)) \/
(Ya t(strlit "go")(n2w 1) /\exists nn ns nl,Ya t(strlit "next_node")nn/\Ya t(strlit "next_slot")ns/\
Ya t(strlit "next_level")nl/\r=node/\YdoA t more ks ns nn node/\w2n nl<=w2n klen/\
Yp9 t(w2n hp')lo more ks key klen/\YzI hp' h ks more vp vn/\
(forall k w,(k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->Ya t k w))).
 
Theorem YdoC {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydnw s ->
Y2y s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->Ya s(strlit "go")(n2w 0) ->
evaluate(Ydnw,s)=(None,t) ->YdoB s t h hp out sec live kinds lo key klen level vp vn(n2w 0).
Proof.
intros M B At(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&_&_)Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(Yq6 _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Ydnw,Ydnv in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hc:Ya callee(strlit "nib")(key+level)%w/\Ya callee(strlit "nlen")(klen-level)%w/\
Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
assert(Pac:YgE callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:Yp9 callee(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(YdnY klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yp9 s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdmE s _ lo live kinds key klen(w2n level)HpL Ks Le). }
pose proof(YdmH start callee z h hp out sec live kinds _ _ vp vn v lo M B AtL Pc V H1 H2 H3 H4 Pac Ksc Call)as Pz.
destruct(Ydlx start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(-> &_&_&Pool').
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp(or_intror eq_refl))as Fit.
exists(Yab hp(n2w 64)),(fun x=>live x \/x=hp),(Yht kinds hp leaf_block),hp.
split;[exact Pool'|split;[exact Pz|split;[lia|split;[intros n[I| ->];[now left|right;lia]|split]]]].
- intros n I;split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia|reflexivity]].
- split;[apply YaS|split;[right;right;reflexivity|split;[right;lia|split]]].
+intros k w Kk W;apply Yat;[destruct Kk as[->| ->];discriminate|exact W].
+left;apply Yat;[discriminate|exact Go].
Qed.
Ltac hw:=unfold Ya;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;repeat(destruct(decide _);try congruence).
 
Theorem YdoD {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->
Ya s(strlit "go")(n2w 0) ->evaluate(Ydo1,s)=(None,t) ->YdoB s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp)as HpL.
unfold Ydo1 in Run;destruct(Ya4 _ _ _ _ Run)as(u&W1&Rest);destruct(Ya4 _ _ _ _ Rest)as(u2&W2&A3).
destruct(header_store s u(strlit "node")node 160(lv "vptr")vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u(strlit "vlen")vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u u2(strlit "node")node 168(lv "vlen")vn Nu Vu W2)as(Lu2&Gu2&S2).
destruct(YcX _ _ _ _ A3)as(rv&Rv& ->).
assert(Nu2:Ya u2(strlit "node")node)by(unfold Ya;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as<-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ W2)as(D2&_&B2&_).
assert(MemT:forall a,memory u2 a=if decide(a=(node+n2w 168)%w)then panSem.Word vn else if decide(a=(node+n2w 160)%w)then panSem.Word vp else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
exists hp,live,kinds,node.
split.
- change(Ymg u2 h hp out sec live kinds).
apply(Ydlz s u2 h hp out sec live kinds Pool(eq_trans Gu2 Gu)).
+exact(Ydlt h hp kinds live node vp vn(memory s)(memory u2)Blocks In Kn Mem V MemT).
+rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(Ydln h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Ydl];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(Ydln h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Ydl];lia)E)|reflexivity].
- split;[change(YgE u2(w2n hp)lo live kinds);apply(YdmK s u2 hp node lo live kinds[160;168]Blocks In);
[intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[Ydl];lia|intros[E|E];discriminate E|cbn[Ydl];lia|intros[E|E];discriminate E]
|rewrite D2;exact D1|rewrite B2;exact B1
|intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|];destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]
|exact Paths]|].
split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[apply YaS|split;[right;exact In|split;[now left|split]]]]]].
+intros k w Kk W;apply Yat;[destruct Kk as[->| ->];discriminate|unfold Ya;rewrite Lu2,Lu;exact W].
+left;apply Yat;[discriminate|unfold Ya;rewrite Lu2,Lu;exact Go].
Qed.
Ltac hws H:=unfold Ya in*;cbn[set_var set_locals locals]in*;rewrite ?FLOOKUP_UPDATE;repeat(destruct(decide _));try congruence;exact H.
 
Theorem YdoE {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->level<>klen ->
Ya s(strlit "go")(n2w 0) ->evaluate(Ydo2,s)=(None,t) ->YdoB s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Ne Go Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(w2n_lt hp)as HpL.
assert(Lt:w2n level<w2n klen).
{ destruct(N.eq_dec(w2n level)(w2n klen))as[E|E];[exfalso;apply Ne;rewrite<-(n2w_w2n level),<-(n2w_w2n klen),E;reflexivity|lia]. }
assert(Z1:(klen-level)%w<>n2w 0).
{ intro E0;rewrite(YdnY klen level Le)in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt klen);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(YdnJ s key klen level(w2n hp)HpL(proj1 Ks)Le Z1)as(i&I&_&Byte).
unfold Ydo2,key_at,lv in Run.
destruct(YdU _ _ _ _ _ _ Run)as(vi&u&Vi&Body& ->).
rewrite(Ydnh s _ _ key level K Lv),Byte in Vi;injection Vi as<-.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in Body.
destruct(Ya4 _ _ _ _ Body)as(u1&A1&B1);destruct(YcX _ _ _ _ A1)as(v1&E1& ->).
assert(N1:Ya s1(strlit "node")node)by(unfold s1;apply Yat;[discriminate|exact N]).
cbn[eval]in E1;rewrite N1 in E1;injection E1 as<-.
set(s2:=set_var(strlit "r")(ValWord node)s1)in B1.
destruct(Ya4 _ _ _ _ B1)as(u2&A2&B2);destruct(YcX _ _ _ _ A2)as(v2&E2& ->).
assert(N2:Ya s2(strlit "node")node)by(unfold s2;apply Yat;[discriminate|exact N1]).
assert(I2:eval s2(Var Local(strlit "idx"))=Some(ValWord(n2w i)))by(cbn[eval];unfold s2,s1;change(Ya(set_var(strlit "r")(ValWord node)(set_var(strlit "idx")(ValWord(n2w i))s))(strlit "idx")(n2w i));apply Yat;[discriminate|apply YaS]).
pose proof(Ydnf s2 _ _ node i N2 I2)as Ad2.
destruct(YXB s2 _ _ v2 Ad2 E2)as(nn& -> &Mn).
set(s3:=set_var(strlit "next_node")(ValWord nn)s2)in B2.
destruct(Ya4 _ _ _ _ B2)as(u3&A3&B3);destruct(YcX _ _ _ _ A3)as(v3&E3& ->).
assert(N3:Ya s3(strlit "node")node)by(unfold s3;apply Yat;[discriminate|exact N2]).
assert(I3:eval s3(Var Local(strlit "idx"))=Some(ValWord(n2w i)))by(cbn[eval];unfold s3;change(Ya(set_var(strlit "next_node")(ValWord nn)s2)(strlit "idx")(n2w i));apply Yat;[discriminate|exact I2]).
rewrite(Ydnf s3 _ _ node i N3 I3)in E3;injection E3 as<-.
set(s4:=set_var(strlit "next_slot")(ValWord(slot_address node i))s3)in B3.
destruct(Ya4 _ _ _ _ B3)as(u4&A4&A5);destruct(YcX _ _ _ _ A4)as(v4&E4& ->).
assert(L4:Ya s4(strlit "level")level)by(unfold s4,s3,s2,s1;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Lv]]]]).
cbn[eval extra.OPT_MMAP]in E4;rewrite L4 in E4;cbn in E4;rewrite(proj1 WORD_ADD_0)in E4;injection E4 as<-.
destruct(YcX _ _ _ _ A5)as(v5&E5& ->);cbn[eval]in E5;injection E5 as<-.
assert(Step:w2n(level+n2w 1)%w=w2n level+1)by(rewrite word_add_n2w_w2n_l||(apply Yq;pose proof(w2n_lt klen);lia)).
destruct Mem as((Graph&_&_&Edges&_) &_).
destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHq]in Ed;specialize(Ed i I).
pose proof(Edges node In)as En;rewrite Kn in En;specialize(En i I).
unfold Ynf in Ed,En;change(memory s2(slot_address node i)=panSem.Word nn)in Mn;change(memory s(slot_address node i)=panSem.Word nn)in Mn;rewrite Mn in Ed,En;cbn[theWord]in Ed,En.
subst s1 s2 s3 s4.
exists hp,live,kinds,node.
split;[exact Pool|split;[exact Paths|split;[lia|split;[intros n I0;now left|split;[intros n I0;auto|]]]]].
split;[apply YcJ;[discriminate|hws N]|split;[right;exact In|split;[now left|split]]].
- intros k w Kk W;apply YcJ;[destruct Kk as[->| ->];discriminate|];destruct Kk as[->| ->];hws W.
- right;split;[apply YcJ;[discriminate|apply YaS]|].
exists nn,(slot_address node i),(level+n2w 1)%w.
split;[apply YcJ;[discriminate|hws N]|split;[apply YcJ;[discriminate|hws N]|split;[apply YcJ;[discriminate|hws N]|]]].
split;[reflexivity|split;[|split;[lia|split;[exact Ks|split;[exact V|]]]]].
+split;[exact In|split;[right;split;[exact Kn|exists i;auto]|split;[exact Mn|split;[exact Ed|exact En]]]].
+intros k w Kk W;apply YcJ;[destruct Kk as[->|[->|[->| ->]]];discriminate|];destruct Kk as[->|[->|[->| ->]]];hws W.
Qed.
 
Theorem YdoF {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydo0 s ->aligned 3 hp ->
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->
Ya s(strlit "go")(n2w 0) ->
evaluate(Ydo0,s)=(None,t) ->YdoB s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydm9 s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg&sl&K32&K40&KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph&_&_&Edges&_) &_).
assert(Lc:YgC live child)by(destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHq]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold Ydo0 in Run,At.
destruct(YdU _ _ _ _ _ _ Run)as(v1&u1&A1&R1& ->).
pose proof(Yzc s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in*.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yat;[discriminate|exact N]).
destruct(YdU _ _ _ _ _ _ R1)as(v2&u2&A2&R2& ->).
pose proof(Yzc a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in*.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya a2 k w)
by(intros k w X Y W;unfold a2,a1;apply Yat;[congruence|apply Yat;[congruence|exact W]]).
pose proof(YHU _ _ _ _ _ _ _ R2)as Ck.
destruct(Yhk _ _ _ _ _ _ _ R2)as(vs&b&ls&sh&pv&z&u3&Args&Look&Cpl&Rest& ->).
assert(Seg2:Ya a2(strlit "seg")seg)by(unfold a2;apply Yat;[discriminate|apply YaS]).
assert(Sl2:Ya a2(strlit "sl")sl)by apply YaS.
assert(K2:Ya a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:Ya a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:Ya a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code Yi(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite<-C;exact Look).
pose proof(YPg(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl)as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Qa6K.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")sl/\Ya en(strlit "bl")(klen-level)%w)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0s en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl)as(pl& -> &B1&B2).
rewrite(YdnY klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st)in*end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3&_&Be3&_).
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->Ya s k w ->Ya a3 k w).
{ intros k w X Y Z W;unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact(W2 k w X Y W)]. }
assert(Pl3:Ya a3(strlit "pl")pl)by apply YaS.
assert(Sl3:Ya a3(strlit "sl")sl)by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Sl2]).
assert(G:eval a3(Cmp asm.Equal(lv "pl")(lv "sl"))=Some(ValWord(if bool_decide(pl=sl)then n2w 1 else n2w 0)))
by(cbn[eval lv];rewrite Pl3,Sl3;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(continuation_run _ _ _ _ _ _ _ _ _ _ _
Enter Cpl eq_refl eq_refl))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(branch_run _ _ _ a3 _ G))as AtB.
assert(Kp:Ya a3(strlit "key")key)by(apply W3;[discriminate..|exact K]).
assert(Klp:Ya a3(strlit "klen")klen)by(apply W3;[discriminate..|exact Kl]).
assert(Lvp:Ya a3(strlit "level")level)by(apply W3;[discriminate..|exact Lv]).
assert(Np:Ya a3(strlit "node")node)by(apply W3;[discriminate..|exact N]).
assert(Vpp:Ya a3(strlit "vptr")vp)by(apply W3;[discriminate..|exact Vp]).
assert(Vnp:Ya a3(strlit "vlen")vn)by(apply W3;[discriminate..|exact Vn]).
assert(Gop:Ya a3(strlit "go")(n2w 0))by(apply W3;[discriminate..|exact Go]).
assert(Segp:Ya a3(strlit "seg")seg)by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Seg2]).
assert(Pool3:Ymg a3 h hp out sec live kinds)by exact(YdnK s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:YgE a3(w2n hp)lo live kinds)by exact(YdnW s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:Yp9 a3(w2n hp)lo live kinds key klen)by exact(YdnX s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
assert(KeepT:forall u k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen" \/k=strlit "go") ->
Ya u k w ->Ya(YcQ s(YcQ a1(YcQ a2 u(strlit "pl"))(strlit "sl"))(strlit "seg"))k w).
{ intros u k w Kk W;apply YcJ;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|].
apply YcJ;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|].
apply YcJ;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|exact W]. }
assert(KeepS:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen" \/k=strlit "go") ->
Ya s k w ->Ya a3 k w).
{ intros k w Kk W;apply W3;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate..|exact W]. }
destruct(bool_decide(pl=sl))eqn:Eq.
-  
apply(proj1(bool_decide_spec _))in Eq;subst pl.
rewrite YrY in Rest by exact G.
unfold Ydny in Rest.
destruct(Ya4 _ _ _ _ Rest)as(b1&X1&Y1);destruct(YcX _ _ _ _ X1)as(r1&E1& ->).
cbn[eval lv]in E1;rewrite Np in E1;injection E1 as<-.
set(b1:=set_var(strlit "r")(ValWord node)a3)in Y1.
destruct(Ya4 _ _ _ _ Y1)as(b2&X2&Y2);destruct(YcX _ _ _ _ X2)as(r2&E2& ->).
assert(Nb1:Ya b1(strlit "node")node)by(unfold b1;apply Yat;[discriminate|exact Np]).
pose proof(Ybd _ _ _(n2w 48)Nb1)as A48;unfold increment in A48.
destruct(YXB b1 _ _ r2 A48 E2)as(cw& -> &Mw).
change(memory a3(node+n2w 48)%w=panSem.Word cw)in Mw;rewrite Mem3,K48 in Mw;injection Mw as<-.
set(b2:=set_var(strlit "next_node")(ValWord child)b1)in Y2.
destruct(Ya4 _ _ _ _ Y2)as(b3&X3&Y3);destruct(YcX _ _ _ _ X3)as(r3&E3& ->).
assert(Nb2:Ya b2(strlit "node")node)by(unfold b2;apply Yat;[discriminate|exact Nb1]).
assert(A3:eval b2(Op asm.Add[lv "node";panLang.Const(n2w 48)])=Some(ValWord(node+n2w 48)%w))
by(unfold Ya in Nb2;cbn[eval extra.OPT_MMAP lv];rewrite Nb2;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite A3 in E3;injection E3 as<-.
set(b3:=set_var(strlit "next_slot")(ValWord(node+n2w 48)%w)b2)in Y3.
destruct(Ya4 _ _ _ _ Y3)as(b4&X4&X5);destruct(YcX _ _ _ _ X4)as(r4&E4& ->).
assert(Lb3:Ya b3(strlit "level")level)by(unfold b3,b2,b1;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Lvp]]]).
assert(Pb3:Ya b3(strlit "pl")sl)by(unfold b3,b2,b1;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Pl3]]]).
cbn[eval extra.OPT_MMAP lv]in E4;rewrite Lb3,Pb3 in E4;cbn in E4;rewrite(proj1 WORD_ADD_0)in E4;injection E4 as<-.
destruct(YcX _ _ _ _ X5)as(r5&E5& ->);cbn[eval]in E5;injection E5 as<-.
assert(Sum:w2n(level+sl)%w=w2n level+w2n sl).
{ rewrite<-(n2w_w2n sl)at 1;apply Yq;pose proof(w2n_lt klen);lia. }
subst b1 b2 b3.
exists hp,live,kinds,node.
split;[exact Pool3|split;[exact Paths3|split;[lia|split;[intros n I0;now left|split;[intros n I0;auto|]]]]].
assert(Lv3:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->
Ya(set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "next_level")(ValWord(level+sl)%w)(set_var(strlit "next_slot")(ValWord(node+n2w 48)%w)
(set_var(strlit "next_node")(ValWord child)(set_var(strlit "r")(ValWord node)a3)))))k w).
{ intros k w Kk W;pose proof(KeepS k w ltac:(destruct Kk as[->|[->|[->|[->|[->| ->]]]]];auto 8)W)as X.
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|exact X]. }
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[right;exact In|split;[now left|split]].
+intros k w Kk W;apply KeepT;[destruct Kk as[->| ->];auto 8|apply Lv3;[destruct Kk as[->| ->];auto 8|exact W]].
+right;split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]]|].
exists child,(node+n2w 48)%w,(level+sl)%w.
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[reflexivity|split].
*split;[exact In|split;[left;split;[exact Kn|reflexivity]|split;[change(memory a3(node+n2w 48)%w=panSem.Word child);rewrite Mem3;exact K48|split;[exact Lc|exact Cn]]]].
*split;[rewrite Sum;lia|split;[exact(YdnX a3 _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Ks3)|split;[exact V|]]].
intros k w Kk W;apply KeepT;[destruct Kk as[->|[->|[->| ->]]];auto 8|apply Lv3;[destruct Kk as[->|[->|[->| ->]]];auto 8|exact W]].
-  
assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite YnV in Rest by exact G.
unfold Ydnz in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(YHU _ _ _ _ _ _ _ Rest)as Ck2.
destruct(Yhk _ _ _ _ _ _ _ Rest)as(vs2&b2&ls2&sh2&bv&z5&u5&Args2&Look2&Split&Cont& ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)
by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP Yi(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(Yh guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as<-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\
Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn/\Ya c(strlit "pl")pl).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn&Hrk&Hrl&Hvp&Hvn&Hpl).
assert(Pc:Ymg c h hp out sec live kinds)by exact Pool3.
assert(Pac:YgE c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:Yp9 c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(YdnY klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yp9 a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdmE a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(YdnY klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as<-;exact LtS. }
destruct(Ydns start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V
Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1&more&ks&P1&Rh1&G1&Up1&Old1&Q1) &Dz5&Bz5&Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e k w)by(intros k w X W;unfold e;apply Yat;[congruence|exact W]).
assert(Br5:Ya e(strlit "br")hp)by apply YaS.
assert(Pe1:Ymg e h hp1 out sec more ks)by exact P1.
assert(Qe1:YgE e(w2n hp1)lo more ks)by exact Q1.
assert(KeepE:forall u k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "go") ->Ya u k w ->
Ya(YcQ s(YcQ a1(YcQ a2(YcQ a3 u(strlit "br"))(strlit "pl"))(strlit "sl"))(strlit "seg"))k w).
{ intros u k w Kk W;apply KeepT;[destruct Kk as[->|[->| ->]];auto 8|apply YcJ;[destruct Kk as[->|[->| ->]];discriminate|exact W]]. }
assert(KeepA:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "go") ->Ya s k w ->Ya e k w).
{ intros k w Kk W;apply We;[destruct Kk as[->|[->| ->]];discriminate|apply KeepS;[destruct Kk as[->|[->| ->]];auto 8|exact W]]. }
assert(PlE:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold Ya in PlE;rewrite PlE;reflexivity).
destruct(Ydnq e _ _ _ u5 GE Cont)as(gw&Gw&Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+destruct(Yq6 _ _ _ _ _ Rb)as(vs3&pc3&ls3&rt3&v3&z6&Args3&Look3&Call3& ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold Ydnv in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
assert(Se:Ya e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn[extra.OPT_MMAP eval lv]in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as<-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in*end.
assert(Hx:Ya c3(strlit "nib")seg/\Ya c3(strlit "nlen")pl/\Ya c3(strlit "child")hp).
{ unfold c3,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1&X2&X3).
assert(Pc3:Ymg c3 h hp1 out sec more ks)by exact P1.
assert(Qc3:YgE c3(w2n hp1)lo more ks)by exact Q1.
assert(Kc3:Yp9 c3(w2n hp1)lo more ks seg pl).
{ change(Yp9 z5(w2n hp1)lo more ks seg pl).
apply(YdmC s z5 hp hp1 lo live kinds more ks seg pl HAl G1 Dm5 Be5);
[intros a A0;apply Mm5;lia|exact Up1|intros n I0;exact(proj2(Old1 n I0))|exact(YdmF s _ lo live kinds seg sl pl KsE B1)]. }
pose proof(YdmJ start c3 z6 h hp1 out sec more ks seg pl hp v3 lo M B AtX Pc3 Rh1 X1 X2 X3 Qc3 Kc3 Call3)as PZ.
destruct(Ydm5 start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(-> &_&_&Pool').
pose proof P1 as(_&_&_&_&_&_&Blocks1&_).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp1(or_intror eq_refl))as Fit.
exists(Yab hp1(n2w 56)),(fun x=>more x \/x=hp1),(Yht ks hp1 extension_block),hp1.
split;[exact Pool'|split;[exact PZ|split;[lia|split]]].
*intros n[I0| ->];[destruct(Up1 n I0)as[J|U];[now left|right;lia]|right;lia].
*split.
-- intros n I0;destruct(Old1 n I0)as(J&K1);split;[now left|].
unfold Yht;destruct(decide(n=hp1))as[->|];[pose proof(proj1 Blocks1 hp1 J);pose proof(YoT(ks hp1));lia|exact K1].
-- split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]]]|split;[right;right;reflexivity|split;[right;lia|split]]].
++intros k w Kk W;apply KeepE;[destruct Kk as[->| ->];auto|apply Yat;[destruct Kk as[->| ->];discriminate|exact(KeepA k w ltac:(destruct Kk as[->| ->];auto)W)]].
++left;apply KeepE;[auto|apply Yat;[discriminate|exact(KeepA(strlit "go")_(or_intror(or_intror eq_refl))Go)]].
+destruct(YcX _ _ _ _ Rb)as(rv&Rv& ->).
cbn[eval lv]in Rv;rewrite Br5 in Rv;injection Rv as<-.
exists hp1,more,ks,hp.
split;[exact Pe1|split;[exact Qe1|split;[exact G1|split;[exact Up1|split;[intros n I0;exact(Old1 n I0)|]]]]].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]]]|split;[exact Rh1|split;[right;lia|split]]].
*intros k w Kk W;apply KeepE;[destruct Kk as[->| ->];auto|apply Yat;[destruct Kk as[->| ->];discriminate|exact(KeepA k w ltac:(destruct Kk as[->| ->];auto)W)]].
*left;apply KeepE;[auto|apply Yat;[discriminate|exact(KeepA(strlit "go")_(or_intror(or_intror eq_refl))Go)]].
Qed.
Lemma YdoG {F}(s s2 t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
(forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->Ya s2 k w) ->
YdoB s2 t h hp out sec live kinds lo key klen level vp vn node ->YdoB s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros W(hp' &more&ks&r&P&Q&G&U&O&R&L&Fr&Kp&Ch);exists hp',more,ks,r.
do 8(split;[assumption|]).
split;[intros k w Kk X;apply Kp;[exact Kk|apply W;[destruct Kk as[->| ->];auto 8|exact X]]|].
destruct Ch as[Z|(Go&nn&ns&nl&A1&A2&A3&A4&A5&A6&A7&A8&A9)];[now left|right].
split;[exact Go|exists nn,ns,nl;do 8(split;[assumption|])].
intros k w Kk X;apply A9;[exact Kk|apply W;[destruct Kk as[->|[->|[->| ->]]];auto 8|exact X]].
Qed.
 
Theorem YdoH {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydnx s ->aligned 3 hp ->
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->
Ya s(strlit "go")(n2w 0) ->evaluate(Ydnx,s)=(None,t) ->YdoB s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(Yq6 _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Ydnx,Ydnv in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\
Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4&H5).
assert(Sc:Ydll c h vp vn hp out sec live kinds)by(apply(proj2(Ydlv c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:YgE c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:Yp9 c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(YdnY klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yp9 s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdmE s _ lo live kinds key klen(w2n level)HpL Ks Le). }
destruct(Ydne start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call)
as(r& -> &Fr& (hp' &more&ks&P&R&G&Up&Old&Q)).
exists hp',more,ks,r.
split;[exact P|split;[exact Q|split;[exact G|split;[exact Up|split;[exact Old|]]]]].
split;[apply YaS|split;[exact R|split;[exact Fr|split]]].
- intros k w Kk W;apply Yat;[destruct Kk as[->| ->];discriminate|exact W].
- left;apply Yat;[discriminate|exact Go].
Qed.
 
Lemma YdoI {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
code s=Yi ->Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->
evaluate(YXq,s)=(None,t) ->Y2y t h hp out sec live kinds lo key klen level vp vn node/\locals t=locals s.
Proof.
intros C(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc)In Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL;pose proof(proj1 Blocks node In)as NF;pose proof(YoT(kinds node)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
destruct(Ybi3 s t node C N Run)as(G&W).
assert(Loc:locals t=locals s).
{ destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&u&_&_&_&_& ->);reflexivity. }
assert(St:Ydll t h vp vn hp out sec live kinds).
{ apply(Ydlo s t h vp vn hp out sec live kinds node C);[apply(proj2(Ydlv _ _ _ _ _ _ _ _ _));exact(conj Pool V)|exact In|exact N|exact Run]. }
destruct(proj1(Ydlv _ _ _ _ _ _ _ _ _)St)as(Pt&Vt).
assert(Wo:forall a,memory t a<>memory s a ->exists o,List.In o[8;16;24] /\a=(node+n2w o)%w).
{ intros a Ch;rewrite W in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Ex:forall a,memory t a<>memory s a ->YvT live kinds a \/w2n hp<=w2n a).
{ intros a Ch;left;destruct(Wo a Ch)as(o&Io& ->);exists node;split;[exact In|].
destruct Io as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
split;[|exact Loc].
split;[exact Pt|split;[|split;[exact Vt|split;[exact(YdmA s t _ _ _ _ _ _ HpL D Be Ex Ks)|split;[exact Le|]]]]].
- apply(YdmK s t hp node lo live kinds[8;16;24]Blocks In);[|exact D|exact Be|exact Wo|exact Paths].
intros o Io;split;[destruct Io as[<-|[<-|[<-|[]]]];lia|intros _;destruct Io as[<-|[<-|[<-|[]]]];split;discriminate].
- unfold Ya in*;rewrite Loc;tauto.
Qed.
Lemma YdoJ {F}(s2 u s0:state 64 F)k h hp out sec live kinds lo key klen level vp vn node:
k<>strlit "r" ->k<>strlit "go" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->
k<>strlit "slot" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "vptr" ->k<>strlit "vlen" ->
YdoB s2 u h hp out sec live kinds lo key klen level vp vn node ->YdoB s2(YcQ s0 u k)h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11(hp' &more&ks&r&P&Q&G&U&O&R&L&Fr&Kp&Ch);exists hp',more,ks,r.
split;[exact P|split;[exact Q|split;[exact G|split;[exact U|split;[exact O|]]]]].
split;[apply YcJ;[congruence|exact R]|split;[exact L|split;[exact Fr|split]]].
- intros k0 w Kk W;apply YcJ;[destruct Kk as[->| ->];congruence|exact(Kp k0 w Kk W)].
- destruct Ch as[Z|(Go&nn&ns&nl&A1&A2&A3&A4&A5&A6&A7&A8&A9)];[left;apply YcJ;[congruence|exact Z]|right].
split;[apply YcJ;[congruence|exact Go]|exists nn,ns,nl].
split;[apply YcJ;[congruence|exact A1]|split;[apply YcJ;[congruence|exact A2]|split;[apply YcJ;[congruence|exact A3]|]]].
split;[exact A4|split;[exact A5|split;[exact A6|split;[exact A7|split;[exact A8|]]]]].
intros k0 w Kk W;apply YcJ;[destruct Kk as[->|[->|[->| ->]]];congruence|exact(A9 k0 w Kk W)].
Qed.
 
Theorem YdoK {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydo4 s ->aligned 3 hp ->
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->Ya s(strlit "go")(n2w 0) ->
evaluate(Ydo4,s)=(None,t) ->YdoB s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool&_&_&_&_&K&Kl&Lv&Vp&Vn&N&_).
pose proof Pool as(_&_&_&_&_&_&_&_&Mem&_).
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold Ydo4 in Run,At.
destruct(YdU _ _ _ _ _ _ Run)as(vk&u&Ek&Body& ->).
pose proof(Ybd _ _ _(n2w 0)N)as A0;unfold increment in A0.
destruct(YXB s _ _ vk A0 Ek)as(tag& -> &Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=YnW(kinds node)).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(T&_);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->Ya s k0 w ->Ya s1 k0 w)by(intros k0 w X W;unfold s1;apply Yat;[congruence|exact W]).
assert(K1:Ya s1(strlit "k")tag)by apply YaS.
destruct(Ya4 _ _ _ _ Body)as(u1&Gd&Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))
by(pose proof K1 as K1';unfold Ya in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(Ydo6(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(YMt _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(Ya4 _ _ _ _ Rest1)as(u2&Inv&Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:Y2y s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1&P2&P3&P4&P5&_&_&_&_&_&_&P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(YdoI s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2&Loc2).
assert(W2:forall k0 w,Ya s1 k0 w ->Ya u2 k0 w)by(intros k0 w X;unfold Ya;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:Ya u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:Ya u2(strlit "k")tag)by(apply W2;exact K1).
apply(YdoG s u2 _ h hp out sec live kinds lo key klen level vp vn node).
{ intros k0 w Kk X;apply W2,W1;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|exact X]. }
apply YdoJ;try discriminate 1.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1)then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite YrY in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(YdoH start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp).
- cbn in Tag;subst tag;rewrite YnV in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite YrY in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(YdoF start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp).
- cbn in Tag;subst tag;rewrite YnV in Disp by exact G1.
rewrite YnV in Disp by exact G2.
pose proof Pre2 as(_&_&_&_&_&_&Kl2&Lv2&_).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen)then n2w 1 else n2w 0)))
by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold Ya in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold Ydo3 in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+rewrite YrY in Disp by exact GL.
exact(YdoD u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp).
+rewrite YnV in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
exact(YdoE u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn NeL Go2 Disp).
Qed.
 
Theorem YdoL {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydo5 s ->aligned 3 hp ->
Y2y s h hp out sec live kinds lo key klen level vp vn node ->Ya s(strlit "go")(n2w 0) ->
evaluate(Ydo5,s)=(None,t) ->YdoB s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_&_&_&_&_&_&_&_&_&_&N&Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0)then n2w 1 else n2w 0)))
by(pose proof N as N';unfold Ya in N';cbn[eval lv];rewrite N';reflexivity).
unfold Ydo5 in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite YrY in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
exact(YdoC start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run).
- rewrite YnV in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(YdoK start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End Qam3.

Module Qam4.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qa0L Qfu Qam0 Qoc Qws QyM QaSj QfD QaU3 Qo4 QalT QalS Qal3 QalU QalV QalX QaG QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp Qam3 QaFm Qd9 Qli Qh1 Qa6I Qa0 QaD Qbf QaSf Qds.

 
Definition YdoM:prog 64:=Dec(strlit "r")One(panLang.Const(n2w 0))(Dec(strlit "next_node")One(panLang.Const(n2w 0))
(Dec(strlit "next_slot")One(panLang.Const(n2w 0))(Dec(strlit "next_level")One(panLang.Const(n2w 0))
(Seq(Assign Local(strlit "go")(panLang.Const(n2w 0)))(Seq Ydo5(Seq Y4m Ybth)))))).
Lemma YdoN:Yea=YdoM.
Proof. vm_compute;reflexivity. Qed.
Definition YdoO(kinds:word 64->trie_block_kind)(parent slot:word 64):=
(kinds parent=extension_block/\slot=(parent+n2w 48)%w) \/(kinds parent=branch_block/\exists i,i<16/\slot=slot_address parent i).
 
Lemma YdoP {F}(s t:state 64 F)h hp out sec live kinds slot r:
Ymg s h hp out sec live kinds ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->
(slot<>n2w 0 ->exists parent,live parent/\YdoO kinds parent slot/\r<>parent) ->
evaluate(Y4m,s)=(None,t) ->forall a,memory t a<>memory s a ->YvT live kinds a.
Proof.
intros Pool Sl R Parent Run a X.
rewrite(Ybti s t slot r Sl R Run a)in X.
destruct(bool_decide(slot<>n2w 0/\a=slot))eqn:Q;[|exfalso;apply X;reflexivity].
apply(proj1(bool_decide_spec _))in Q as(Nz& ->).
destruct(Parent Nz)as(p&Ip&Pk&_).
pose proof Pool as(_&_&_&_&_&_&Blk&_).
pose proof(proj1 Blk p Ip)as PF;pose proof(w2n_lt hp)as HpL.
change(dimword 64)with 18446744073709551616 in HpL.
exists p;split;[exact Ip|].
destruct Pk as[(Kp& ->)|(Kp&i&I& ->)];rewrite Kp in PF|-*;cbn[Ydl]in PF|-*.
- rewrite YvQ by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold slot_address;rewrite YvQ by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Definition YdoQ {F}(s:state 64 F)h hp out sec live kinds lo(key klen level vp vn node slot res:word 64):=
Y2y s h hp out sec live kinds lo key klen level vp vn node/\
Ya s(strlit "slot")slot/\Ya s(strlit "result")res/\YgC live res/\
(slot=n2w 0 \/exists parent,live parent/\YdoO kinds parent slot/\node<>parent).
Definition Y9E(hp:word 64)(live:word 64->Prop)(kinds:word 64->trie_block_kind)(hp':word 64)more ks:=
w2n hp<=w2n hp' /\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n).
Definition YdoR {F}(t:state 64 F)h hp out sec live kinds lo:=exists hp' more ks res,
Ymg t h hp' out sec more ks/\YgE t(w2n hp')lo more ks/\Y9E hp live kinds hp' more ks/\
Ya t(strlit "result")res/\YgC more res/\Ya t(strlit "go")(n2w 0).
Lemma YdoS hp live kinds hp1 m1 k1 hp2 m2 k2:
Y9E hp live kinds hp1 m1 k1 ->Y9E hp1 m1 k1 hp2 m2 k2 ->Y9E hp live kinds hp2 m2 k2.
Proof.
intros(A1&A2&A3)(B1&B2&B3);split;[lia|split].
- intros n I;destruct(A2 n I)as(Mn&Kn);destruct(B2 n Mn)as(Mn2&Kn2);split;[exact Mn2|congruence].
- intros n I;destruct(B3 n I)as[Mn|Ge];[destruct(A3 n Mn)as[L|Ge2];[now left|right;lia]|right;lia].
Qed.
Lemma YdoT {F}(t:state 64 F)h hp out sec live kinds lo hp1 m1 k1:
Y9E hp live kinds hp1 m1 k1 ->YdoR t h hp1 out sec m1 k1 lo ->YdoR t h hp out sec live kinds lo.
Proof.
intros Gr(hp2&m2&k2&r2&P&Q&Gr2&R&L&Z);exists hp2,m2,k2,r2.
split;[exact P|split;[exact Q|split;[exact(YdoS _ _ _ _ _ _ _ _ _ Gr Gr2)|split;[exact R|split;[exact L|exact Z]]]]].
Qed.
 
Theorem YdoU {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node slot res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdoM s ->
YdoQ s h hp out sec live kinds lo key klen level vp vn node slot res ->
evaluate(YdoM,s)=(None,t) ->
YdoR t h hp out sec live kinds lo \/
(exists hp' more ks node' slot' level' res',YdoQ t h hp' out sec more ks lo key klen level' vp vn node' slot' res' /\
Y9E hp live kinds hp' more ks/\Ya t(strlit "go")(n2w 1)).
Proof.
intros M B At(Pre&Sl&Rs&Lr&Cur)Run.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
unfold YdoM in Run,At.
destruct(YdU _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(YdU _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(YdU _ _ _ _ _ _ R2)as(v3&u3&E3&R3& ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(YdU _ _ _ _ _ _ R3)as(v4&u4&E4&R4& ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(Ya4 _ _ _ _ R4)as(s5&Ga&Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(QaFn.assigned_value _ _ _ _ Ga)as(vg&Eg& ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->
Ya s k w ->Ya(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]]]. }
assert(Pre5:Y2y(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))
h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with Y2y ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in*end.
assert(Go5:Ya s5(strlit "go")(n2w 0))by apply YaS.
destruct(Ya4 _ _ _ _ Rest)as(s6&Ch&Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:Ydo7 Ydo5=true)by(vm_compute;reflexivity).
destruct(Ydo9 start s5 Ydo5 hp M B Site AtC(proj1 Pool))as(HAl&_).
destruct(YdoL start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)
as(hp' &more&ks&r&P6&Q6&G6&U6&O6&R6&L6&Fr&Kp&Chs).
destruct(Ya4 _ _ _ _ Tail)as(s7&Wp&Rot).
pose proof Pool as(_&_&_&_&_&_&Blk&_).
assert(Par:slot<>n2w 0 ->exists parent,more parent/\YdoO ks parent slot/\r<>parent).
{ intros Nz;destruct Cur as[Z|(par&Ip&Cs&Np)];[contradiction|].
destruct(O6 par Ip)as(Mp&Kq);exists par;split;[exact Mp|split;[unfold YdoO in*;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(YoT(kinds par));lia. }
assert(Sl6:Ya s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:Ya s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(YdoP s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
destruct(Ydnu s6 s7 h hp' out sec more ks slot r lo P6 Q6 Sl6 R6 L6 Par Wp)as(P7&Q7&D7&Be7&Res7).
assert(W7:forall k w,k<>strlit "result" ->Ya s6 k w ->Ya s7 k w).
{ intros k w X W;unfold Ya in*;destruct Res7 as[(_&L7)|(_&L7&_)];rewrite L7;[|exact W].
rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact W]. }
assert(Res7':exists res',Ya s7(strlit "result")res' /\YgC more res').
{ destruct Res7 as[(Z&L7)|(Nz&L7&_)].
- exists r;split;[unfold Ya;rewrite L7,FLOOKUP_UPDATE;destruct(decide _);congruence|exact L6].
- exists res;split;[unfold Ya in*;rewrite L7;exact Rs6|destruct Lr as[Z|I];[now left|right;exact(proj1(O6 _ I))]]. }
destruct Res7' as(res' &Rr&Lr').
unfold Ybth,Yb0l in Rot.
destruct(Ya4 _ _ _ _ Rot)as(s8&A8&Rot2);destruct(Ya4 _ _ _ _ Rot2)as(s9&A9&A10).
destruct(QaFn.assigned_value _ _ _ _ A8)as(an&En& ->).
destruct(QaFn.assigned_value _ _ _ _ A9)as(asl&Es& ->).
destruct(QaFn.assigned_value _ _ _ _ A10)as(al&El& ->).
lazymatch goal with|-context[YcQ s ?T(strlit "r")]=>set(tt:=YcQ s T(strlit "r"))end.
assert(Up:forall k w,k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "level" ->
k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->Ya s7 k w ->
Ya tt k w).
{ intros k w X2 X3 X4 X5 X6 X7 X8 W;unfold tt.
apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|]]]].
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
destruct Chs as[Z6|(Go6&nn&ns&nl&Nn&Ns&Nl&Er&Cu&Nlb&Ks6&Sv&A9k)].
- left;exists hp',more,ks,res'.
split;[exact P7|split;[exact Q7|split;[split;[exact G6|split;[exact O6|exact U6]]|split]]].
+apply Up;try discriminate;exact Rr.
+split;[exact Lr'|apply Up;try discriminate;apply W7;[discriminate|exact Z6]].
- right.
assert(an=ValWord nn)as ->.
{ pose proof(W7(strlit "next_node")nn ltac:(discriminate)Nn)as X;unfold Ya in X;cbn[eval]in En;rewrite X in En;congruence. }
assert(asl=ValWord ns)as ->.
{ pose proof(Yat s7(strlit "node")(ValWord nn)(strlit "next_slot")ns ltac:(discriminate)(W7(strlit "next_slot")ns ltac:(discriminate)Ns))as X.
unfold Ya in X;cbn[eval]in Es;rewrite X in Es;congruence. }
assert(al=ValWord nl)as ->.
{ pose proof(Yat _(strlit "slot")(ValWord ns)(strlit "next_level")nl ltac:(discriminate)
(Yat s7(strlit "node")(ValWord nn)(strlit "next_level")nl ltac:(discriminate)(W7(strlit "next_level")nl ltac:(discriminate)Nl)))as X.
unfold Ya in X;cbn[eval]in El;rewrite X in El;congruence. }
destruct Cu as(Mn&Cs&_&Lcn&Nne).
assert(Kt:forall k w,(k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->
Ya tt k w).
{ intros k w Kk W.
apply Up;try(destruct Kk as[->|[->|[->| ->]]];discriminate).
apply W7;[destruct Kk as[->|[->|[->| ->]]];discriminate|].
apply A9k;[exact Kk|apply W5;try(destruct Kk as[->|[->|[->| ->]]];discriminate);exact W]. }
assert(Lt:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->
Ya(set_var(strlit "level")(ValWord nl)(set_var(strlit "slot")(ValWord ns)(set_var(strlit "node")(ValWord nn)s7)))k w ->
Ya tt k w).
{ intros k w X1 X2 X3 X4 W;unfold tt.
apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|exact W]]]]. }
exists hp',more,ks,nn,ns,nl,res'.
split;[|split;[split;[exact G6|split;[exact O6|exact U6]]|apply Up;try discriminate;apply W7;[discriminate|exact Go6]]].
split;[|split;[|split;[|split]]].
+split;[exact P7|split;[exact Q7|split;[exact Sv|split;[|split;[exact Nlb|]]]]].
*exact(YdmA s6 s7(w2n hp')lo more ks key klen(w2n_lt hp')D7 Be7(fun a X=>or_introl(Cells a X))Ks6).
*split;[apply Kt;[now left|exact K]|split;[apply Kt;[now right;left|exact Kl]|split;[apply Lt;try discriminate;apply YaS|]]].
split;[apply Kt;[now right;right;left|exact Vp]|split;[apply Kt;[now right;right;right|exact Vn]|split;[|exact Lcn]]].
apply Lt;try discriminate;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]].
+apply Lt;try discriminate;apply Yat;[discriminate|apply YaS].
+apply Up;try discriminate;exact Rr.
+exact Lr'.
+right;exists node;split;[exact Mn|split;[exact Cs|exact Nne]].
Qed.
 
Theorem YdoV {F}(start:state 64 F)h out sec lo key klen vp vn:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds level node slot res,reached QG.entry_call start(While YeY Yea)s ->
YdoQ s h hp out sec live kinds lo key klen level vp vn node slot res ->Ya s(strlit "go")(n2w 1) ->
evaluate(While YeY Yea,s)=(None,t) ->YdoR t h hp out sec live kinds lo.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds level node slot res At Inv Go E.
assert(G:eval s YeY=Some(ValWord(n2w 1)))by(cbn[YeY Yx8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yea,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yea eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yea(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite YdoN in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(YdoU start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')
as[Done|(hp' &more&ks&n' &sl' &lv' &rs' &Inv' &Gr&Go')].
+pose proof Done as(_&_&_&_&_&_&_&_&_&Gz).
assert(Stop:eval u YeY=Some(ValWord(n2w 0)))by(cbn[YeY Yx8 eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exact Done.
+assert(Next:reached QG.entry_call start(While YeY Yea)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
exact(YdoT t h hp out sec live kinds lo hp' more ks Gr
(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E)).
Qed.
Import Qa6T QaZ Qfo.
 
Theorem YdoW {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Y2y s h hp out sec live kinds lo key klen level vp vn node ->
evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists hp' more ks r,ret=ValWord r/\Ymg t h hp' out sec more ks/\YgE t(w2n hp')lo more ks/\
Y9E hp live kinds hp' more ks/\YgC more r.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1f,Yb1e in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While YeY Yea,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While YeY Yea)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->Ya s k w ->Ya entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
assert(Inv:YdoQ entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply Yat;[discriminate|apply YaS].
- unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]].
- now left.
- now left. }
assert(Go:Ya entry(strlit "go")(n2w 1))by(unfold entry;apply YaS).
destruct(YdoV start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop)
as(hp' &more&ks&r&P&Q&Gr&R&L&_).
destruct(YlZ u _(Var Local(strlit "result"))r ret R Run)as(-> & ->).
exists hp',more,ks,r;split;[reflexivity|split;[exact P|split;[exact Q|split;[exact Gr|exact L]]]].
Qed.
Import Qal5 Qal3 QaLl QaKw Q0c QPA QZ.
Lemma YdoX(key len:word 64)lo a:aligned 3 key ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->
YKO key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i&I& ->);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite Yq by lia.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
assert(w2n key/8<=(w2n key+i)/8)by(apply N.div_le_mono;lia).
nia.
Qed.
 




 
Theorem YdoY {F}(start s t:state 64 F)h hp out node sec live kinds key len vp vn region:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxX s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->Ymf s h hp out node sec live kinds ->
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->
YgE s(w2n hp)region live kinds ->YQO region<=w2n key ->aligned 3 key ->YcJb s(w2n hp)live kinds key len ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzI hp h kinds live vp vn ->
evaluate(YxX,s)=(None,t) ->
exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\exists next more ks,
Ymg t h next out sec more ks/\YgE t(w2n next)region more ks/\
Y9E hp live kinds next more ks/\YgC more r.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&SP&PA).
destruct Handle as(_&Sec).
destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")len/\
Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vn).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N&K&Kl&Lv&Vp&Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1&_)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:Y2y entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply Ydm8;exact(YdoX key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
destruct(YdoW start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run)
as(hp' &more&ks&r& -> &P&Q&Grow&L).
exists r;split;[apply Yat;[discriminate|exact H]|split;[apply YaS|]].
exists hp',more,ks;exact(conj P(conj Q(conj Grow L))).
Qed.
End Qam4.

Module Qam5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal6 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC QalU QalX QUh QU QN QT Qaf Qae Qo4 QNe.
Open Scope N_scope.
Theorem YdoZ {F}(s t:state 64 F)h hp out root sec live kinds ret:
Ya s(strlit "m")h ->Ya s(strlit "root")root ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)(Ygs out)live kinds ->
YgC live root ->~Ydk5 s live kinds h ->
evaluate(YcHp,s)=(Some(panSem.Return ret),t) ->
Ymf t h hp out root sec live kinds.
Proof.
intros M R(Hp&Hash&Room&Low&Above&Apart&Blocks&Floor&Mem&Sec)
(Paths&Keys)Child Clear Run.
destruct(YcHq s t h root ret M R Run)as(G&_&Writes).
assert(Change:YvJ(fun a=>a=h)(memory s)(memory t)).
{ intros a Ne;rewrite Writes;destruct(decide _);congruence. }
assert(Nodes:Yij(cells(YMZ h hp kinds live))(fun a=>a=h)).
{ intros a(n&In&L&U) ->;destruct(Apart n In);lia. }
assert(Field:forall n,live n ->Yug(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit). exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[Ydl]in Fit|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold Yo in*;now rewrite G|split;[now rewrite G|split;[exact Room|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[exact Blocks|split;[exact Floor|split;[exact(Y2Y _ _ _ _ Change Nodes Mem)|]]].
split;[split;[rewrite Writes;destruct(decide _);congruence|rewrite Change;[exact Sec|intro Bad;rewrite<-(proj1 WORD_ADD_0 h)in Bad at 2;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate]]|].
split;[exact Child|split].
- intros n In Kind;destruct(Paths n In Kind)as(key&len&P&L&Slice&Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Z|Sl];[now left|right].
apply(YcEz s t YcHp _ key len _ _ Run Sl Change).
intros a A ->;apply Clear;exists n,key,len;auto.
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;
rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End Qam5.

Module Qam6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal6 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC QalU QalX QUh QU QN QT Qaf Qae Qo4 QNe.
Open Scope N_scope.
Import Qam5 Qalv.
Theorem Ydoa {F}(s t:state 64 F)h hp out root sec live kinds ret end_ low:
Ygs out<=low ->
Ya s(strlit "m")h ->Ya s(strlit "root")root ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->
YgC live root ->w2n h<end_ ->
evaluate(YcHp,s)=(Some(panSem.Return ret),t) ->
Ymf t h hp out root sec live kinds/\
YgE t(w2n hp)(OutsideInterval low(w2n h)end_)live kinds.
Proof.
intros FloorBound M R Pool Region Child Gap Run.
destruct Region as(Paths&Zone).
assert(LowPaths:YgE s(w2n hp)(Ygs out)live kinds).
{ split;[exact Paths|];intros n In K k l P L a Cell;exact(N.le_trans _ _ _ FloorBound(proj1(Zone n In K k l P L a Cell))). }
assert(Clear:~Ydk5 s live kinds h).
{ intros(n&k&l&In&K&P&L&Cell);destruct(Zone n In K k l P L h Cell)as(_&Cases);lia. }
pose proof(YdoZ s t h hp out root sec live kinds ret M R Pool LowPaths Child Clear Run)as End.
split;[exact End|];split.
- destruct End as(_&_&_&_&_&_&_&_&_&_&_&Sep&_);exact Sep.
- destruct Pool as(Hp&Hash&Room&Low&Above&Apart&Blocks&Floor&Mem&Sec).
destruct(YcHq s t h root ret M R Run)as(G&_&Writes).
assert(Change:YvJ(fun a=>a=h)(memory s)(memory t)).
{ intros a Ne;rewrite Writes;destruct(decide _);congruence. }
assert(Nodes:Yij(cells(YMZ h hp kinds live))(fun a=>a=h)).
{ intros a(n&In&L&U) ->;destruct(Apart n In);lia. }
assert(Field:forall n,live n ->Yug(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit). exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[Ydl]in Fit|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
intros n In K key len P L;rewrite(Field n In K 32(or_introl eq_refl))in P;
rewrite(Field n In K 40(or_intror eq_refl))in L;exact(Zone n In K key len P L).
Qed.
Theorem Ydob {F}(s t:state 64 F)h hp out root sec live kinds ret end_:
Ya s(strlit "m")h ->Ya s(strlit "root")root ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)(OutsideInterval(Ygs out)(w2n h)end_)live kinds ->
YgC live root ->w2n h<end_ ->
evaluate(YcHp,s)=(Some(panSem.Return ret),t) ->
Ymf t h hp out root sec live kinds/\
YgE t(w2n hp)(OutsideInterval(Ygs out)(w2n h)end_)live kinds.
Proof. exact(Ydoa s t h hp out root sec live kinds ret end_ _(N.le_refl _)). Qed.
End Qam6.

Module Qam7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qal5 Qalw QalX Qam4 Qam6 Qal4 QJ Qaf QG QQ QEQ QqC QaY QU QN QT QBC Q0X QaLl Q0c QaKw QaN Qaw QaB QaZ QaD QalU Qa6I Qao Qrh Qbx QfR Qq3 QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydoc {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret low:
Ygs out<=low ->low<=w2n hp ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->YzI hp h kinds live vp vn ->
Ymf s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,Ymf t h next out r sec more ks/\
YgE t(w2n next)(OutsideInterval low(w2n h)end_)more ks/\
Y9E hp live kinds next more ks.
Proof.
intros FloorBound Below M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=OutsideInterval low(w2n h)end_)in*.
assert(Fit:YQO region<=w2n hp).
{ unfold region;cbn[YQO];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcHt _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(YdnI start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)
as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
assert(Locs:Ya en(strlit "vptr")vp/\Ya en(strlit "vlen")vn).
{ destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDe _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFO en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaD p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")vp/\Ya caller(strlit "vlen")vn/\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YHo in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBn YxX,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(YnV _ _ _ _ G)in Step.
destruct(YdoY start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child).
destruct(Ydoa before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool New Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End Qam7.

Module Qam8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qam7 Qal5 QalX Qam4 Qm6 Qal4 QJ Qaf QG QQ Qao QqC QaY QU QN QT QBC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example setter_decl:FLOOKUP Yi(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Ydod {F}(start caller last:state 64 F)kind m address keylen buf len body ls rt ret
h hp out root sec live kinds vp vn end_ low:
let args:=[Var Local m;address;keylen;Var Local buf;Var Local len]in
Ygs out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
Ya caller m h ->Ya caller buf vp ->Ya caller len vn ->
vp<>n2w 0 ->vn<>n2w 0 ->YzI hp h kinds live vp vn ->
Ymf caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE caller(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->
exists next r more ks,Ymf last h next out r sec more ks/\
YgE last(w2n next)(OutsideInterval low(w2n h)end_)more ks/\
Y9E hp live kinds next more ks.
Proof.
intros args FloorBound Below M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydh caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle& -> &Handle&Hm).
destruct(Ydh caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr&_&Pointer&Vp).
destruct(Ydh caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size&_&Size&Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as<-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as<-.
refine(Ydoc start(set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret low FloorBound Below
M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
Theorem Ydoe {F}(start caller last:state 64 F)kind m address keylen buf len body ls rt ret
h hp out root sec live kinds vp vn end_:
let args:=[Var Local m;address;keylen;Var Local buf;Var Local len]in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
Ya caller m h ->Ya caller buf vp ->Ya caller len vn ->
vp<>n2w 0 ->vn<>n2w 0 ->YzI hp h kinds live vp vn ->
Ymf caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE caller(w2n hp)(OutsideInterval(Ygs out)(w2n h)end_)live kinds ->
exists next r more ks,Ymf last h next out r sec more ks/\
YgE last(w2n next)(OutsideInterval(Ygs out)(w2n h)end_)more ks/\
Y9E hp live kinds next more ks.
Proof.
intros args M B At Enter Run H P L Pnz Lnz Val Graph.
pose proof Graph as(_&_&Room&Low&_).
exact(Ydod start caller last kind m address keylen buf len body ls rt ret h hp out root sec live kinds vp vn end_ _(N.le_refl _)ltac:(lia)M B At Enter Run H P L Pnz Lnz Val Graph).
Qed.
End Qam8.

Module Qam9.
Import Base.
Import words.
Import lemmas.
Import Qal4 QBy QBC Qan.
Open Scope N_scope.
Lemma Ydof top h kinds live ptr bytes:1<=bytes<dimword 64 ->
YzI top h kinds live ptr(n2w bytes) ->
ptr<>n2w 0/\(n2w bytes:word 64)<>n2w 0/\w2n ptr+bytes<=w2n top.
Proof.
intros Range((_&Valid) &_).
assert(B:w2n(n2w bytes:word 64)=bytes)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Pos:(n2w 0<+ (n2w bytes:word 64))%w=true)by(apply WORD_LO;change(0<w2n(n2w bytes:word 64));lia).
destruct(Valid Pos)as(_&Base&Fit&_).
split;[intro Z;subst ptr;change(w2n YG<=0)in Base;vm_compute in Base;lia|split].
- intro Z;rewrite Z in B;change(0=bytes)in B;lia.
- unfold YdRB in Fit;rewrite B in Fit.
pose proof(N.div_mod(w2n ptr+bytes+7)8 ltac:(discriminate));
pose proof(N.mod_lt(w2n ptr+bytes+7)8 ltac:(discriminate));lia.
Qed.
End Qam9.

Module Q4L.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa2 QJ Qds QfU Qac QaD Qa0.
Open Scope N_scope.
Local Opaque evaluate.

Lemma Ydog {F} k sh f args q(s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,lchild(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcQ s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply l_cont;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.

Fixpoint normal_region_check(leaf:prog 64->bool)(bound:funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>normal_region_check leaf bound a&&normal_region_check leaf bound b
|While _ b=>ordinary_with_bytes b&&normal_region_check leaf bound b
|Dec _ _ _ b=>normal_region_check leaf bound b
|DecCall _ _ f _ b=>bound f&&normal_region_check leaf bound b
|_=>false end.

Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Definition YQH p:=forall s t,lreach root en p s ->P s ->evaluate(p,s)=(None,t) ->P t.
Hypothesis atomic:forall p,leaf p=true ->YQH p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->YQH b ->YQH(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfQ b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s(dec_clock s)eq_refl Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in*;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem Ydoh p:normal_region_check leaf bound p=true ->YQH p.
Proof.
induction p;cbn[normal_region_check];match goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(YdU _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u(YcQ st u _)eq_refl(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st(set_var _ v st)eq_refl Own)Body)).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;destruct(Ya4 _ _ _ _ Run)as(u&Left&Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O&B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C&B)st t At Own Run.
destruct(Ydog _ _ _ _ _ _ _ Run)as(u&v&Edge&Body& ->).
exact(same v(YcQ st v _)eq_refl(IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem Ydoi q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true/\P t) \/
exists mark s,leaf mark=true/\lreach root en mark s/\P s/\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe&Own)|(m&u&Hit&Start&Entry&Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(Ydoh p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+exact(Ydoh p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl Own)H2).
+pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Q4L.

Module QamA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qald Qam8 Qam9 Qal5 QalX Qam4 QBC Qad Qae QU QJ Qaf Qa2 QQ QG Qaa Qao QN QT Q4L QaD Qhw Qalb Qala QuX QfM QjX QiY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydoj addr buf len xs:=
DecCall buf One(strlit "alloc")[Const(n2w 128)]
(DecCall len One(strlit "encode_account")xs(account_insert_site addr buf len)).
Definition YN1 {F}(s:state 64 F)h out sec:Prop:=exists hp root live kinds,
Ymf s h hp out root sec live kinds/\
YgE s(w2n hp)(OutsideInterval(Ygs out)(w2n h)(w2n h+16))live kinds.
Local Lemma Ydok {F} k sh f args tail(s t:state 64 F):
evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let u:=set_var k v(set_locals(locals s)z)in
lchild(DecCall k sh f args tail)s tail u/\evaluate(tail,u)=(None,last) /\t=YcQ s last k.
Proof.
intros Run;destruct(Ydog _ _ _ _ _ _ _ Run)as(u&last&Edge&Body& ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|split;[eassumption|reflexivity]]]].
Qed.
Theorem Ydol {F}(start en s t:state 64 F)addr buf len xs h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(Ydoj addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
Ya s(strlit "state_mpt")h ->YN1 s h out sec ->
evaluate(Ydoj addr buf len xs,s)=(None,t) ->YN1 t h out sec.
Proof.
intros M B Outer At Arg Diff Bh Lh H(hp&root&live&kinds&G&Paths)Run.
destruct(Ydok _ _ _ _ _ _ _ Run)as(a&als&art&ptr&u&last&Alloc&Returns&E1&EncRun& ->).
destruct(Ydok _ _ _ _ _ _ _ EncRun)as(b&bls&brt&rv&z&tailend&Encode&Enc&E2&SetRun& ->).
destruct(call_none _ _ _ _ SetRun)as(body&ls&rt&ret&endstate&Enter&Exec& ->).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Reach.
destruct account_alloc_checked as(W&I&Init).
destruct(YBN Y4o W I Init eq_refl eq_refl start s(Ydoj addr buf len xs)M B eq_refl Reach)as(actual&Heap&_&Limit&Align).
pose proof(proj1 G)as Hp;change(Yo s actual)in Heap;unfold Yo in Hp,Heap;rewrite Hp in Heap;injection Heap as<-.
set(region:=OutsideInterval(Ygs out)(w2n h)(w2n h+16))in*.
destruct(YdmN s u z h hp out root sec live kinds buf a als art ptr xs b bls brt rv region
(YP _ _(proj1 M)_ _ Reach)Limit Align G Paths Alloc Returns Arg Encode Enc)
as(Ptr&GraphEnd&Zone&bytes&Width&Ret&Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in*end.
assert(Args:Ya caller(strlit "state_mpt")h/\Ya caller buf hp/\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite Ptr,Ret;
repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah&Ap&An).
destruct(Ydof(Yab hp(n2w 128))h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
pose proof G as(_&_&Room&_).
destruct(Ydoe start caller endstate(Some(None,None))(strlit "state_mpt")addr(Const(n2w 20))buf len body ls rt ret
h(Yab hp(n2w 128))out root sec live kinds hp(n2w bytes)(w2n h+16)M B
(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Site))Enter Exec Ah Ap An Pnz Lnz Value GraphEnd ltac:(lia)ltac:(lia)Zone)
as(next&r&more&ks&End&Safe&_).
exists next,r,more,ks;exact(conj End Safe).
Qed.
End QamA.

Module QamB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamA Qald Qalb Q4L QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QbL Qac Qakz Qa0 Qel Qalc Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition Ydom(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Definition Y4p:=Eval vm_compute in List.hd Skip(List.filter Ydom(subs replay)).
Definition account_tail:=match Y4p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ydon:=Call(Some(None,None))(strlit "mpt_set")[loc "state_mpt";loc "addr3";Const(n2w 20);Const(n2w 0);Const(n2w 0)].


Local Definition Ydoo(p:prog 64):=match p with Seq(Call _ f _)(panLang.Return _)=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Definition Ydop(p:prog 64):=match p with
|Call _ f[_;_;_;Const _;Const _]=>bool_decide(f=strlit "mpt_set")
|Call _ f _=>bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "cache_get_root")
|_=>false end.
Definition account_leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>Y4o p||Ydop p||Ydoo p end.
Definition account_bound(f:funname):=YdiZ f||bool_decide(f=strlit "ws_get_account_optional").
Local Example account_checked:
normal_region_check account_leaf account_bound account_tail=true/\
keeps_local(strlit "state_mpt")account_tail&&nobind(strlit "state_mpt")account_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition Ydoq {F}(en:state 64 F)h out sec:Prop:=forall p,Ydop p=true ->
YQH account_tail en(fun s=>YN1 s h out sec)p.
Definition Ydor {F}(en:state 64 F)h out sec:Prop:=forall key sh args tail(s u:state 64 F),
lreach account_tail en(DecCall key sh(strlit "ws_get_account_optional")args tail)s ->
lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)s tail u ->
YN1 s h out sec ->YN1 u h out sec.

Local Lemma account_frame {F}(s t:state 64 F)h out sec:Yl t=Yl s ->
YN1 s h out sec ->YN1 t h out sec.
Proof. intros E;change(YN1(Yl s)h out sec ->YN1(Yl t)h out sec);now rewrite E. Qed.
Local Lemma compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.

Theorem Ydos {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
Ydoq s h out sec ->Ydor s h out sec ->
(forall p,account_leaf p=true ->YQH account_tail s(fun st=>YN1 st h out sec)p) /\
(forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail s(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->YN1 st h out sec ->YN1 u h out sec).
Proof.
intros M B Outer Visit Handle Plain Optional;split.
- intros p Leaf st t At Own Run.
destruct(Y4o p)eqn:Alloc.
{ assert(H:Ya st(strlit "state_mpt")h)by(unfold Ya;rewrite(YiH _ _ _ _ _(proj2 account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter Y4o(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in(List.filter Y4o(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(Ydol start en st t);[exact M|exact B|exact Outer|exact Actual|reflexivity|discriminate|discriminate|discriminate|exact H|exact Own|exact Run].
}
destruct(Ydop p)eqn:W;[exact(Plain p W _ _ At Own Run)|].
destruct(Ydoo p)eqn:End.
{ destruct p;cbn[Ydoo]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;
destruct(Ya4 _ _ _ _ Run)as(u&_&Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
+destruct v;try discriminate;destruct(YcX _ _ _ _ Run)as(x&_& ->);exact Own.
- intros key sh f args tail st u Check At Edge Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Yc2 _ _ _ _(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>
pose proof(ProofBatch0063.Qakz.Ydic f Read vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(account_frame st _ h out sec);[exact Eq|exact Own].
Qed.
End QamB.

Module QamC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamB QamA Qald Qalb Q4L QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QbL Qac Qakz Qa0 Qel Qalc Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydot p:=Y4o p||match p with
|Call _ f(Var Local m::_::_::Const _::Const _::nil)=>bool_decide(m=strlit "state_mpt") &&bool_decide(f=strlit "mpt_set")
|_=>false end.
Definition Ydou(p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(Ydot q))(List.tl(subs p))end.
Local Example marked_children_clear:
forallb(fun p=>negb(account_leaf p)||Ydou p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ydov {F}(start en s caller:state 64 F)h out sec p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
Ydoq s h out sec ->Ydor s h out sec ->
YN1 s h out sec ->lreach account_tail s p caller ->Ydot p=true ->
YN1 caller h out sec.
Proof.
intros M B Outer Visit H Plain Optional Init At Mut.
destruct(Ydos start en s h out sec M B Outer Visit H Plain Optional)as(Atomic&Bind).
assert(Same:forall a b:state 64 F,Yl b=Yl a ->YN1 a h out sec ->YN1 b h out sec).
{ intros a b E;change(YN1(Yl a)h out sec ->YN1(Yl b)h out sec);now rewrite E. }
assert(Checked:normal_region_check account_leaf account_bound account_tail=true)by(vm_compute;reflexivity).
destruct(Ydoi account_tail s(fun st=>YN1 st h out sec)
account_leaf account_bound Same Atomic Bind p caller Checked Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||Ydou q=true)in Clear;rewrite Leaf in Clear;change(Ydou q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[Ydou]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(Ydot p)=true)in No;now rewrite Mut in No.
Qed.
End QamC.

Module QamD.
Import Base.
Import words.
Import panSem.
Import Qal5 Qal6 Qal3 QaO QalX QalY Qal9 Qal7 Qbc Qad.
Open Scope N_scope.

Theorem Ydow {F}(s t:state 64 F)h hp out root sec live kinds region base size dst len p r:
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(Y1Q base size) ->
base<=dst ->dst+len<=base+size ->globals t=globals s ->
YdH s t dst len ->evaluate(p,s)=(r,t) ->
Ymf t h hp out root sec live kinds/\YgE t(w2n hp)region live kinds/\
YZT t h hp root sec live kinds(Y1Q base size).
Proof.
intros Graph Zone Safe Lo Hi Gl Words Run.
destruct(YdkI s t h hp out root sec live kinds base size dst len p r Graph Safe Lo Hi Gl Words Run)
as(End&Away).
split;[exact End|split;[|exact Away]].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
refine(YdmL s t h hp hp out root sec live kinds region(Y1Q base size)
Blocks Zone _(proj1 Safe)End).
intros a Outside;apply Words;unfold Y1Q in Outside;lia.
Qed.
End QamD.

Module QamE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Import alignment.
Import lemmas.
Import panLang.
Import panProps.
Import QalA Qal8 Qala Qal9 Qal7 Qal4 QJ Qm6 QqL QdI Qo0 Qae.
Import Ast.
Import QT QN QU Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QalX QalY QamD.
Theorem Ydox {F}(s t last:state 64 F)h hp out root sec live kinds a als art val xs body ls rt ret n region:
code s=Yi ->w2n hp<=w2n Yz ->aligned 3 hp ->1<=n<=33 ->
Ya s(strlit "w")(n2w n) ->Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "enc")val(set_locals(locals s)t)in
List.nth_error xs 0=Some(Var Local(strlit "enc")) ->List.nth_error xs 2=Some(Var Local(strlit "w")) ->
QJ.entry_call bound(strlit "memcpy")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
let stop:=Yab hp(n2w 40)in val=ValWord hp/\
Ymf last h stop out root sec live kinds/\YgE last(w2n stop)region live kinds/\YzI stop h kinds live hp(n2w n).
Proof.
intros C Lim Al Width W Graph Zone Alloc Run bound Arg0 Arg2 Copy Copied stop.
destruct(Ydh s _ _ a als art _ _ _ 0%nat _ _ C Alloc Qala.alloc_decl eq_refl eq_refl)
as(size& -> &Eq&Narg).
change(Some(ValWord(n2w 40))=Some(ValWord size))in Eq;injection Eq as<-.
set(en:=set_locals als(dec_clock s))in*.
destruct(Ydk8 en t h hp out root sec live kinds _ val C Lim Narg Graph Run)
as(Return&Fit&New&_).
pose proof(Ydk9 en t h hp out root sec live kinds _ val C Lim Al Narg Graph Run)as(Nodes&Hdr&Paths).
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydh bound _ xs body ls rt _ _ _ 0%nat _ _ Cb Copy YdOE eq_refl Arg0)as(dst&B&Dest&Darg).
destruct(Ydh bound _ xs body ls rt _ _ _ 2%nat _ _ Cb Copy YdOE eq_refl Arg2)as(len&_&Input&Larg).
assert(L:Ya bound(strlit "w")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
change(FLOOKUP(locals bound)(strlit "w")=Some(ValWord len))in Input;rewrite L in Input;injection Input as<-.
change(FLOOKUP(locals s|+ (strlit "enc",val))(strlit "enc")=Some(ValWord dst))in Dest;rewrite FLOOKUP_UPDATE in Dest;cbn in Dest;rewrite Return in Dest;injection Dest as<-.
subst body;set(z:=set_locals ls(dec_clock bound))in*.
assert(Small:n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Range:w2n hp+n<=dimword 64)by(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
pose proof(YW9 z last hp n ret Darg Larg Small Range Copied)as Words.
pose proof(YNx z last _ Cb Copied)as Gl.
assert(Away:YZT z h stop root sec live kinds(Y1Q(w2n hp)40)).
{ split;[intros addr In(Hit&_);exact(Nodes addr In Hit)|split].
- intros addr In(Hit&_);exact(Hdr addr In Hit).
- intros addr In(Hit&_);exact(Paths addr In Hit). }
destruct(YdT en t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
assert(After:YgE z(w2n stop)region live kinds).
{ destruct Graph as(_&_&_&_&_&_&Blocks&_).
refine(YdmL en z h hp stop out root sec live kinds region(fun _=>False)Blocks Zone _ _ New).
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad. }
destruct(Ydow z last h stop out root sec live kinds region(w2n hp)40(w2n hp)n _ _
New After Away(N.le_refl _)ltac:(lia)Gl Words Copied)as(End&Safe&_).
split;[exact Return|split;[exact End|split;[exact Safe|]]].
apply(YdkJ en t h hp out root sec live kinds _ val _ C Lim Al Narg Graph Run).
rewrite w2n_n2w,N.mod_small by lia;change(w2n(n2w 40:word 64))with 40;lia.
Qed.
End QamE.

Module QamF.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import words.
Import Qal7 Qal6 Qal5 Qbc QPr Qul QjO Q0X.

Import QamD QalX Qal9.
Theorem Ydoy {F}(s t:state 64 F)h hp out root sec live kinds(buf dst:word 64)ret region:
code s=Yi ->Ya s(strlit "out")dst ->w2n dst=w2n buf+8 ->w2n buf+96<=dimword 64 ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(Y1Q(w2n buf)96) ->
evaluate(Yh guestFn_u256_to_be_min,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord len/\w2n len<=32/\Ymf t h hp out root sec live kinds/\YgE t(w2n hp)region live kinds/\
YZT t h hp root sec live kinds(Y1Q(w2n buf)96).
Proof.
intros C Dst Offset Cap Graph Zone Away Run.
destruct(YbE9 s t dst ret C Dst ltac:(lia)Run)as(len&R&Size&G&Words).
exists len;split;[exact R|split;[exact Size|]].
exact(Ydow s t h hp out root sec live kinds region(w2n buf)96(w2n dst) (w2n len)_ _ Graph Zone Away ltac:(lia)ltac:(lia)G Words Run).
Qed.

Theorem Ydoz {F}(s t:state 64 F)h hp out root sec live kinds(buf dst len:word 64)ret region:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
w2n len<=32 ->w2n dst=w2n buf+40 ->w2n buf+96<=dimword 64 ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(Y1Q(w2n buf)96) ->
evaluate(Yh guestFn_rlp_encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,ret=ValWord(n2w k) /\1<=k<=33/\Ymf t h hp out root sec live kinds/\YgE t(w2n hp)region live kinds/\
YZT t h hp root sec live kinds(Y1Q(w2n buf)96).
Proof.
intros C Dst Narg Scalar Offset Cap Graph Zone Away Run.
destruct(YbEI s t dst len ret C Dst Narg ltac:(lia)ltac:(lia)Run)as(k&Width&R&G&Words).
exists k;split;[exact R|split;[lia|]].
exact(Ydow s t h hp out root sec live kinds region(w2n buf)96(w2n dst)k _ _ Graph Zone Away ltac:(lia)ltac:(lia)G Words Run).
Qed.
End QamF.

Module QamG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import lemmas.
Import extra.

Import panLang.
Import panProps.
Import Qal9 Qm6 QdZ Qa2 Qao QJ QY Qal6 Qal7.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition local_v k:=Var Local(strlit k):exp 64.
Local Definition buf8:=Op asm.Add[local_v "vbuf";Const(n2w 8)]:exp 64.
Local Definition buf40:=Op asm.Add[local_v "vbuf";Const(n2w 8);Const(n2w 32)]:exp 64.
Local Example actual_encoder_args:
allcalls(strlit "u256_to_be_min")replay=[[local_v "v";buf8]] /\
allcalls(strlit "rlp_encode_bytes")replay=[[buf40;buf8;local_v "n"]].
Proof. vm_compute;split;reflexivity. Qed.

Import QalX QamF.
Theorem Ydp0 {F}(en s t last:state 64 F)q xs a als art val tail ys b bls brt ret
h hp out root sec live kinds(buf:word 64)region:
code en=Yi ->lreach replay en q s ->YN q(strlit "u256_to_be_min")xs ->
Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(Y1Q(w2n buf)96) ->
QJ.entry_call s(strlit "u256_to_be_min")xs a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "n")val(set_locals(locals s)t)in
lreach replay en tail bound ->YN tail(strlit "rlp_encode_bytes")ys ->
QJ.entry_call bound(strlit "rlp_encode_bytes")ys b bls brt ->
evaluate(b,set_locals bls(dec_clock bound))=(Some(panSem.Return ret),last) ->
exists bytes,1<=bytes<=33/\ret=ValWord(n2w bytes) /\Ymf last h hp out root sec live kinds/\YgE last(w2n hp)region live kinds/\
YZT last h hp root sec live kinds(Y1Q(w2n buf)96).
Proof.
intros C At Here Buf Cap Graph Zone Away Enter Run bound Next Called Rlp Enc.
pose proof(Yc2 _ _ _ _ C At)as Code;pose proof(Yc2 _ _ _ _ C Next)as Cb.
pose proof(YfB _ _ _ _ _ _ At Here)as X;rewrite(proj1 actual_encoder_args)in X;destruct X as[<-|[]].
pose proof(YfB _ _ _ _ _ _ Next Called)as Y;rewrite(proj2 actual_encoder_args)in Y;destruct Y as[<-|[]].
assert(Decl:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
destruct(Ydh s _ _ a als art _ _ _ 1%nat _ _ Code Enter Decl eq_refl eq_refl)
as(dst& -> &E&D).
cbn[buf8 local_v eval OPT_MMAP]in E;rewrite Buf in E.
change(Some(ValWord(buf+(n2w 8+n2w 0))%w)=Some(ValWord dst))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
destruct(Ydoy(set_locals als(dec_clock s))t h hp out root sec live kinds buf _ val region Code D
(Yq buf 8 ltac:(lia))ltac:(lia)Graph Zone Away Run)as(len&V&Size&New&More&Safe).
assert(BufB:Ya bound(strlit "vbuf")buf)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(RD:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Ydh bound _ _ b bls brt _ _ _ 0%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(dst&B&Dest&Darg).
destruct(Ydh bound _ _ b bls brt _ _ _ 2%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(n&_&Input&Narg).
change(FLOOKUP(locals bound)(strlit "n")=Some(ValWord n))in Input;rewrite Nb in Input;injection Input as<-.
cbn[buf40 local_v eval OPT_MMAP]in Dest;rewrite BufB in Dest.
change(Some(ValWord(buf+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord dst))in Dest.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Dest;injection Dest as<-.
subst b;destruct(Ydoz(set_locals bls(dec_clock bound))last h hp out root sec live kinds buf _ len ret region Cb
Darg Narg Size(Yq buf 40 ltac:(lia))ltac:(lia)New More Safe Enc)as(k&R&W&Result).
exists k;exact(conj W(conj R Result)).
Qed.
End QamG.

Module QamH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamE QamG Qal9 Qalc Qalb Qci Qa2 Qel QJ Qhw QU QQ QG QN QT Qaf Qaa Qal5 Qae Qal4 Qal7 Qad Qao QuX QiY QfM QjX Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with
|Call _ f[Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc")
|_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true/\
List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma matched_binding {F} root(en s caller:state 64 F)key sh f args tail:
lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->
exists a ls rt val t,QJ.entry_call s f args a ls rt/\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound/\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(q&u&Edge&Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.

Local Example alloc40_checked:
forallb(YaG(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true/\
forallb(YaG(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QalX QBC.
Theorem Ydp1 {F}(start en s caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->
forall h hp out root sec live kinds(buf:word 64)region,
Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(Y1Q(w2n buf)96) ->
exists bytes,1<=bytes<=33/\Ya caller(strlit "enc")hp/\Ya caller(strlit "w")(n2w bytes) /\
Ya caller(strlit "mpt")h/\Ymf caller h(Yab hp(n2w 40))out root sec live kinds/\
YgE caller(w2n(Yab hp(n2w 40)))region live kinds/\
YzI(Yab hp(n2w 40))h kinds live hp(n2w bytes).
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a&als&art&val&t&Scalar&Run&Bound&Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b&bls&brt&rv&z&Rlp&Enc&BufAt&Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c&cls&crt&ptr&u&Alloc&Returns&Pair&ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad&_)|[Wrong|(v&Copied&Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb&cs&ct&cv&last&Copy&CopyRun& ->).
destruct(YGK _ _ _ _ _ _ Final)as(_& ->).
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
destruct(Ydp0 en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as(n&Size&R&New&More&Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in*.
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W&I).
destruct(YBN _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)
as(real&Ptr&_&Limit&Align).
pose proof(proj1 New)as Heap;change(Yo st hp)in Heap;unfold Yo in Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Len:Ya st(strlit "w")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
destruct(Ydox st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region
(YP _ _(proj1 Map)_ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as(Ptr&GraphEnd&RegionEnd&Value).
exists n;split;[exact Size|split;[|split;[|split;[|exact(conj GraphEnd(conj RegionEnd Value))]]]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ptr;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold st,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact Mpt.
Qed.
Theorem Ydp2 {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en storage_insert_site caller ->
exists s,lreach replay en scalar_site s/\
forall h hp out root sec live kinds(buf:word 64)region,
Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(Y1Q(w2n buf)96) ->
exists bytes,1<=bytes<=33/\Ya caller(strlit "enc")hp/\Ya caller(strlit "w")(n2w bytes) /\
Ya caller(strlit "mpt")h/\Ymf caller h(Yab hp(n2w 40))out root sec live kinds/\
YgE caller(w2n(Yab hp(n2w 40)))region live kinds/\
YzI(Yab hp(n2w 40))h kinds live hp(n2w bytes).
Proof.
intros Map Base Visit Site.
destruct(Y1f scalar_mark insert_mark replay en caller storage_insert_site(proj1 insert_in_scalar)Site eq_refl)
as(q&s&Mark&At&Route).
assert(Seen:List.In q(List.filter scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj2 insert_in_scalar)in Seen;destruct Seen as[<-|[]].
exists s;split;[exact At|exact(Ydp1 start en s caller Map Base Visit At Route)].
Qed.
End QamH.

Module QamI.
Import Base.
Import words.
Import panSem.
Import Qal5 Qal6 Qal3 QaO Qal7 Qal9 Qam4 Qalv QalX QZ.
Open Scope N_scope.

Theorem Ydp3 {F}(s t:state 64 F)h hp top next root sec live kinds more ks r buf size lo:
YZT s h hp root sec live kinds(Y1Q buf size) ->
w2n h+16<=buf ->buf+size<=w2n top ->Y9E top live kinds next more ks ->
YgE t(w2n next)(OutsideInterval lo(w2n h)(buf+size))more ks ->
YZT t h next r sec more ks(Y1Q buf size).
Proof.
intros(Nodes&Hdr&_)Base Fit(_&Same&Born)Paths;split;[|split;[exact Hdr|]].
- intros a(n&In&Low&High)W;destruct(Born n In)as[Old|New].
+apply(Nodes a);[exists n;rewrite<-(proj2(Same n Old));auto|exact W].
+destruct W as(_&End);lia.
- intros a In(L&R);destruct(YdnG _ _ _ _ _ _ _ _ Paths In)as(_&Cases);lia.
Qed.
End QamI.

Module QamJ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamH Qam8 QamI Qal5 Qal6 Qal4 QalX QBy QBC Qal7 Qal9 Qae QU QJ Qaf Qa2 QQ QG Qaa Qao QN QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Import Qam9 Qalc Qci.
Theorem Ydp4 {F}(start en s caller last:state 64 F)body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en QamH.scalar_site s ->lreach QamH.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->
QJ.entry_call caller(strlit "mpt_set")
[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
forall h hp out root sec live kinds(buf:word 64)low,let end_:=w2n buf+96 in
let region:=OutsideInterval low(w2n h)end_ in
Ygs out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->end_<dimword 64 ->
w2n h+16<=w2n buf ->end_<=w2n hp ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YZT s h hp root sec live kinds(Y1Q(w2n buf)96) ->
exists next r more ks,end_<=w2n next/\Ymf last h next out r sec more ks/\
YgE last(w2n next)region more ks/\(forall n,more n ->low<=w2n n) /\YZT last h next r sec more ks(Y1Q(w2n buf)96).
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(Ydp1 start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)
as(bytes&Width&Ptr&Len&Handle&New&Zone&Payload).
set(top:=Yab hp(n2w 40))in*.
destruct(Ydof top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)
as(Pnz&Lnz&Ext).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
destruct(Ydod start caller last(Some(None,None))(strlit "mpt")
(RField 1(Var Local(strlit "e")))(Const(n2w 32))(strlit "enc")(strlit "w")body ls rt ret
h top out root sec live kinds hp(n2w bytes)end_ low Bound ltac:(lia)M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New
ltac:(unfold end_;lia)ltac:(lia)Zone)as(next&r&more&ks&End&Safe&Grown).
exists next,r,more,ks;split;[pose proof(proj1 Grown);lia|split;[exact End|split;[exact Safe|split;[|]]]].
{ intros n In;destruct(proj2(proj2 Grown)n In);[auto|lia]. }
exact(Ydp3 s last h hp top next root sec live kinds more ks r(w2n buf)96 low
Away Room ltac:(change(end_<=w2n top);lia)Grown Safe).
Qed.
End QamJ.

Module QamK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamJ QamH QJ Qaf Qa2 QQ QG Qaa Qao QN QT Qal5 Qal6 QalX QBC Qal7 Qal9 QU QaD Qa0 Qhw Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=QamH.scalar_site.
Import Q4L.
Definition Ydp5 {F}(s:state 64 F)h out sec(buf:word 64):Prop:=exists hp root live kinds,
w2n buf+96<=w2n hp/\Ymf s h hp out root sec live kinds/\
YgE s(w2n hp)(OutsideInterval(Ygs out)(w2n h)(w2n buf+96))live kinds/\
YZT s h hp root sec live kinds(Y1Q(w2n buf)96).

Definition Ydp6 {F}(s:state 64 F)h out sec(buf:word 64)(low:N):Prop:=exists hp root live kinds,
w2n buf+96<=w2n hp/\Ymf s h hp out root sec live kinds/\(forall n,live n ->low<=w2n n) /\
YgE s(w2n hp)(OutsideInterval low(w2n h)(w2n buf+96))live kinds/\
YZT s h hp root sec live kinds(Y1Q(w2n buf)96).

Theorem Ydp7 {F}(start en s t:state 64 F)h out sec buf low:
Ygs out<=low ->low<=w2n h ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
Ydp6 s h out sec buf low ->evaluate(scalar,s)=(None,t) ->Ydp6 t h out sec buf low.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away)Run.
destruct(Ydog _ _ _ _ _ _ _ Run)as(u&a&E1&R1& ->).
destruct(Ydog _ _ _ _ _ _ _ R1)as(v&b&E2&R2& ->).
destruct(Ydog _ _ _ _ _ _ _ R2)as(w&c&E3&R3& ->).
destruct(Ya4 _ _ _ _ R3)as(caller&Copy&Setter).
destruct(call_none _ _ _ _ Setter)as(body&ls&rt&ret&last&Enter&Exec& ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
destruct(Ydp4 start en s caller last body ls rt ret M B Outer At Route Site Enter Exec
h hp out root sec live kinds buf low Bound ltac:(lia)Nodes H Buf Cap Room Fit Graph Paths Away)as(next&r&more&ks&Limit&End&Safe&Still&Clear).
exists next,r,more,ks;exact(conj Limit(conj End(conj Still(conj Safe Clear)))).
Qed.
Theorem Ydp8 {F}(start en s t:state 64 F)h out sec buf:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
Ydp5 s h out sec buf ->evaluate(scalar,s)=(None,t) ->Ydp5 t h out sec buf.
Proof.
intros M B Outer At H Buf Cap Room(hp&root&live&kinds&Fit&Graph&Paths&Away)Run.
pose proof Graph as(_&_&_&Low&Nodes&_).
destruct(Ydp7 start en s t h out sec buf(Ygs out) (N.le_refl _)Low M B Outer At H Buf Cap Room
(ex_intro _ hp(ex_intro _ root(ex_intro _ live(ex_intro _ kinds(conj Fit(conj Graph(conj Nodes(conj Paths Away))))))))Run)
as(next&r&more&ks&Limit&End&_&Safe&Clear).
exists next,r,more,ks;exact(conj Limit(conj End(conj Safe Clear))).
Qed.
End QamK.

Module QamL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q4L QamK QamH QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QbL QcH Qac Qakz QaP QsP QhT Qip Qci Qel QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=QamH.scalar_site.
Local Definition var x:=Var Local(strlit x):exp 64.
Definition Ydp9:=Call(Some(None,None))(strlit "mpt_set")
[var "mpt";RField 1(var "e");Const(n2w 32);Const(n2w 0);Const(n2w 0)].
Local Definition YdpA(p:prog 64):=match p with
|While(Cmp asm.Less(Var Local x)_)_=>bool_decide(x=strlit "pass")|_=>false end.
Definition Ytl:=Eval vm_compute in List.hd Skip(List.filter YdpA(subs replay)).
Local Definition YdpB(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")
|Call _ f[_;_;_;Const _;Const _]=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition YdpC(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>YdpB p end.
Local Example pass_checked:
normal_region_check YdpC YdiZ Ytl=true/\
(keeps_local(strlit "mpt")Ytl&&nobind(strlit "mpt")Ytl=true) /\
(keeps_local(strlit "vbuf")Ytl&&nobind(strlit "vbuf")Ytl=true) /\
List.filter YdpB(subs Ytl)=[scalar;Ydp9].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma lreach_compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros Start Tail;induction Tail;[exact Start|eapply lrs;eassumption]. Qed.
Local Lemma YdpD {F}(s t:state 64 F)h out sec buf:
Yl t=Yl s ->Ydp5 s h out sec buf ->Ydp5 t h out sec buf.
Proof. intros E;change(Ydp5(Yl s)h out sec buf ->Ydp5(Yl t)h out sec buf);now rewrite E. Qed.

Theorem YdpE {F}(start en s:state 64 F)h out sec buf:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en Ytl s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
YQH Ytl s(fun st=>Ydp5 st h out sec buf)Ydp9 ->
(forall p,YdpC p=true ->YQH Ytl s(fun st=>Ydp5 st h out sec buf)p) /\
(forall key sh f args tail(st u:state 64 F),YdiZ f=true ->lreach Ytl s(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->Ydp5 st h out sec buf ->Ydp5 u h out sec buf).
Proof.
intros M B Outer Visit H Buf Cap Room Delete;destruct pass_checked as(Check&MH&VH&Leaves).
split.
- intros p Leaf st t At Own Run;destruct(YdpB p)eqn:Mark.
2:{ destruct p;cbn[YdpC]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(YcX _ _ _ _ Run)as(x&_& ->);exact Own. }
assert(Hit:List.In p(List.filter YdpB(subs Ytl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[|exact(Delete _ _ At Own Run)].
apply(Ydp8 start en st t h out sec buf M B Outer(lreach_compose _ _ _ _ _ _ Visit At));[| |exact Cap|exact Room|exact Own|exact Run].
*unfold Ya;rewrite(YiH _ _ _ _ _ MH At);exact H.
*unfold Ya;rewrite(YiH _ _ _ _ _ VH At);exact Buf.
- intros key sh f args tail st u Reader At Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Yc2 _ _ _ _(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)Visit)At)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>
pose proof(ProofBatch0063.Qakz.Ydic f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(YdpD st _ h out sec buf);[exact Eq|exact Own].
Qed.

Local Example scalar_continuation_clear:
List.filter YdpB(subs QamH.string_site)=[].
Proof. vm_compute;reflexivity. Qed.

Theorem YdpF {F}(start en s caller:state 64 F)h out sec buf p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en Ytl s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
YQH Ytl s(fun st=>Ydp5 st h out sec buf)Ydp9 ->
Ydp5 s h out sec buf ->lreach Ytl s p caller ->YdpB p=true ->
Ydp5 caller h out sec buf.
Proof.
intros M B Outer Visit H Buf Cap Room Delete Init At Mut.
destruct(YdpE start en s h out sec buf M B Outer Visit H Buf Cap Room Delete)as(Atomic&Bind).
destruct(Ydoi Ytl s(fun st=>Ydp5 st h out sec buf)
YdpC YdiZ(fun a b=>YdpD a b h out sec buf)Atomic Bind p caller
(proj1 pass_checked)Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
destruct(YdpB q)eqn:Mark.
- assert(Hit:List.In q(List.filter YdpB(subs Ytl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter YdpB(subs QamH.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[YdpC]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End QamL.

Module QamM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qal8 Qm6 Qal7 Qal9 Qal5 Qae Qad QJ Qa2 Qci QU QG Qaa Qao QuX QiY QjX QfM QQ QN QT Qaf Qax.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Opaque evaluate Yi.
Local Definition YdpG tail:=DecCall(strlit "vbuf")One(strlit "alloc")[Const(n2w 96:word 64)]tail.
Local Definition YdpH(p:prog 64):=match p with
|DecCall x _ f _ _=>bool_decide(x=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example buffer_checked:
forallb(YaG YdpH writer_family)(functions guestAst)=true/\
forallb(YaG YdpH Yje)(functions guestAst)=true/\
excludes_site YdpH Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Import QalX QalY QBC.
Theorem YdpI {F}(start en s t:state 64 F)tail a ls rt val:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(YdpG tail)s ->
QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a ls rt ->
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "vbuf")val(set_locals(locals s)t)in
exists hp,Yo s hp/\forall h out root sec live kinds,
Ymf s h hp out root sec live kinds ->Ya s(strlit "mpt")h ->forall region,YgE s(w2n hp)region live kinds ->
Ya bound(strlit "mpt")h/\Ya bound(strlit "vbuf")hp/\w2n hp+96<dimword 64/\
Ymf bound h(Yab hp(n2w 96))out root sec live kinds/\
w2n hp+96<=w2n(Yab hp(n2w 96)) /\YgE bound(w2n(Yab hp(n2w 96)))region live kinds/\
YZT bound h(Yab hp(n2w 96))root sec live kinds(Y1Q(w2n hp)96).
Proof.
intros M Base Visit At Enter Run bound.
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ At))as Reach.
destruct buffer_checked as(W&I&Init).
destruct(YBN YdpH W I Init eq_refl eq_refl start s(YdpG tail)M Base eq_refl Reach)
as(hp&Heap&_&Lim&Al).
exists hp;split;[exact Heap|];intros h out root sec live kinds G Handle region Zone.
pose proof(YP _ _(proj1 M)_ _ Reach)as C.
destruct(Ydh s _ _ a ls rt _ _ _ 0%nat _ _ C Enter alloc_decl eq_refl eq_refl)
as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as<-.
set(z:=set_locals ls(dec_clock s))in*.
destruct(Ydk8 z t h hp out root sec live kinds _ val C Lim Narg G Run)
as(Ptr&Fit&New&_).
destruct(Ydk9 z t h hp out root sec live kinds _ val C Lim Al Narg G Run)
as(Nodes&Hdr&Paths).
split;[unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|].
split;[unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ptr;reflexivity|].
split;[change(w2n hp<=w2n Yz)in Lim;assert(w2n Yz+96<dimword 64)by(vm_compute;reflexivity);lia|].
split;[exact New|split;[exact Fit|split]].
- destruct G as(_&_&_&_&_&_&Blocks&_).
destruct(YdT z t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
refine(YdmL s bound h hp _ out root sec live kinds region(fun _=>False)Blocks Zone _ _ New).
+intros addr _;exact(f_equal(fun m=>m addr)Mem).
+intros addr _ Bad;exact Bad.
- split;[intros addr In(Overlap&_);exact(Nodes addr In Overlap)|split].
+intros addr In(Overlap&_);exact(Hdr addr In Overlap).
+intros addr In(Overlap&_);exact(Paths addr In Overlap).
Qed.
End QamM.

Module QamN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QamL QamH QamM QJ Qa2 Qalc Qci Qel QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition YdpJ:=[loc "nodedb";loc "old_root";Const(n2w 1)].
Definition YdpK(p:prog 64):=match p with
|While _ _=>QamL.YdpA p
|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")
|Call _ f(Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "mpt")
|_=>false end.
Local Definition YdpL(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "mpt")|_=>false end.
Local Definition YdpM:=Eval vm_compute in List.hd Skip(List.filter YdpL(subs replay)).
Local Definition YdpN:=match YdpM with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>Skip end.
Local Definition YdpO:=Seq Ytl YdpN.
Local Definition YdpP:=Dec(strlit "pass")One(Const(n2w 0))YdpO.
Definition YdpQ:=DecCall(strlit "vbuf")One(strlit "alloc")[Const(n2w 96)]YdpP.
Definition Y4a:=DecCall(strlit "mpt")One(strlit "mpt_from_witness")YdpJ YdpQ.
Local Example actual_storage_region:inside_mark YdpL YdpK replay=true/\
List.filter YdpL(subs replay)=[Y4a] /\List.filter YdpK(subs YdpN)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma YdpR {F} root(en s caller:state 64 F)target key sh f args tail:
YdpK target=true ->
lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s target caller ->YdpK(DecCall key sh f args tail)=false ->
exists body ls rt v z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let u:=set_var key v(set_locals(locals s)z)in lreach root en tail u/\lreach tail u target caller.
Proof.
intros M At Path Bad;destruct(lreach_first _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[congruence|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.

Theorem YdpS {F}(en caller:state 64 F)p:
lreach replay en p caller ->YdpK p=true ->
exists s body ls rt hval z,
lreach replay en Y4a s/\QJ.entry_call s(strlit "mpt_from_witness")YdpJ body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return hval),z) /\
let u:=set_var(strlit "mpt")hval(set_locals(locals s)z)in
exists a als art val t,lreach replay en YdpQ u/\QJ.entry_call u(strlit "alloc")[Const(n2w 96)]a als art/\
evaluate(a,set_locals als(dec_clock u))=(Some(panSem.Return val),t) /\
let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals u)t))in
lreach replay en Ytl loop_start/\lreach Ytl loop_start p caller.
Proof.
intros Site Target.
destruct(Y1f YdpL YdpK replay en caller p(proj1 actual_storage_region)Site Target)
as(q&s&Mark&At&Path).
assert(Seen:List.In q(List.filter YdpL(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 actual_storage_region))in Seen;destruct Seen as[<-|[]].
destruct(YdpR _ _ _ _ _ _ _ _ _ _ Target At Path eq_refl)as(b&bls&brt&hv&z&Enter&Run&Buf&Next).
exists s,b,bls,brt,hv,z;split;[exact At|split;[exact Enter|split;[exact Run|]]].
destruct(YdpR _ _ _ _ _ _ _ _ _ _ Target Buf Next eq_refl)as(a&als&art&val&t&Open&Alloc&Pass&From).
exists a,als,art,val,t;split;[exact Buf|split;[exact Open|split;[exact Alloc|]]].
destruct(lreach_first _ _ _ _ From)as[(-> &_)|(q&st&Edge&Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass Edge)as Pair;inversion Edge;subst.
match goal with Eq:eval _(Const _) =Some _|- _=>cbn[eval]in Eq;injection Eq as<- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Inside|(v&Done&Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter YdpK(subs YdpN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 actual_storage_region))in Absent;contradiction.
Qed.
End QamN.

Module QamO.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE.

Import QaKp QaKo QDg QFu QaKr QaKn QaKq QaKi QaKs.

Import QOm QaKt QaAE QaZ QaB QaN QUh Qa6S Qay Qam QMn Qaa Qac.




Lemma YdpT {F}(s t:state 64 F)f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists pc ls rt z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\
memory t=memory z/\globals t=globals z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exists pc,ls,rt,z;split;[exists vs;exact(conj A(conj L C))|exact(conj Run(conj eq_refl eq_refl))].
Qed.
End QamO.

Module QamP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QamO QaNL QaNM Qq3 Qlf QQ QT QN QU QJ Qaf Qam Qav Qae QaS Qad Qaw.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YdpU {F}(s t:state 64 F)hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
YaJ(w2n hp)(globals t) /\
forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Order Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(vs&body&ls&sh&value&mid&last&Args&Lookup&Decode&Tail& ->).
assert(Decoder:FLOOKUP Yi(strlit "decode_witness_to_mpt")=
Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Decoder Lookup)as ->.
set(enter:=set_locals ls(dec_clock s))in Decode.
destruct(YcQe enter mid hp fp sp value Map Arena Order Decode)
as(next&Next&Grow&Limit).
assert(Decoded:forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory mid a=memory s a).
{ intros a Low High;apply(YcQc enter mid hp fp sp value a Map Arena Order Decode High).
intro Bad;rewrite Bad in Low;change(88<=24)in Low;lia. }
destruct(YdpT _ _ _ _ _ Tail)as(pc&pars&rt&final&Enter&Make&Memory&Globals).
destruct Enter as(args&_&Found&_).
assert(C:code mid=Yi).
{ exact(proj1(YQ _ _ _ _ Decode Map)). }
change(lookup_code(code mid)(strlit "mpt_new")args=Some(pc,(pars,rt)))in Found.
rewrite C in Found.
assert(Constructor:FLOOKUP Yi(strlit "mpt_new")=
Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))
by(vm_compute;reflexivity).
destruct(Ybj0 Yi(strlit "mpt_new") (strlit "root_node") (strlit "secured")
(Yh guestFn_mpt_new)One args pc pars rt ltac:(discriminate)Constructor Found)
as(-> &root&secured&Root&Secured).
lazymatch type of Make with evaluate(_,?z)=_=>set(init:=z)in*end.
destruct(YcFK init final next root secured ret C Next Limit Root Secured Make)
as((_&Room&Max&Field&Frame) &_).
split.
- change(YaJ(w2n hp)(globals last)).
rewrite Globals,Field;exists(Yab next(n2w 16));split;[rewrite FLOOKUP_UPDATE;reflexivity|lia].
- intros a Above Below;change(memory last a=memory s a).
rewrite Memory,Frame;[exact(Decoded a Above Below)|left;lia].
Qed.
End QamP.

Module QamQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa2 Qel Qoo QdZ Qao QJ QU QaP QAH QcX QfV QN QT QcH.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition replay_scope:=Yh guestFn_compute_state_root.
Definition YdpV:=
match replay_scope with
|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ q)))=>q
|_=>panLang.Skip
end.
Local Definition YdpW:=
match YdpV with Dec _ _ _ q=>q|_=>panLang.Skip end.

Local Example replay_registry_binding_shape:
YdpV=Dec(strlit "nodedb")One
(panLang.Load One(YQm(strlit "ws")(n2w 0)))YdpW.
Proof. reflexivity. Qed.

Local Example replay_preserves_nodedb:
keeps_local(strlit "nodedb")YdpW&&nobind(strlit "nodedb")YdpW=true.
Proof. vm_compute;reflexivity. Qed.

Local Ltac impossible_replay_constructor Call:=
cbn[YN]in Call;first[contradiction|destruct Call as[Name _];discriminate Name].

Local Ltac replay_prefix_edge Path Prefix At Rest Call:=
let Eq:=fresh "Head" in let q:=fresh "next" in let u:=fresh "state" in
let Edge:=fresh "Edge" in
destruct(lreach_first _ _ _ _ Path)as[(Eq&_)|(q&u&Edge&Rest)];
[rewrite Eq in Call;impossible_replay_constructor Call|];
pose proof(lrs _ _ _ _ _ _ Prefix Edge)as At;
inversion Edge;subst;clear Path Edge.

Theorem YdpX {F}(en site:state 64 F)q args:
lreach replay_scope en q site ->YN q(strlit "mpt_from_witness")args ->
exists gate,lreach replay_scope en YdpV gate/\
forall ws db,eval gate(YQm(strlit "ws")(n2w 0))=Some(ValWord ws) ->
memory gate ws=panSem.Word db ->Ya site(strlit "nodedb")db.
Proof.
intros Path Call.
pose proof(lr0 replay_scope en)as At0.
cbn[replay_scope Yh guestFn_compute_state_root body]in Path.
replay_prefix_edge Path At0 At1 Path1 Call.
replay_prefix_edge Path1 At1 At2 Path2 Call.
replay_prefix_edge Path2 At2 At3 Path3 Call.
replay_prefix_edge Path3 At3 At4 Path4 Call.
lazymatch type of Path4 with lreach _ ?gate _ _=>
exists gate;split;[exact At4|];
change(lreach YdpV gate q site)in Path4 end.
rewrite replay_registry_binding_shape in Path4.
destruct(lreach_dec _ _ _ _ _ _ _ Path4)as[(Eq&_)|(value&LoadedValue&Tail)].
{ rewrite Eq in Call;impossible_replay_constructor Call. }
intros ws db Address Registry.
destruct(YXB _ _ _ _ Address LoadedValue)as(w& -> &Cell).
rewrite Registry in Cell;injection Cell as<-.
unfold Ya.
rewrite(YiH _ _ _ _ _ replay_preserves_nodedb Tail).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QamQ.

Module QamR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QamQ Qakw QaEo Qa2 Qel Qoo QdZ QcH QaP QU Qah QaNI QfV Qak QJ Qaf QN QT Qad Qae QQ Qam Qao.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition YdpY(p:prog 64):=
match p with Dec k _ _ _=>bool_decide(k=strlit "nodedb")|_=>false end.
Local Definition YdpZ:=
match YdpV with Dec _ _ _ q=>q|_=>panLang.Skip end.

Local Example registry_tail_keeps_key:
keeps_local(strlit "nodedb")YdpZ&&nobind(strlit "nodedb")YdpZ=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Ydpa {F}(s t:state 64 F):
lreach YdpV s YdpV t ->t=s.
Proof.
intro Path.
change(lreach(Dec(strlit "nodedb")One
(panLang.Load One(YQm(strlit "ws")(n2w 0)))YdpZ)s YdpV t)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(_& ->)|(v&_&Tail)];[reflexivity|].
lazymatch type of Tail with lreach _ ?entry _ _=>
assert(All:forall p u,lreach YdpZ entry p u ->
keeps_local(strlit "nodedb")p&&nobind(strlit "nodedb")p=true)
end.
{ intros p u Trace;induction Trace as[|q x p y Rest IH Edge];[exact registry_tail_keeps_key|].
exact(proj1(YdPU _ _ _ _ _ IH Edge)). }
pose proof(All _ _ Tail)as Q;vm_compute in Q;discriminate Q.
Qed.

Local Ltac not_registry Eq:=
let E:=fresh "NotRegistry" in
pose proof(f_equal YdpY Eq)as E;
vm_compute in E;discriminate E.

Theorem Ydpb {F}(en gate:state 64 F)hp:
mapped en ->Yo en hp ->w2n hp<=w2n Yz ->
lreach(Yh guestFn_compute_state_root)en YdpV gate ->
FLOOKUP(globals gate)(strlit "ws")=FLOOKUP(globals en)(strlit "ws") /\
forall a,w2n a+8<=w2n hp ->memory gate a=memory en a.
Proof.
intros Map Heap Limit Path.
cbn[Yh guestFn_compute_state_root body]in Path.
destruct(YmY _ _ _ _ _ _ _ _ Path)
as[(Eq&_)|(p&ls&rt&val&finish&Entry&Copy&_&Tail)];[not_registry Eq|].
destruct Entry as(args&_&Lookup&_).
assert(CopyDecl:FLOOKUP Yi(strlit "htab_copy")=
Some([(strlit "t",One)],(Yh guestFn_htab_copy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)CopyDecl Lookup)as ->.
destruct(YdiR(set_locals ls(dec_clock en))finish hp val
Map Heap Limit Copy)as(next& -> &Hp& (Gap&Max) &CopyKey&CopyWords).
set(copied:=set_var(strlit "cache")(ValWord hp)(set_locals(locals en)finish))in*.
change(Yo copied next)in Hp.
assert(Mc:mapped copied)by exact(YQ _ _ _ _ Copy Map).
destruct(YmY _ _ _ _ _ _ _ _ Tail)
as[(Eq&_)|(q&ls' &rt' &v&last&Allocation&New&_&Rest)];[not_registry Eq|].
destruct Allocation as(vs&_&Look&_).
assert(NewDecl:FLOOKUP Yi(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mc)NewDecl Look)as ->.
pose proof(Ybn8(set_locals ls'(dec_clock copied))last next v Mc Hp Max New)as NewWords.
pose proof(Yap _ _ world_state_unchanged_by_tables
(Yh guestFn_htab_new,set_locals ls'(dec_clock copied))(proj1 Mc)
ltac:(vm_compute;reflexivity)_ _ New)as NewKey.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq&_)|(sw&_&AtSw)];[not_registry Eq|].
destruct(lreach_dec _ _ _ _ _ _ _ AtSw)as[(Eq&_)|(aw&_&AtAw)];[not_registry Eq|].
pose proof(Ydpa _ _ AtAw)as ->.
change(FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals en)(strlit "ws") /\
forall a,w2n a+8<=w2n hp ->memory last a=memory en a).
split.
- rewrite NewKey;exact(CopyKey(strlit "ws")ltac:(discriminate)).
- intros a Above;rewrite NewWords by lia;exact(CopyWords a Above).
Qed.

Theorem Ydpc {F}(en site:state 64 F)q args hp ws db:
mapped en ->Yo en hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
memory en ws=panSem.Word db ->w2n ws+8<=w2n hp ->
lreach(Yh guestFn_compute_state_root)en q site ->
YN q(strlit "mpt_from_witness")args ->
Ya site(strlit "nodedb")db.
Proof.
intros Map Heap Limit Ws Db Fit At Here.
destruct(YdpX en site q args At Here)as(gate&Path&Registry).
destruct(Ydpb en gate hp Map Heap Limit Path)as(Keys&Words).
apply(Registry ws db).
- change(eval gate(Yfn(strlit "ws")0)=Some(ValWord ws)).
pose proof(Ydx gate _ ws 0 ltac:(now rewrite Keys))as Address.
rewrite(proj1 WORD_ADD_0)in Address;exact Address.
- rewrite Words by exact Fit;exact Db.
Qed.
End QamR.

Module QamS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QamR Qakt Qa2 QdZ Qel Qao QJ Qaf QU QQ QT QN QID QbD Qad Qae.

Local Opaque evaluate Yi.

Local Definition Ydpd(args:list(exp 64)):bool:=
match args with
|[Var Local key;_;Const secured]=>bool_decide(key=strlit "nodedb") &&bool_decide(secured=n2w 1)
|_=>false
end.

Local Example replay_args_checked:
forallb Ydpd(allcalls(strlit "mpt_from_witness")(Yh guestFn_compute_state_root))=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Ydpe args:
Ydpd args=true ->exists root,args=[Var Local(strlit "nodedb");root;Const(n2w 1)].
Proof.
intro Check;unfold Ydpd in Check.
repeat match type of Check with context[match ?value with _=>_ end] =>
destruct value;try discriminate Check
end.
apply andb_true_iff in Check as(Key&Flag).
apply bool_decide_spec in Key,Flag;subst;eexists;reflexivity.
Qed.

Theorem Ydpf {F}(en site:state 64 F)q args body ls sh db:
code site=Yi ->
lreach(Yh guestFn_compute_state_root)en q site ->
YN q(strlit "mpt_from_witness")args ->
Ya site(strlit "nodedb")db ->
entry_call site(strlit "mpt_from_witness")args body ls sh ->
body=Yh guestFn_mpt_from_witness/\
let replay:=set_locals ls(dec_clock site)in
Ya replay(strlit "db")db/\Ya replay(strlit "secured")(n2w 1) /\
exists hash,Ya replay(strlit "root_hash")hash.
Proof.
intros Code Authority Here Db Enter.
pose proof(YfB _ _ _ _ _ _ Authority Here)as Mentioned.
pose proof(proj1(forallb_forall _ _)replay_args_checked args Mentioned)as Scanned.
destruct(Ydpe args Scanned)as(root& ->).
destruct Enter as(values&Eval&Lookup&Time).
cbn[OPT_MMAP eval]in Eval;rewrite Db in Eval.
destruct(eval site root)as[key|]eqn:E in Eval;[|discriminate Eval].
injection Eval as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_from_witness")=
Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],
(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup.
destruct(_&&_)%bool eqn:Shape in Lookup;[|discriminate Lookup].
injection Lookup as<- <- _.
apply andb_true_iff in Shape as(_&Tests);apply bool_decide_spec in Tests.
cbn[List.map]in Tests.
destruct(YdLm _ _ _ _ Tests)as(a&t&Eq&First&Rest);injection Eq as<- <-.
destruct(YdLm _ _ _ _ Rest)as(b&u&Eq' &Middle&End).
injection Eq' as<- <-.
cbn[snd]in Middle.
destruct(Ye9 key(eq_sym Middle))as(hash& ->).
split;[reflexivity|cbn zeta].
unfold Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|exists hash;reflexivity]].
Qed.

Open Scope N_scope.

Theorem Ydpg {F}(en site:state 64 F)q args body ls sh hp ws db:
mapped en ->Yo en hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
memory en ws=panSem.Word db ->w2n ws+8<=w2n hp ->
reached(Yh guestFn_compute_state_root)en q site ->
YN q(strlit "mpt_from_witness")args ->
entry_call site(strlit "mpt_from_witness")args body ls sh ->
let replay:=set_locals ls(dec_clock site)in
body=Yh guestFn_mpt_from_witness/\
reached(Yh guestFn_compute_state_root)en body replay/\
Ya replay(strlit "db")db/\Ya replay(strlit "secured")(n2w 1) /\
exists hash,Ya replay(strlit "root_hash")hash.
Proof.
intros Map Heap Limit Ws Cell Fit Visit Here Enter.
pose proof(YdiI en site q args(proj1 Map)Visit Here)as Local.
pose proof(Ydpc en site q args hp ws db
Map Heap Limit Ws Cell Fit Local Here)as Registry.
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
destruct(Ydpf en site q args body ls sh db Code Local Here Registry Enter)
as(Name&Db&Secured&Hash).
split;[exact Name|split;[|exact(conj Db(conj Secured Hash))]].
eapply reached_child;[exact Visit|].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply bound_run|eapply called_run];exact Enter.
Qed.
End QamS.

Module QamT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qiq QT QMn Qax Qan QQb QaU QdE QcT QQ Qe8 QaVb Qab Qai Qcz QfM QdW QaWz QfW Qao QJ Qbw QaS QamP QuS QamS Qaku QbH Qaa QN QBC QG QjX Qad Qam Qav Qae.

Open Scope N_scope.

Local Abbreviation replay:= (Yh guestFn_compute_state_root).
Local Abbreviation make_handle:= (Yh guestFn_mpt_from_witness).
Local Definition Ydph(p:prog 64):=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_from_witness") |_=>false end.

Local Example witness_constructor_observers:
forallb(YaG Ydph YlV)(functions guestAst)=true/\
forallb(YaG Ydph Yje)(functions guestAst)=true/\
excludes_site Ydph Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma Ydpi {F}(start caller:state 64 F)site args lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start site caller ->lower<=clock caller ->
YN site(strlit "mpt_from_witness")args ->Y8 caller.
Proof.
intros Map Base Standalone Saved Caller Low Here.
assert(Mark:Ydph site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct witness_constructor_observers as(A&I&M).
exact(YkR Ydph start caller site lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)
Map Base Standalone Saved Mark Caller Low).
Qed.




Local Example witness_constructor_decl:
FLOOKUP Yi(strlit "mpt_from_witness")=
Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(make_handle,One)) /\
YeH(strlit "mpt_from_witness")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ydpj {F}(start en fin:state 64 F)ws hi lower outcome q args:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay en ->
evaluate(replay,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
YN q(strlit "mpt_from_witness")args ->
YcE replay en(YpR en ws hi)q(strlit "mpt_from_witness")args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Here caller body ls rt r last At Live Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Scope At)as Caller.
pose proof(path_mapped _ _ _ _ Map Caller)as Mc.
pose proof(Ywc _ _ _ _ At)as Time;rewrite Whole in Time.
destruct(Ydpi start caller q args lower Map Base Standalone Saved Caller
(N.le_trans _ _ _ Low Time)Here)as(hp&fp&sp&Pointers&Arena).
destruct(YcF caller last(strlit "mpt_from_witness")args body ls rt r
(proj1 Mc)(proj2 witness_constructor_decl)Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&_&Lookup&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mc)(proj1 witness_constructor_decl)Lookup)as ->.
destruct(Live)as((top&Hp&Room) &Words).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord top))in Hp.
rewrite(proj1 Pointers)in Hp;injection Hp as<-.
destruct(YdpU(set_locals ls(dec_clock caller))last hp fp sp ret Mc Pointers Arena Run)
as((next&Next&Grow&Limit) &Kept).
split;[exists next;split;[exact Next|lia]|].
intros a Above Below;rewrite Kept by lia;exact(Words a Above Below).
Qed.
End QamT.

Module QamU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QuS QaWz QaVb QG QJ Qaf QT QN QU QQ QdE Qan Qav Qae Qad QaS Qab.

Open Scope N_scope.

Import Qalu QalQ Qalq Qal5 QBC QaWM Qo4 QRm QSB Qal2 QaWL QyM QaNM Qalt QBy.
Theorem Ydpk {F}(start owner en t:state 64 F)ws lo hi hash ret:
mapped en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->You start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya en(strlit "db")db) ->
Ya en(strlit "root_hash")hash ->Y8 en ->YaJ(w2n ws)(globals en) ->
memaddrs en=memaddrs owner ->be en=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->
evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->
exists top kinds live root,ret=ValWord root/\YJW t top live kinds/\YgC live root/\
Yvk t(w2n top)live kinds/\
forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->
(forall n,live n ->Ygs out<=w2n n) /\Ywa t(Ygs out)live kinds.
Proof.
intros M Low Room(Sponge&_&_&_&HashRoom&db&rows&count&Cell&Extent&Registry)Range Db Hash
(hp&fp&sp&Arena&Order)Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top&Top&Fit&Cap);rewrite H in Top;injection Top as<-.
assert(Credit:YaJ(w2n ws)(globals en))by(exists hp;auto).
destruct(YdnE en t hp fp sp db hash rows count lo hi ret M Arena Order(Registry en Credit Dom Byte Keep)
ltac:(lia)ltac:(lia) (Db db Cell)Hash Run)as(bound&kinds&live&root&Result&Final&Forest&Sep&In&Extras&Paths&CA).
destruct Final as(last&Hlast&Bd&Limit).
destruct(YcQe en t hp fp sp ret M Arena Order Run)as(other&Ho&Up&_).
unfold Yo in Ho;rewrite Hlast in Ho;injection Ho as<-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(Ydn8 t _ _ live kinds Bd Paths)|]]]].
- apply(Ydn6 t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia)ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- intros out Bind;assert(Work:Ygs out<=w2n hp)by(unfold Ygs;pose proof(HashRoom out Bind);lia).
split;[|exact(YdlW t _ _ live kinds Work CA)].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[Ydl]in Bad;lia|lia].
Qed.
End QamU.

Module QamV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QuS QaWz QaVb QG QJ Qaf QT QN QU QQ QdE Qan Qav Qae Qad QaS Qab.

Open Scope N_scope.

Import Qalu QalQ Qalq Qal5 QBC QaWM Qo4 QRm QSB Qal2 QaWL QyM.
Import alignment.
Import QBy Qq3 Qaw Qal3 QaO QZ Qaf Qaeu Q0X Q3g QjO QVv Qaj.
Lemma Ydpl {F}(s t:state 64 F)(h:word 64)live kinds:
Yj6(w2n h)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<w2n h ->memory t a=memory s a) ->
Yvk s(w2n h)live kinds ->Yvk t(w2n h)live kinds.
Proof.
intros Blocks D Be Keep Paths n In Pb;destruct(Paths n In Pb)as(key&len&P&L&Slice&Dj).
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt h)as Lim.
assert(Big:48<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
exists key,len;rewrite !Keep by(rewrite Yq by lia;lia);split;[exact P|split;[exact L|split;[|exact Dj]]].
destruct Slice as[Z|(Bound&Read)];[now left|right;split;[exact Bound|]].
intros j J;destruct(Read j J)as(w&Byte&Small);exists w;split;[|exact Small].
unfold Yhn,mem_load_byte in*;rewrite D,Be,Keep;[exact Byte|].
rewrite YdRE,Yq by lia;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem Ydpm {F}(s t:state 64 F)h out root sec ret live kinds:
mapped s ->Yo s h ->w2n h<=w2n Yz ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygs out<=w2n h ->
Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->
YJW s h live kinds ->YgC live root ->(forall n,live n ->Ygs out<=w2n n) ->
Yvk s(w2n h)live kinds ->Ywa s(Ygs out)live kinds ->
evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord h/\Ymf t h(Yab h(n2w 16))out root sec live kinds/\
Yvk t(w2n h)live kinds.
Proof.
intros M H Cap Hash Work R S Pool Child Above Paths Keys Run.
destruct(YcFK s t h root sec ret(proj1 M)H Cap R S Run)as((Value&Size&Limit&Globals&Keep) &Handle).
set(next:=Yab h(n2w 16))in*.
assert(Hp:Yo t next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a)by(intros a A;apply Keep;left;lia).
destruct(YdRM s t h next live kinds Pool ltac:(lia)Hp Old)as(_&Blocks&Graph&Floor&Vs&Cache&Edges).
destruct Pool as(_&Prev&G&F0&V&C&E).
assert(D:holds(Ydjx h kinds live)(memory t)).
{ apply(holds_local _(memory s)(memory t));[intros a Own;apply Old;exact(proj1(Ydjz h kinds live out Prev Above)a Own)|].
exact(conj G(conj V(conj C(conj E(proj1 Prev))))). }
assert(Before:Yvk t(w2n h)live kinds).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ydpl s t h live kinds Prev Dom Be);[intros a Fit;apply Keep;left;exact Fit|exact Paths]. }
split;[exact Value|split;[|exact Before]].
unfold Ymf;split;[exact Hp|split].
- rewrite Globals,FLOOKUP_UPDATE;exact Hash.
- split;[exact Size|split;[exact Work|split;[exact Above|split]]].
+intros n In;left;exact(proj1 Prev n In).
+split;[exact Blocks|split;[exact Floor|split]].
*split;[exact(conj Graph(conj Vs(conj Cache(conj Edges(proj1 Blocks)))))|].
destruct D as(_&Orig&_);intros n off In O Non;destruct(Orig n off In O)as(_&_&_&Range).
left;exact(proj1(proj2(proj2(Range Non)))).
*split;[exact Handle|split;[exact Child|split]].
-- exact(Ydn8 t(w2n h) (w2n next)live kinds ltac:(lia)Before).
-- exact(YdlU s t h _ live kinds kinds Keys Prev Old(fun _ _=>eq_refl)).
Qed.
End QamV.

Module QamW.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QuS QaWz QaVb QG QJ Qaf QT QN QU QQ QdE Qan Qav Qae Qad QaS Qab.

Open Scope N_scope.

Import Qalu QalQ Qalq Qal5 QBC QaWM Qo4 QRm QSB Qal2 QaWL QyM QaNM Qalt QBy.
Import extra.
Import QamU QamV QNT Qaw QaN Qaa Qac Qam.
Local Opaque evaluate Yi.
Local Lemma Ydpn {F}(s t:state 64 F)f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists pc ls rt z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\
Yl t=Yl z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exists pc,ls,rt,z;split;[exists vs;exact(conj A(conj L C))|exact(conj Run eq_refl)].
Qed.
Import QSB.
Theorem Ydpo {F}(start owner s t:state 64 F)ws lo hi hash sec ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_from_witness)s ->
Ya s(strlit "secured")sec ->w2n YG<=lo ->w2n YG+16<=w2n ws ->
You start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya s(strlit "db")db) ->Ya s(strlit "root_hash")hash ->
Y8 s ->YaJ(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->
evaluate(Yh guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h/\
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymf t h(Yab h(n2w 16))out root sec live kinds/\Yvk t(w2n h)live kinds.
Proof.
intros M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Run&Tail& ->).
destruct(Yyr _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs2&pc2&ls2&rt2&val2&z2&last2&A2&L2&First&R2&Second&_).
rewrite Args in A2;injection A2 as<-;rewrite Look in L2;injection L2 as<- <- <-;rewrite Run in R2;injection R2 as<- <-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Operands:forall db hash,Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->
Ya(set_locals ls(dec_clock s))(strlit "db")db/\
Ya(set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold Ya;cbn[set_locals locals];rewrite<-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_&_&_&_&_&db&rows&count&Cell&_).
destruct(Operands db hash(Db db Cell)Hash)as(DbEn&HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->Ya(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as<-;exact DbEn. }
destruct(Ydpk start owner(set_locals ls(dec_clock s))z ws lo hi hash val
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At First))Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)
as(h&kinds&live&root& -> &Pool&Child&Paths&Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en)in*end.
pose proof(Yn _ _ _ _ _ _ At Second)as CallerAt.
pose proof(YP _ _(proj1 M)_ _ CallerAt)as Cc.
destruct(Ydpn _ _ _ _ _ Tail)as(body&pars&shape&end_&Enter&Make&Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller)))by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us&A&L&_);cbn[OPT_MMAP eval]in A;unfold caller in A;cbn[set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "root_node")root)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:Ya entry(strlit "secured")sec)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcHN start entry(Yh guestFn_mpt_new)M B eq_refl New)as(out&Installed&HashOut&base&Hbase&Work&Limit).
assert(H:Yo entry h)by(exact(proj1 Pool)).
unfold Yo in H;rewrite H in Hbase;injection Hbase as<-.
destruct(Keys out Installed)as(Nodes&Cells).
destruct(Ydpm entry end_ h out root sec ret live kinds(path_mapped _ _ _ _ M New)H Limit HashOut Work
N S Pool Child Nodes Paths Cells Make)as(Value&Graph&PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
change(Ymf(Yl last)h(Yab h(n2w 16))out root sec live kinds/\Yvk(Yl last)(w2n h)live kinds);rewrite Same;exact(conj Graph PathsBelow).
Qed.
End QamW.

Module QamX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qiq QT QMn Qax Qan QQb QaU QdE QcT QQ Qe8 QaVb Qab Qai Qcz QfM QdW QaWz QfW Qao QJ Qbw QaS QamP QuS QamS Qaku QbH Qaa QN QBC QG QjX Qad Qam Qav Qae.

Open Scope N_scope.

Local Abbreviation replay:= (Yh guestFn_compute_state_root).
Local Abbreviation make_handle:= (Yh guestFn_mpt_from_witness).
Import QamT QamW Qal5 QSB.
Theorem Ydpp {F}(start en caller last:state 64 F)
site args body ls rt ret ws hp lo hi lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay en ->
w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
You start en ws lo hi ->YdiL en ws hi ->
reached replay en site caller ->lower<=clock caller ->
YN site(strlit "mpt_from_witness")args ->
QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymf last h(Yab h(n2w 16))out root(n2w 1)live kinds/\Yvk last(w2n h)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Frames At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp&_&_&_&HashRoom&db&arr&count&Cell&Extent&Protected).
destruct(Ydpg en caller site args body ls rt hp ws db
Men Heap Limit Ws Cell Fit At Here Enter)as(-> &Entered&DB&Sec&hash&Hash).
pose proof(Yn _ _ _ _ _ _ Visit At)as Caller.
destruct(QamT.Ydpi start caller site args lower Map Base Standalone Saved Caller Low Here)
as(top&fp&sp&Pointers&Arena).
assert(Alloc:YaJ(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct(YdiM en caller ws hi site args(proj1 Men)Alloc Frames At Here)
as(Live&Keep).
destruct Live as(actual&H&Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as<-.
set(z:=set_locals ls(dec_clock caller))in*.
assert(Live:YaJ(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(Ydpo start en z last ws lo hi hash(n2w 1)ret Map Base
(Yn _ _ _ _ _ _ Visit Entered)Sec Floor Room Layout Hi _ Hash(ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena))))Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as<-;exact DB.
Qed.
End QamX.

Module QamY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamC QamB QamA Qalc Qci Qel QamN QamL QamK QamM Qalv QamX QuS Qaku QbH Qai Qan Qad Qae Qal5 QalX QBC QJ Qaf Qa2 QQ QG Qaa Qao QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Example account_region:inside_mark constructor_mark Ydot replay=true/\List.filter constructor_mark(subs replay)=[Y4p].
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ydpq {F}(start en caller:state 64 F)ws entryhp lo hi p:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
You start en ws lo hi ->YdiL en ws hi ->
lreach replay en p caller ->Ydot p=true ->
exists s h out,lreach replay en account_tail s/\ lreach account_tail s p caller/\
Ya s(strlit "state_mpt")h/\YN1 s h out(n2w 1).
Proof.
intros M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At Target.
destruct(Y1f constructor_mark Ydot replay en caller p(proj1 account_region)At Target)
as(q&st&Mark&Make&Path).
assert(Seen:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Mark]).
rewrite(proj2 account_region)in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(Eq&_)|(next&u&Edge&Route)];[subst p;discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Make Edge)as Bound.
let args:=eval vm_compute in(match Y4p with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)st next u)in Edge;
inversion Edge;subst;
match goal with Enter:QJ.entry_call st _ _ ?body ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?val),?z) |- _=>
destruct(Ydpp start en st z Y4p args body ls rt val ws entryhp lo hi 0
M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames(Yac _ _ _ _ Make)(N.le_0_l _)
(conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &_&Graph&Paths)
end.
do 3 eexists;split;[exact Bound|split;[exact Route|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
exists(Yab h(n2w 16)),root,live,kinds;split;[exact Graph|].
pose proof Graph as(_&_&Room&_&_&_&_&_&_&_&_&_&Above).
apply YdnF;[lia|exact Paths|exact Above].
Qed.
End QamY.

Module QamZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamN QamL QamK QamM Qalv QamX QuS Qaku QbH Qai Qan Qad Qae Qal5 QalX QBC QJ Qaf Qa2 QQ QG Qaa Qao QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Theorem Ydpr {F}(start en caller:state 64 F)ws entryhp lo hi p:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
You start en ws lo hi ->YdiL en ws hi ->
lreach replay en p caller ->YdpK p=true ->
exists s h out buf,lreach replay en Ytl s/\lreach Ytl s p caller/\
Ya s(strlit "mpt")h/\Ya s(strlit "vbuf")buf/\w2n buf+96<dimword 64/\w2n h+16<=w2n buf/\
Ydp5 s h out(n2w 1)buf.
Proof.
intros M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At Target.
destruct(YdpS en caller p At Target)as(st&body&ls&rt&val&z&Make&Enter&Run&a&als&art&ptr&t&BufAt&Alloc&Returns&Visit&Tail).
destruct(Ydpp start en st z Y4a YdpJ body ls rt val ws entryhp lo hi 0
M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames(Yac _ _ _ _ Make)(N.le_0_l _)
(conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &_&Graph&Paths).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in*.
destruct(YdpI start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp&Ptr&After).
pose proof(proj1 Graph)as Hp;change(Yo u(Yab h(n2w 16)))in Hp;change(Yo u hp)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(buf:=Yab h(n2w 16))in*.
pose proof Graph as(_&_&Bound&_&_&_&_&_&_&_&_&_&Above).
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YdnF u buf h(Ygs out)(w2n buf+96)live kinds ltac:(lia)Paths Above)as Zone.
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H&V&Cap&New&Grown&End&Clear).
exists(set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t))),h,out,buf;split;[exact Visit|split;[exact Tail|]].
split;[unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H|].
split;[unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V|].
split;[exact Cap|split;[exact Bound|]];exists(Yab buf(n2w 96)),root,live,kinds;exact(conj Grown(conj New(conj End Clear))).
Qed.
End QamZ.

Module Qama.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdZ QT QU QcH Qaf Qao QJ QN Qa2.

Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition Ydps key(p:prog 64):bool:=
match p with
|panLang.Call _ f[Var Local name;_;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(name=key)
|_=>false
end.

Local Definition Ydpt f sh:bool:=
match sh with One=>bool_decide(f=strlit "mpt_from_witness")|_=>false end.




Local Fixpoint constructor_binding_check key live(p:prog 64):bool:=
(negb(Ydps key p) ||live) &&
match p with
|Seq a b|If _ a b=>constructor_binding_check key live a&&constructor_binding_check key live b
|While _ b|Dec _ _ _ b=>constructor_binding_check key live b
|DecCall bound sh f _ b=>
if bool_decide(bound=key)
then let owner:=Ydpt f sh in
(negb owner||(keeps_local key b&&nobind key b)) &&constructor_binding_check key owner b
else constructor_binding_check key live b
|panLang.Call(Some(_,Some(_,(_,handler))))_ _=>constructor_binding_check key live handler
|_=>true
end.




Local Opaque evaluate Yi.
End Qama.

Module Qamb.
Import Base Classical.
Import finite_map alist.
Import extra.
Import panLang.
Import panSem.
Import Ast.
Import Qax QN QT QJ Qaf Qam.

Definition Ydpu mark allow anchor(d:funname*(list(varname*shape)*(prog 64*shape))) :=
bool_decide(fst d=anchor) ||YaG mark allow d.

Section ScopedSites.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Variable anchor:funname.
Variable params:list(varname*shape).
Variable scope_body:prog 64.
Variable returns:shape.
Hypothesis Decl:FLOOKUP Yi anchor=Some(params,(scope_body,returns)).
Hypothesis Checked:forallb(Ydpu mark allow anchor)(functions guestAst)=true.

Local Lemma Ydpv fs f ps b sh:
FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->
forallb(Ydpu mark allow anchor)fs=true ->
f<>anchor ->allow f=true ->excludes_site mark allow b=true.
Proof.
intros Lookup Table Other Allowed.
rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)Table _ Find)as Pass.
unfold Ydpu,YaG in Pass;cbn[fst snd]in Pass.
rewrite Allowed in Pass;destruct(bool_decide _)eqn:Same.
- apply bool_decide_spec in Same;contradiction.
- exact Pass.
Qed.

Local Opaque guestAst.
Local Transparent Yi.

Local Lemma Ydpw {F}(s:state 64 F)f args b ls sh:
code s=Yi ->entry_call s f args b ls sh ->allow f=true ->
excludes_site mark allow b=true \/b=scope_body.
Proof.
intros Code(vs&Args&Lookup&Time)Allowed.
destruct(decide(f=anchor))as[->|Other].
- right;exact(Yai _ _ _ _ _ _ _ _ _ Code Decl Lookup).
- left;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:Found;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold Yi in Found.
exact(Ydpv(functions guestAst)f ps p rt Found Checked Other Allowed).
Qed.

Local Lemma Ydpx {F} p(s:state 64 F)q u:
code s=Yi ->child_run p s q u ->excludes_site mark allow p=true ->
excludes_site mark allow q=true \/q=scope_body.
Proof.
intros Code Next;destruct Next;cbn[excludes_site];intros Pass;
try solve[left;exact Pass];apply andb_true_iff in Pass as[_ Pass];try solve[left;exact Pass].
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;destruct(negb _);tauto.
- apply(Ydpw _ _ _ _ _ _ Code H).
destruct kind as[[dst[[tag[key handler]]|]]|];try exact Pass;apply andb_true_iff in Pass;tauto.
- apply(Ydpw _ _ _ _ _ _ Code H);apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
Qed.

Theorem Ydpy {F} root(start s:state 64 F)p:
code start=Yi ->excludes_site mark allow root=true ->
mark p=true ->reached root start p s ->
exists en,reached root start scope_body en/\reached scope_body en p s.
Proof.
intros Code Root Mark Visit.
assert(Outside:forall q u,reached root start q u ->
excludes_site mark allow q=true \/exists en,reached root start scope_body en/\reached scope_body en q u).
{ intros q u Trace;induction Trace;[now left|].
destruct IHTrace as[Safe|(en&At&Within)].
- destruct(Ydpx _ _ _ _(YP _ _ Code _ _ Trace)H Safe)as[Pass| ->].
+now left.
+right;exists u;split;[eapply reached_child;eassumption|apply reached_root].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(Outside _ _ Visit)as[Pass|Within];[|exact Within].
destruct p;cbn[excludes_site]in Pass;rewrite Mark in Pass;discriminate Pass.
Qed.
End ScopedSites.
End Qamb.

Module Qamc.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qamb QYa Qax QaT QJ Qaf QN QT QG QqC Qao.

Definition replay_setter_site p:=YcED(strlit "mpt_set")p&&YcHn p.
Definition Ydpz(p:prog 64):=
match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_from_witness")
|_=>false
end.
Local Definition Ydq0 p:=replay_setter_site p||Ydpz p.
Local Definition replay_scope:=Yh guestFn_compute_state_root.
Local Definition Ydq1(_:funname):=true.

Local Example replay_setter_origins:
forallb(Ydpu Ydq0 Ydq1(strlit "compute_state_root"))(functions guestAst)=true/\
excludes_site Ydq0 Ydq1 QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_scope_decl:
FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(replay_scope,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Ydq2 {F}(start s:state 64 F)kind k a b c d:
code start=Yi ->k=strlit "state_mpt" \/k=strlit "mpt" ->
reached QG.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->
exists en,reached QG.entry_call start(Yh guestFn_compute_state_root)en/\
reached(Yh guestFn_compute_state_root)en(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s.
Proof.
intros Code[->| ->]Site.
all:eapply(Ydpy _ _ _ _ _ _ replay_scope_decl(proj1 replay_setter_origins));
[exact Code|exact(proj2 replay_setter_origins)|reflexivity|exact Site].
Qed.
End Qamc.

Module Qamd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qax Qaf Qao QJ QN QYa Qa2 QG Qamc.

Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Definition no_site(_:prog 64):=false.
Local Definition Ydq3 f:=
negb(List.existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).

Local Example replay_setter_local_calls:
forallb(YaG no_site Ydq3)(functions guestAst)=true/\
forallb(YaG replay_setter_site Ydq3)(functions guestAst)=true/\
excludes_site no_site Ydq3 replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi Ydq3.

Local Lemma Ydq4 {F}(en site:state 64 F)p:
code en=Yi ->reached replay_body en p site ->replay_setter_site p=true ->
lreach replay_body en p site.
Proof.
intros Code Visit Mark.
destruct(YM2 _ _ _ _ Visit)
as[Direct|(q&caller&f&args&body&ls&rt&At&Here&Enter&Path)];[exact Direct|].
destruct replay_setter_local_calls as(Closed&NoSetter&Base).
assert(Q:excludes_site no_site Ydq3 q=true).
{ clear Here Enter Path Mark NoSetter Visit.
induction At as[|a x b y Prefix IH Edge];[exact Base|].
exact(YC7 no_site Ydq3 Closed _ _ _ _(YP _ _ Code _ _ Prefix)Edge IH). }
assert(Allowed:Ydq3 f=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[<- _].
- lazymatch goal with o:option _|- _=>destruct o as[[dst caught]|]end.
+destruct caught as[[tag[key handler]]|].
*cbn[excludes_site no_site negb]in Q.
repeat rewrite andb_true_iff in Q.
tauto.
*cbn[excludes_site no_site negb]in Q;exact Q.
+cbn[excludes_site no_site negb]in Q;exact Q.
- cbn[excludes_site no_site negb]in Q.
apply andb_true_iff in Q as[_ Tail].
exact(proj1(proj1(andb_true_iff _ _)Tail)). }
pose proof(YP _ _ Code _ _ At)as CallerCode.
pose proof(Yeq _ _ NoSetter _ _ _ _ _ _ CallerCode Enter Allowed)as Body.
assert(InnerCode:code(set_locals ls(dec_clock caller))=Yi)by exact CallerCode.
pose proof(YaT _ _ NoSetter _ _ _ _ InnerCode Body(Yac _ _ _ _ Path))as NoMark.
congruence.
Qed.

Theorem Ydq5 {F}(start caller:state 64 F)kind key a b c d:
code start=Yi ->key=strlit "state_mpt" \/key=strlit "mpt" ->
let site:=panLang.Call kind(strlit "mpt_set")[Var Local key;a;b;c;d]in
reached QG.entry_call start site caller ->
exists en,reached QG.entry_call start replay_body en/\lreach replay_body en site caller.
Proof.
intros Code Key site At.
destruct(Ydq2 start caller kind key a b c d Code Key At)as(en&Scope&Visit).
exists en;split;[exact Scope|].
apply(Ydq4 en caller site(YP _ _ Code _ _ Scope)Visit).
destruct Key as[->| ->];reflexivity.
Qed.
End Qamd.

Module Qame.
Import Base.
Import panLang.
Import panSem panProps.
Import QhT QdP QJ Qaf Qag QQ Qaa QQb QN Qa2 Qiz Qao Qab.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variable callee:funname->bool.


End Heap.
End Qame.

Module Qamf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QuS QaWz QaVb QG QJ Qaf QT QN QU QQ QdE Qan Qav Qae Qad QaS Qab.

Open Scope N_scope.

Import Qalu QalQ Qalq Qal5 QBC QaWM Qo4 QRm QSB Qal2 QaWL QyM.
Import alignment.
Import QBy Qq3 Qaw Qal3 QaO QZ Qaf Qaeu Q0X Q3g QjO QVv Qaj QCz Qzv Qag QMn.


Lemma Ydq6 {F}(s:state 64 F)h:Ydk4 s h ->YcHO s h.
Proof.
intros(hp&out&root&sec&live&kinds&Hp&Hash&Size&Work&Above&_&Blocks&_&
((Graph&_) &_) &Handle&Child&_).
exists hp,root,sec,live,out;exact(conj Hp(conj Hash(conj Size(conj Work(conj Above(conj Handle
(conj(YcHw _ _ _ _ Blocks Graph)Child))))))).
Qed.
End Qamf.

Module Qamg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QMn QQ Qab Qai Qag Qaf Qao QJ QdP QhT QuS QamT Qama Qaku QbH QN QYa Qa2 QG Qad Qae Qamd.

Open Scope N_scope.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Opaque evaluate Yi.

Import QamX Qame Qamf Qal5 Qan.




Definition Ydq7 {F}(start:state 64 F):Prop:=
forall en,reached QG.entry_call start replay_body en ->
exists ws hp lo hi,
w2n YG<=lo/\w2n YG+16<=w2n ws/\Yo en hp/\w2n hp<=w2n Yz/\w2n ws+8<=w2n hp/\hi<=w2n ws/\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\
You start en ws lo hi/\YdiL en ws hi.
End Qamg.

Module Qamh.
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
Import Qgv Qaw Qhq Qav Qae QcK Qa7Q QiZ QdI QQ Qfw Qk7 Qlj QaPH Q4J QjO Qzv QVv QCz QaPI QalU QalX Qal3 Qal4 QyM QSB QalQ QRm Q0X Q3g QaO QaSf Qad.
Import alignment.
 
Lemma Ydq8 {F} dst src len tail(s t:state 64 F)v out ptr n:
code s=Yi ->eval s dst=Some(ValWord out) ->eval s src=Some(ValWord ptr) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n out+n<=dimword 64 ->w2n ptr+n<=dimword 64 ->(w2n out+n<=w2n ptr \/w2n ptr+n<=w2n out) ->
evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->
exists u,locals u=locals s/\globals u=globals s/\code u=Yi/\YdH s u(w2n out)n/\
copy_prefix s u out ptr n/\memaddrs u=memaddrs s/\be u=be s/\evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D S N Fit DR SR Sep E;destruct(Ydq _ _ _ _ _ ltac:(intros a b w R;exact(Yio(copy_call dst src len)eq_refl _ _ _ R))E)as(u&Copy&Run).
destruct(copy_call_range s u dst src len out n C D N Fit DR Copy)as(L&Keep).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Dm&_&Be&_).
exists u;split;[exact L|split;[exact(QiZ.globals_check_sound _ YAF(copy_call dst src len)eq_refl s u _ C Copy)|]].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)|split;[exact Keep|split;[|split;[exact Dm|split;[exact Be|exact Run]]]]].
exact(Ybam s u dst src len out ptr n C D S N Fit DR SR Sep Copy).
Qed.
 
Theorem Ydq9 {F}(s t:state 64 F)hp a b al bl v:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")(n2w al) ->Ya s(strlit "bl")(n2w bl) ->
(al=0 \/w2n a+al<=w2n hp) ->(bl=0 \/w2n b+bl<=w2n hp) ->
YyM s a al ->YyM s b bl ->al+bl+32<dimword 64 ->
evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let next:=Yab hp(n2w(al+bl))in
v=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\w2n hp+al+bl<=w2n next/\w2n next<=w2n Yz/\
YdH s t(w2n hp)(al+bl) /\memaddrs t=memaddrs s/\be t=be s/\Yx2 t hp(n2w(al+bl))(w2n next).
Proof.
intros C P Lim A B Al0 Bl0 Left Right NA NB Fit E next.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&ptr&allocated&last&Args&L&Run&Copies& ->).
change(extra.OPT_MMAP(eval s) [Y4t "al" "bl"]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Y2h _ _ _ _ _ Al0 Bl0),word_add_n2w in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en allocated(n2w(al+bl))ptr C eq_refl Run)as(p&Ptr&Grow&Top& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite P in Ptr;injection Ptr as<-.
pose proof(Grow Lim)as Room;rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var(strlit "out") (ValWord hp) (set_locals(locals s)allocated))in*.
assert(H:Ya entry(strlit "out")hp/\ Ya entry(strlit "al") (n2w al) /\ Ya entry(strlit "bl") (n2w bl) /\
Ya entry(strlit "a")a/\Ya entry(strlit "b")b)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as(HP&Al&Bl&Aptr&Bptr).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(w2n_lt(Yab hp(n2w(al+bl))))as Max.
assert(SeparatedRanges:forall(ptr:word 64)(n:N)(base:word 64),w2n hp<=w2n base ->(n=0 \/w2n ptr+n<=w2n hp) ->
w2n ptr+n<=dimword 64/\(w2n base+n<=w2n ptr \/w2n ptr+n<=w2n base)).
{ intros ptr n base OrderBase[->|Earlier];pose proof(w2n_lt ptr);pose proof(w2n_lt hp);split;lia. }
destruct(SeparatedRanges a al hp(N.le_refl _)Left)as(Ra&Sa).
destruct(Ydq8(named "out")(named "a")(named "al")_ entry last v hp a al Ce HP Aptr Al ltac:(lia)ltac:(lia)Ra Sa Copies)
as(mid&L1&G1&C1&Keep1&First&D1&B1&Tail).
assert(Hm:Ya mid(strlit "out")hp/\Ya mid(strlit "al")(n2w al) /\Ya mid(strlit "bl")(n2w bl) /\Ya mid(strlit "b")b)by(unfold Ya;rewrite L1;auto).
destruct Hm as(Hp1&Al1&Bl1&Bp).
assert(Base:w2n(hp+n2w al)%w=w2n hp+al)by(apply Yq;lia).
destruct(SeparatedRanges b bl(hp+n2w al)%w ltac:(lia)Right)as(Rb&Sb).
destruct(Ydq8(Y4t "out" "al")(named "b")(named "bl")_ mid last v _ b bl C1(Y2h _ _ _ _ _ Hp1 Al1)Bp Bl1 ltac:(lia)ltac:(lia)Rb Sb Tail)
as(done0&L2&G2&C2&Keep2&Second&D2&B2&Ret).
assert(Hd:Ya done0(strlit "out")hp)by(unfold Ya;rewrite L2;exact Hp1).
destruct(Yb8F done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(Carry:forall ptr n,YyM s ptr n ->YyM entry ptr n).
{ unfold entry,YyM,YboA,Yhn;cbn[set_var set_locals memory memaddrs be];rewrite Mem,Dom,End;auto. }
split;[reflexivity|split;[|split;[unfold next;lia|split;[unfold next;exact Top|split]]]].
- change(globals done0=globals s|+ (strlit "heap_ptr",ValWord next));rewrite G2,G1;unfold entry;cbn[set_var set_locals globals];rewrite G;reflexivity.
- intros addr Range;change(memory done0 addr=memory s addr).
rewrite Keep2 by(rewrite Base;destruct Range;[left|right];lia).
rewrite Keep1 by(destruct Range;[left|right];lia).
change(memory allocated addr=memory s addr);rewrite Mem;reflexivity.
- split;[change(memaddrs done0=memaddrs s);rewrite D2,D1;unfold entry;cbn[set_var set_locals memaddrs];rewrite Dom;reflexivity|].
split;[change(be done0=be s);rewrite B2,B1;unfold entry;cbn[set_var set_locals be];rewrite End;reflexivity|].
unfold Yx2;rewrite w2n_n2w,N.mod_small by lia;split;[unfold next;lia|].
exact(YcWz entry mid done0 hp a b al bl ltac:(lia)Right(Carry _ _ NA)(Carry _ _ NB)First Second).
Qed.
Lemma YdqA {F}(s:state 64 F)key(al:N)floor:al<dimword 64 ->
(n2w al=@n2w 64 0 \/Yx2 s key(n2w al)floor) ->(al=0 \/w2n key+al<=floor) /\YyM s key al.
Proof.
intros Lt[Z|(Fit&Pre)].
- apply(f_equal w2n)in Z;rewrite !w2n_n2w,!N.mod_small in Z by(change(dimword 64)with 18446744073709551616 in*;lia);subst al.
split;[now left|intros j J;lia].
- rewrite w2n_n2w,N.mod_small in Fit,Pre by exact Lt;split;[now right|exact Pre].
Qed.
 
Theorem YdqB {F}(s t:state 64 F)h hp out sec live kinds lo a b al bl v:
code s=Yi ->w2n hp<=w2n Yz ->aligned 3 hp ->YQO lo<=w2n hp ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
Yp9 s(w2n hp)lo live kinds a(n2w al) ->Yp9 s(w2n hp)lo live kinds b(n2w bl) ->
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")(n2w al) ->Ya s(strlit "bl")(n2w bl) ->
al+bl+32<dimword 64 ->
evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let next:=Yab hp(n2w(al+bl))in
v=ValWord hp/\Ymg t h next out sec live kinds/\YgE t(w2n next)lo live kinds/\
Yp9 t(w2n next)lo live kinds hp(n2w(al+bl)) /\w2n hp+al+bl<=w2n next/\
(forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0) /\memaddrs t=memaddrs s/\be t=be s/\
(forall k l,Yp9 s(w2n hp)lo live kinds k l ->Yp9 t(w2n next)lo live kinds k l) /\
(forall a0,w2n next<=w2n a0 ->memory t a0=memory s a0) /\w2n next<=w2n Yz.
Proof.
intros C Lim Al Lo Pool Paths Ka Kb A B AL BL Fit E next.
pose proof Pool as(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec).
pose proof(w2n_lt hp)as HpL.
destruct(YdqA s a al(w2n hp)ltac:(lia)(proj1 Ka))as(Left&NA).
destruct(YdqA s b bl(w2n hp)ltac:(lia)(proj1 Kb))as(Right&NB).
destruct(Ydq9 s t hp a b al bl v C P Lim A B AL BL Left Right NA NB Fit E)as(-> &G&Room&Top&Keep&D&Be&Sl).
fold next in G,Room,Top,Sl.
assert(Old:forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0)by(intros a0 A0;apply Keep;now left).
assert(Blk:Yj6(w2n next)live kinds).
{ destruct Blocks as(Bf&Bd);split;[intros n I;specialize(Bf n I);lia|exact Bd]. }
assert(HA8:w2n hp mod 8=0)by(pose proof Al as X;apply aligned_w2n in X;exact X).
assert(FitH:w2n hp+w2n(@n2w 64(al+bl))<dimword 64)by(rewrite w2n_n2w,N.mod_small by lia;pose proof(w2n_lt next);lia).
assert(NewSlice:Yp9 t(w2n next)lo live kinds hp(n2w(al+bl))).
{ split;[right;exact Sl|split].
- intros x Cx(n&In&Lw&Up);pose proof(proj1 Blocks n In).
pose proof(YdlT hp(n2w(al+bl))(w2n hp)x HA8(N.le_refl _)FitH Cx);lia.
- intros x Cx;apply Ydm8;pose proof(YdlT hp(n2w(al+bl))(w2n hp)x HA8(N.le_refl _)FitH Cx);lia. }
split;[reflexivity|split;[|split;[|split;[exact NewSlice|split;[exact Room|split;[exact Old|split;[exact D|split;[exact Be|]]]]]]]].
- split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[lia|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blk|split;[exact Fl|split]]]]]].
+apply(Ydk1 h hp next kinds live(memory t));[lia|].
apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n&In&Lw&Up);pose proof(proj1 Blocks n In);apply Old;lia.
+rewrite Old;[exact Sec|rewrite Yq by lia;lia].
- apply(YdmD s t hp next lo live kinds live kinds Al ltac:(lia)Blocks D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl));
[intros n M0 NL;contradiction|exact Paths].
- split;[intros k l Sk;exact(YdmC s t hp next lo live kinds live kinds k l Al ltac:(lia)D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)Sk)|].
split;[intros a0 A0;apply Keep;right;lia|exact Top].
Qed.
End Qamh.

Module Qami.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qab QaKQ QaQ QaW Qd2 QcF Qay QqC QHd QcP Qck Qa7x QUo.
 
Definition YdqC(k:string)(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(x=strlit k) &&bool_decide(f=strlit "alloc")|_=>false end.
Theorem YdqD {F} k(s u:state 64 F)p:
forallb(YaG(YdqC k)writer_family)(functions guestAst)=true ->
forallb(YaG(YdqC k)Yje)(functions guestAst)=true ->
mapped s ->base_addr s=n2w sourceBase ->
YdqC k p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros Wx Ix M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT(YdqC k)Yje Ix YfX(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k0 sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel(YdqC k)Wx InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Example out_alloc_writers_exclusion:forallb(YaG(YdqC "out")writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example out_alloc_init_exclusion:forallb(YaG(YdqC "out")Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdqE {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YdqC "out" p=true ->reached QG.entry_call s p u ->Ygd u.
Proof. exact(YdqD "out" s u p out_alloc_writers_exclusion out_alloc_init_exclusion). Qed.
Example nib_alloc_writers_exclusion:forallb(YaG(YdqC "nib")writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nib_alloc_init_exclusion:forallb(YaG(YdqC "nib")Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdqF {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YdqC "nib" p=true ->reached QG.entry_call s p u ->Ygd u.
Proof. exact(YdqD "nib" s u p nib_alloc_writers_exclusion nib_alloc_init_exclusion). Qed.
End Qami.

Module Qamj.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qa0L Qfu Qam0 Qoc Qws QyM QaSj QfD QaU3 Qo4 QalT QalS Qal3 QalU QalV QalX QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa6J Qa6K Qqg Qp4 Qab Qal4 QHp Qam3 QaFm Qd9 Qli Qa6I Qa0 QaD Qbf QaSf Qds Qam4 Qamh Qami QamO Qo9 QaG QUo Qcv Qaw QZ QaZ QE2 QcK Qay QaK QU.

Lemma guard_skip {F} g p rest(s:state 64 F)out:eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g p panLang.Skip)rest,s)=out ->evaluate(rest,s)=out.
Proof. intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite YnV in E by exact G;rewrite(evaluate_eqn panLang.Skip)in E;exact E. Qed.
Lemma YdqG {F} g p(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p panLang.Skip,s)=(None,s).
Proof. intros G;rewrite YnV by exact G;rewrite evaluate_eqn;reflexivity. Qed.
Lemma guard_taken {F} g p rest(s t:state 64 F)r:eval s g=Some(ValWord(n2w 1)) ->evaluate(Seq(If g p panLang.Skip)rest,s)=(Some r,t) ->
evaluate(p,s)=(Some r,t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(rest,u)=(Some r,t).
Proof.
intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite YrY in E by exact G.
destruct(evaluate(p,s))as[[o|]u]eqn:P;cbv beta iota in E;[left;exact E|right;exists u;split;[reflexivity|exact E]].
Qed.
Lemma guard_return {F} g e rest(s t:state 64 F)w v:eval s g=Some(ValWord(n2w 1)) ->eval s e=Some(ValWord w) ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)rest,s)=(Some(panSem.Return v),t) ->v=ValWord w/\t=empty_locals s.
Proof.
intros G V E;destruct(guard_taken _ _ _ _ _ _ G E)as[R|(u&R&_)];[exact(YlZ s t e w v V R)|].
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite V in R;destruct(_<=? _)in R;discriminate R.
Qed.
Lemma YdqH {F} g args tail(s t:state 64 F)out:code s=Yi ->
evaluate(Seq(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|tag fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;exact(conj eq_refl E).
- destruct(evaluate(panLang.Call _ _ _,s))as[[r|]last]eqn:Bad.
+injection E as ->_;exfalso;exact(Y5A _ _ _ _ C Bad Logic.I).
+exfalso;exact(Y5A _ _ _ _ C Bad Logic.I).
Qed.
Definition lc(o:N):exp 64:=panLang.Load One(Op asm.Add[lv "nc";panLang.Const(n2w o)]).
Definition YdqI:prog 64:=Dec(strlit "cl")One(Op asm.Add[lv "sl";lc 40])
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))(panLang.Call None(strlit "node_new_ext")[lv "cat";lv "cl";lc 48])panLang.Skip)
(panLang.Call None(strlit "node_new_leaf")[lv "cat";lv "cl";lc 48;lc 56])).
Definition ef_cat:prog 64:=DecCall(strlit "cat")One(strlit "nibbles_concat")[lv "seg";lv "sl";lc 32;lc 40]YdqI.
Definition YdqJ:prog 64:=Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 48)])(lv "nc"))(panLang.Return(lv "node")).
Definition YdqK:prog 64:=Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))YdqJ panLang.Skip)
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)ef_cat).
Definition YdqL:prog 64:=Seq(If(Cmp asm.Equal(lv "nc")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)
(Dec(strlit "ck")One(lc 0)YdqK).
Lemma YdqM:Yh guestFn__delete_ext_finish=YdqL.
Proof. vm_compute;reflexivity. Qed.
 
Record deletion_word_frame(initial final:Yyy)(hp next:word 64)live kinds:Prop:= {
deletion_above:forall a,w2n next<=w2n a ->final a=initial a;
deletion_older:forall a,w2n a+8<=w2n hp ->~YvT live kinds a ->final a=initial a
}.
Arguments deletion_above {_ _ _ _ _ _} _ _ _.
Arguments deletion_older {_ _ _ _ _ _} _ _ _ _.
Coercion deletion_above:deletion_word_frame>->Funclass.
Definition YdqN {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(hp':word 64)more ks:=
Ymg t h hp' out sec more ks/\YgE t(w2n hp')lo more ks/\w2n hp<=w2n hp' /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\
(forall k l,Yp9 s(w2n hp)lo live kinds k l ->Yp9 t(w2n hp')lo more ks k l) /\
deletion_word_frame(memory s)(memory t)hp hp' live kinds/\memaddrs t=memaddrs s/\be t=be s/\w2n hp'<=w2n Yz.
Definition YdqO {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(r:word 64):=exists hp' more ks,
YdqN s t h hp out sec live kinds lo hp' more ks/\YgC more r.
Lemma YdqP {F}(s m t:state 64 F)h hp out sec live kinds lo h1 m1 k1 h2 m2 k2:
YdqN s m h hp out sec live kinds lo h1 m1 k1 ->YdqN m t h h1 out sec m1 k1 lo h2 m2 k2 ->YdqN s t h hp out sec live kinds lo h2 m2 k2.
Proof.
intros(_&_&G1&F1&S1&K1&A1&D1&B1&_)(P2&Q2&G2&F2&S2&K2&A2&D2&B2&L2).
split;[exact P2|split;[exact Q2|split;[lia|split;[|split;[|split;[|split;[|split;[congruence|split;[congruence|exact L2]]]]]]]]].
- intros n I;destruct(F2 n I)as[J|J];[destruct(F1 n J)as[X|X];[now left|right;lia]|right;lia].
- intros n I;destruct(S1 n I)as(Mn&Kn);destruct(S2 n Mn)as(Mn2&Kn2);split;[exact Mn2|congruence].
- intros k l Sk;exact(K2 k l(K1 k l Sk)).
- constructor.
+intros a A;rewrite(A2 a A);apply A1;lia.
+intros a Low Clear;rewrite(deletion_older A2 a ltac:(lia));[exact(deletion_older A1 a Low Clear)|].
intros(n&I&Cell);destruct(F1 n I)as[Old|New];[apply Clear;exists n;rewrite<-(proj2(S1 n Old));auto|lia].
Qed.
Lemma YdqQ {F}(s t:state 64 F)h hp out sec live kinds lo:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
Ymg t h hp out sec live kinds/\YgE t(w2n hp)lo live kinds/\
(forall k l,Yp9 s(w2n hp)lo live kinds k l ->Yp9 t(w2n hp)lo live kinds k l).
Proof.
intros Mm G D Be P Q;split;[|split].
- pose proof P as(_&_&_&_&_&_&_&_&Pm&_).
apply(Ydlz s t h hp out sec live kinds P G);[rewrite Mm;exact Pm|rewrite Mm;reflexivity].
- apply(YdmB s t(w2n hp)lo live kinds(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|intros;rewrite Mm;split;reflexivity|exact Q].
- intros k l K;apply(YdmA s t(w2n hp)lo live kinds k l(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|exact K].
Qed.
Lemma YdqR {F}(s t:state 64 F)h hp out sec live kinds lo:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->w2n hp<=w2n Yz ->YdqN s t h hp out sec live kinds lo hp live kinds.
Proof.
intros Mm G D Be P Q Lim;destruct(YdqQ s t h hp out sec live kinds lo Mm G D Be P Q)as(P' &Q' &K').
split;[exact P'|split;[exact Q'|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact K'|split;[constructor;intros;rewrite Mm;reflexivity|split;[exact D|split;[exact Be|exact Lim]]]]]]]]].
Qed.
Lemma YdqS {F}(s:state 64 F)x a e v:Ya s x a ->eval s(Op asm.Add[Var Local x;e])=Some v ->
exists w,eval s e=Some(ValWord w) /\v=ValWord(a+w)%w.
Proof.
intros X E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in X;rewrite X in E.
destruct(eval s e)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as<-;exists w;split;[reflexivity|rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Lemma Y1h {F}(s:state 64 F)x n o v:Ya s x n ->
eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w o)]))=Some v ->exists w,v=ValWord w/\memory s(n+n2w o)%w=panSem.Word w.
Proof.
intros X E;pose proof(Ybd _ _ _(n2w o)X)as A0;unfold increment in A0.
destruct(YXB s _ _ v A0 E)as(w& -> &Mw);exists w;split;[reflexivity|exact Mw].
Qed.
 
Lemma YdqT {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_node_new_ext)s ->
(exists a b c,Ya s(strlit "nib")a/\Ya s(strlit "nlen")b/\Ya s(strlit "child")c) ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
(forall a,w2n(Yab hp(n2w 56))<=w2n a ->memory t a=memory s a) /\memaddrs t=memaddrs s/\be t=be s/\w2n(Yab hp(n2w 56))<=w2n Yz.
Proof.
intros M B At(a&b&c&A&Bb&Cc)E;destruct(YTn start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp&Ptr&HBase&HLim&HAl).
assert(Sc:YCa(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YaAR s t hp ret C Ptr HLim Sc E)as(_&Room&TopN&_&Outside).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
exists hp;split;[exact Ptr|split;[exact HAl|split;[exact HLim|split;[intros x X;apply Outside;right;lia|split;[exact D|split;[exact Be|exact TopN]]]]]].
Qed.
Lemma YdqU {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->
(exists a b c d,Ya s(strlit "nib")a/\Ya s(strlit "nlen")b/\Ya s(strlit "vptr")c/\Ya s(strlit "vlen")d) ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
(forall a,w2n(Yab hp(n2w 64))<=w2n a ->memory t a=memory s a) /\memaddrs t=memaddrs s/\be t=be s/\w2n(Yab hp(n2w 64))<=w2n Yz.
Proof.
intros M B At(a&b&c&d&A&Bb&Cc&Dd)E;destruct(YTn start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&Ptr&HBase&HLim&HAl).
assert(Sc:YCa(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YaAQ s t hp ret C Ptr HLim Sc E)as(_&Room&TopN&_&Outside).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
exists hp;split;[exact Ptr|split;[exact HAl|split;[exact HLim|split;[intros x X;apply Outside;right;lia|split;[exact D|split;[exact Be|exact TopN]]]]]].
Qed.
 
Theorem YdqV {F}(start s t:state 64 F)h hp out sec live kinds lo cat sl nc l ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdqI s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
live nc ->Yug(kinds nc) ->Yp9 s(w2n hp)lo live kinds cat(sl+l)%w ->memory s(nc+n2w 40)%w=panSem.Word l ->
Ya s(strlit "cat")cat ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")nc ->Ya s(strlit "ck")(YnW(kinds nc)) ->
evaluate(YdqI,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\YdqO s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Inc Pb Ks L40 Ct Sl Nc Ck Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(w2n_lt hp)as HpL.
unfold YdqI in Run,At.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vc&u&Ec&Body& ->).
destruct(YdqS s _ _ _ vc Sl Ec)as(w40&E40& ->).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ec eq_refl))as At1.
destruct(Y1h s(strlit "nc")nc 40(ValWord w40)Nc E40)as(w&Ew&M40);injection Ew as<-;rewrite L40 in M40;injection M40 as<-.
set(s1:=set_var(strlit "cl")(ValWord(sl+l)%w)s)in*.
assert(W1:forall k0 w0,k0<>strlit "cl" ->Ya s k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Cl1:Ya s1(strlit "cl")(sl+l)%w)by apply YaS.
assert(Ct1:Ya s1(strlit "cat")cat)by(apply W1;[discriminate|exact Ct]).
assert(Nc1:Ya s1(strlit "nc")nc)by(apply W1;[discriminate|exact Nc]).
assert(Ck1:Ya s1(strlit "ck")(YnW(kinds nc)))by(apply W1;[discriminate|exact Ck]).
assert(G2:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(YnW(kinds nc)=n2w 2)then n2w 1 else n2w 0)))
by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct Mem as((Graph&_) &_).
destruct(Graph nc Inc)as(_&Ed).
destruct(evaluate_invariants _ _ _ _ Body)as(Du&_&Bu&_).
 
assert(Finish:forall(z:state 64 F)size k,w2n hp+size<=w2n(Yab hp(n2w size)) ->
memory u=memory z ->globals u=globals z ->memaddrs z=memaddrs s ->be z=be s ->
(forall a,w2n a<w2n hp ->memory z a=memory s a) ->(forall a,w2n(Yab hp(n2w size))<=w2n a ->memory z a=memory s a) ->
aligned 3 hp ->Ydl k<=size ->w2n(Yab hp(n2w size))<=w2n Yz ->
Ymg z h(Yab hp(n2w size))out sec(fun x=>live x \/x=hp)(Yht kinds hp k) ->
YgE z(w2n(Yab hp(n2w size)))lo(fun x=>live x \/x=hp)(Yht kinds hp k) ->
YdqO s(set_locals(res_var(locals u)(strlit "cl",FLOOKUP(locals s)(strlit "cl")))u)h hp out sec live kinds lo hp).
{ intros z size k Room Mu Gu Dz Bz Below Above Al Kb TopN P2 Q2.
assert(Same:forall n,live n ->(live n \/n=hp) /\Yht kinds hp k n=kinds n).
{ intros n I;split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(YdqQ z u h _ out sec _ _ lo Mu Gu ltac:(rewrite Du,Dz;reflexivity)ltac:(rewrite Bu,Bz;reflexivity)P2 Q2)as(P3&Q3&K3).
exists(Yab hp(n2w size)),(fun x=>live x \/x=hp),(Yht kinds hp k).
split;[|right;right;reflexivity].
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Du|split;[exact Bu|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(YdmC s z hp(Yab hp(n2w size))lo live kinds _ _ k0 l0 Al ltac:(lia)Dz Bz
ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor.
+intros a A;change(memory u a=memory s a);rewrite Mu;exact(Above a A).
+intros a A _;change(memory u a=memory s a);rewrite Mu;apply Below;lia. }
destruct Pb as[Kl|Ke].
-  
assert(G0:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(rewrite G2,Kl;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G0 Body)as Tc.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _(YdqG _ _ s1 G0)))as At2.
destruct(YdpT _ _ _ _ _ Tc)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At2(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_).
change(extra.OPT_MMAP(eval s1)[lv "cat";lv "cl";lc 48;lc 56]=Some vs)in Args.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Ct1,Cl1 in Args.
destruct(eval s1(lc 48))as[v48|]eqn:E48;[|discriminate Args].
destruct(eval s1(lc 56))as[v56|]eqn:E56;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y1h s1(strlit "nc")nc 48 v48 Nc1 E48)as(vp& -> &M48).
destruct(Y1h s1(strlit "nc")nc 56 v56 Nc1 E56)as(vl& -> &M56).
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s1=Yi),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")cat/\Ya callee(strlit "nlen")(sl+l)%w/\Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vl).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3&H4).
pose proof Pool as(_&_&_&_&_&_&_&_&MemS&_).
pose proof(Ydlr h hp kinds live(memory s)nc 48 MemS Inc ltac:(rewrite Kl;reflexivity))as V0.
change(48+8)with 56 in V0;change(memory s1)with(memory s)in M48,M56;rewrite M48,M56 in V0;cbn[theWord]in V0.
destruct(Ydlx start callee z h hp out sec live kinds cat(sl+l)%w vp vl ret M B AtC Pool V0 H1 H2 H3 H4 Make)as(-> &_&Below&P2).
pose proof(YdmH start callee z h hp out sec live kinds cat(sl+l)%w vp vl _ lo M B AtC Pool V0 H1 H2 H3 H4 Paths Ks Make)as Q2.
destruct(YdqU start callee z(ValWord hp)M B AtC(ex_intro _ cat(ex_intro _ _(ex_intro _ vp(ex_intro _ vl(conj H1(conj H2(conj H3 H4)))))))Make)
as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yo in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Yht in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Ydl]in Fit.
exists hp;split;[reflexivity|split;[|lia]].
apply(Finish z 64 leaf_block Fit Mu Gu Dz Bz Below Above Al0 ltac:(cbn;lia)TopN P2 Q2).
-  
assert(G1:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(n2w 1)))by(rewrite G2,Ke;vm_compute;reflexivity).
destruct(guard_taken _ _ _ s1 u _ G1 Body)as[Tc|(u0&Tn&_)];[|exfalso;exact(Yb92 _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ At1(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ s1 _ G1))as At2;cbn in At2.
destruct(YdpT _ _ _ _ _ Tc)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At2(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_).
change(extra.OPT_MMAP(eval s1)[lv "cat";lv "cl";lc 48]=Some vs)in Args.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Ct1,Cl1 in Args.
destruct(eval s1(lc 48))as[v48|]eqn:E48;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y1h s1(strlit "nc")nc 48 v48 Nc1 E48)as(child& -> &M48).
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s1=Yi),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")cat/\Ya callee(strlit "nlen")(sl+l)%w/\Ya callee(strlit "child")child).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3).
assert(Ch:YgC live child).
{ rewrite Ke in Ed;cbn[YHq]in Ed;change(memory s1)with(memory s)in M48;rewrite M48 in Ed;exact Ed. }
destruct(Ydm5 start callee z h hp out sec live kinds cat(sl+l)%w child ret M B AtC Pool Ch H1 H2 H3 Make)as(-> &_&Below&P2).
pose proof(YdmJ start callee z h hp out sec live kinds cat(sl+l)%w child _ lo M B AtC Pool Ch H1 H2 H3 Paths Ks Make)as Q2.
destruct(YdqT start callee z(ValWord hp)M B AtC(ex_intro _ cat(ex_intro _ _(ex_intro _ child(conj H1(conj H2 H3)))))Make)
as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yo in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Yht in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Ydl]in Fit.
exists hp;split;[reflexivity|split;[|lia]].
apply(Finish z 56 extension_block Fit Mu Gu Dz Bz Below Above Al0 ltac:(cbn;lia)TopN P2 Q2).
Qed.
 
Theorem YdqW {F}(start s t:state 64 F)h hp out sec live kinds lo seg sl nc ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ef_cat s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
live nc ->Yug(kinds nc) ->Yp9 s(w2n hp)lo live kinds seg sl ->
Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")nc ->Ya s(strlit "ck")(YnW(kinds nc)) ->
evaluate(ef_cat,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\YdqO s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Pb Ks Sg Sl Nc Ck Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp&_).
destruct(Ydm9 s(w2n hp)lo live kinds nc Paths Inc Pb)as(k&l&K32&K40&Kn).
unfold ef_cat in Run,At.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Sg,Sl in Args.
destruct(eval s(lc 32))as[v32|]eqn:E32;[|discriminate Args].
destruct(eval s(lc 40))as[v40|]eqn:E40;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y1h s(strlit "nc")nc 32 v32 Nc E32)as(w32& -> &M32);rewrite K32 in M32;injection M32 as<-.
destruct(Y1h s(strlit "nc")nc 40 v40 Nc E40)as(w40& -> &M40);rewrite K40 in M40;injection M40 as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "a")seg/\Ya callee(strlit "al")(n2w(w2n sl)) /\Ya callee(strlit "b")k/\Ya callee(strlit "bl")(n2w(w2n l))).
{ rewrite !n2w_w2n;unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(Ha&Hal&Hb&Hbl).
destruct(YdqE start callee(Yh guestFn_nibbles_concat)M B ltac:(vm_compute;reflexivity)Site)as(hp0&Ptr&HBase&HLim&HAl).
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
assert(SlB:w2n sl<=w2n hp)by(destruct(proj1 Ks)as[->|(F1&_)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(LB:w2n l<=w2n hp)by(destruct(proj1 Kn)as[->|(F1&_)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(HLv:w2n Yz<=68719476736)by(vm_compute;intro X;discriminate X).
assert(Fit:w2n sl+w2n l+32<dimword 64)by(pose proof HLim as HL2;change scratchStart with 2952790016 in HL2;change(dimword 64)with 18446744073709551616;lia).
assert(Ks':Yp9 callee(w2n hp)lo live kinds seg(n2w(w2n sl)))by(rewrite n2w_w2n;exact Ks).
assert(Kn':Yp9 callee(w2n hp)lo live kinds k(n2w(w2n l)))by(rewrite n2w_w2n;exact Kn).
pose proof(YdqB callee z h hp out sec live kinds lo seg k(w2n sl)(w2n l)v C HLim HAl Lo Pool Paths Ks' Kn' Ha Hb Hal Hbl Fit Cat)as Cc.
cbv zeta in Cc;destruct Cc as(-> &PoolZ&PathsZ&NewSl&RoomZ&OldZ&DZ&BZ&KeepSl&AboveZ&TopZ).
set(next:=Yab hp(n2w(w2n sl+w2n l)))in*.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in*end.
assert(We:forall k0 w0,k0<>strlit "cat" ->Ya s k0 w0 ->Ya e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply Yat;[congruence|exact W]).
assert(SumEq:(sl+l)%w=n2w(w2n sl+w2n l))by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
assert(N40:memory e1(nc+n2w 40)%w=panSem.Word l).
{ change(memory z(nc+n2w 40)%w=panSem.Word l);rewrite OldZ;[exact K40|].
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks nc Inc);assert(R:56<=Ydl(kinds nc))by(destruct Pb as[E|E];rewrite E;cbn;lia).
rewrite Yq by lia;lia. }
destruct(YdqV start e1 last h next out sec live kinds lo hp sl nc l ret M B Next PoolZ PathsZ Inc Pb
ltac:(rewrite SumEq;exact NewSl)N40 ltac:(apply YaS)ltac:(apply We;[discriminate|exact Sl])ltac:(apply We;[discriminate|exact Nc])
ltac:(apply We;[discriminate|exact Ck])Tail)as(r& -> & (hp2&m2&k2&Step2&L2) &Ge).
exists r;split;[reflexivity|split;[|lia]].
exists hp2,m2,k2;split;[|exact L2].
apply(YdqP s z _ h hp out sec live kinds lo next live kinds hp2 m2 k2).
- split;[exact PoolZ|split;[exact PathsZ|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact KeepSl|split;[constructor;[exact AboveZ|intros a Low _;apply OldZ;lia]|split;[exact DZ|split;[exact BZ|exact TopZ]]]]]]]]].
- exact Step2.
Qed.
 
Theorem YdqX {F}(start s t:state 64 F)h hp out sec live kinds lo node seg sl nc ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__delete_ext_finish)s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
live node ->kinds node=extension_block ->YgC live nc ->nc<>node ->Yp9 s(w2n hp)lo live kinds seg sl ->
Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")nc ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\YdqO s t h hp out sec live kinds lo r/\(r=n2w 0 \/r=node \/w2n hp<=w2n r).
Proof.
intros M B At Pool Paths Lo In Kn Lc Ne Ks Nd Sg Sl Nc Lim Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
rewrite YdqM in Run,At;unfold YdqL in Run,At.
assert(G0:eval s(Cmp asm.Equal(lv "nc")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(nc=n2w 0)then n2w 1 else n2w 0)))
by(pose proof Nc as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct(bool_decide(nc=n2w 0))eqn:Z.
{ apply(proj1(bool_decide_spec _))in Z;subst nc.
destruct(guard_return _(panLang.Const(n2w 0))_ s t(n2w 0)ret G0 eq_refl Run)as(-> & ->).
exists(n2w 0);split;[reflexivity|split;[|now left]].
exists hp,live,kinds;split;[|now left].
exact(YdqR s(empty_locals s)h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim). }
assert(Nz:nc<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(Inc:live nc)by(destruct Lc as[E0|I];[contradiction|exact I]).
pose proof(guard_skip _ _ _ s _ G0 Run)as Run1.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _(YdqG _ _ s G0)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(vk&u&Ek&Body& ->).
destruct(Y1h s(strlit "nc")nc 0 vk Nc Ek)as(tag& -> &Mt).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s _ Ek eq_refl))as At2.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=YnW(kinds nc)).
{ destruct Mem as((Graph&_) &_);destruct(Graph nc Inc)as(T&_);rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "ck")(ValWord(YnW(kinds nc)))s)in*.
assert(W1:forall k0 w0,k0<>strlit "ck" ->Ya s k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Ck1:Ya s1(strlit "ck")(YnW(kinds nc)))by apply YaS.
assert(G3:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(if bool_decide(YnW(kinds nc)=n2w 3)then n2w 1 else n2w 0)))
by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
assert(G4:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(YnW(kinds nc)=n2w 0)then n2w 1 else n2w 0)))
by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
unfold YdqK in Body,At2.
assert(Cat:Yug(kinds nc) ->
evaluate(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))YdqJ panLang.Skip)
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)ef_cat),s1)=(Some(panSem.Return ret),u) ->
exists r,ret=ValWord r/\YdqO s1 u h hp out sec live kinds lo r/\(r=n2w 0 \/r=node \/w2n hp<=w2n r)).
{ intros Pb Bd.
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;destruct Pb as[E|E];rewrite E;vm_compute;reflexivity).
assert(G4':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)))by(rewrite G4;destruct Pb as[E|E];rewrite E;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G3' Bd)as Bd1.
destruct(YdqH _ _ _ s1 u ret C Bd1)as(_&Bd2).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(YdqG _ _ s1 G3')))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _(YdqG _ _ s1 G4')))as At4.
destruct(YdqW start s1 u h hp out sec live kinds lo seg sl nc ret M B At4 Pool Paths Lo Inc Pb Ks
ltac:(apply W1;[discriminate|exact Sg])ltac:(apply W1;[discriminate|exact Sl])ltac:(apply W1;[discriminate|exact Nc])Ck1 Bd2)
as(r& -> &DG&Ge).
exists r;split;[reflexivity|split;[exact DG|right;right;exact Ge]]. }
destruct(kinds nc)eqn:Kc.
-  
exfalso.
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G3' Body)as Bd1.
destruct(YdqH _ _ _ s1 u ret C Bd1)as(Gz&_).
rewrite G4 in Gz;vm_compute in Gz;discriminate Gz.
- destruct(Cat(or_introl eq_refl)Body)as(r& -> &DG&Rr);exists r;split;[reflexivity|split;[exact DG|exact Rr]].
- destruct(Cat(or_intror eq_refl)Body)as(r& -> &DG&Rr);exists r;split;[reflexivity|split;[exact DG|exact Rr]].
-  
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by(rewrite G3;vm_compute;reflexivity).
destruct(guard_taken _ _ _ s1 u _ G3' Body)as[Tc|(m0&Tn&_)].
2:{ exfalso;unfold YdqJ in Tn;destruct(Ya4 _ _ _ _ Tn)as(m1&_&R2).
rewrite evaluate_eqn in R2;cbn[evaluate_body]in R2;repeat match type of R2 with context[match ?x with _=>_ end]=>destruct x end;discriminate R2. }
unfold YdqJ in Tc.
destruct(Ydq _ _ _ _ _ ltac:(intros a b w R;exact(Yio(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 48)])(lv "nc"))eq_refl _ _ _ R))Tc)as(m&St&Rt).
assert(Nd1:Ya s1(strlit "node")node)by(apply W1;[discriminate|exact Nd]).
assert(Nc1:Ya s1(strlit "nc")nc)by(apply W1;[discriminate|exact Nc]).
pose proof(Ybd _ _ _(n2w 48)Nd1)as A48;unfold increment in A48.
destruct(YbH s1 m _(lv "nc")_ nc A48 Nc1 St)as(_&Cell&Away).
destruct(Ybj _ _ _ _ St)as(Loc&Gl).
destruct(evaluate_invariants _ _ _ _ St)as(Dm&_&Bm&_).
assert(Ndm:Ya m(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd1).
destruct(YlZ m u(lv "node")node ret Ndm Rt)as(-> & ->).
assert(MemT:forall a,memory m a=if decide(a=(node+n2w 48)%w)then panSem.Word nc else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF.
assert(O48:w2n(node+n2w 48)%w=w2n node+48)by(apply Yq;lia).
assert(Chg:forall a,memory m a<>memory s a ->YvT live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[|contradiction].
exists node;split;[exact In|rewrite Kn,O48;cbn[Ydl];lia]. }
exists node;split;[reflexivity|split;[|right;now left]].
exists hp,live,kinds;split;[|right;exact In].
split;[|split;[|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[|split;[|split;[exact Dm|split;[exact Bm|exact Lim]]]]]]]]].
+apply(Ydlz s m h hp out sec live kinds Pool Gl).
*exact(Ydnt h hp kinds live node nc(memory s)(memory m)Blocks In Kn Lc(not_eq_sym(fun E=>Ne(eq_sym E)))Mem MemT).
*apply Away;intro E0;apply(Ydln h hp node kinds live 48 Blocks In(Ap node In)Room);[rewrite Kn;cbn[Ydl];lia|exact E0].
+apply(YdmK s m hp node lo live kinds[48]Blocks In);[|exact Dm|exact Bm| |exact Paths].
*intros o[<-|[]];rewrite Kn;split;[cbn[Ydl];lia|intros _;split;discriminate].
*intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction].
+intros k0 l0 S0;exact(YdmA s m(w2n hp)lo live kinds k0 l0 HpL Dm Bm(fun a X=>or_introl(Chg a X))S0).
+constructor.
*intros a A;change(memory m a=memory s a);apply Away;intro E0;subst a;lia.
*intros a _ Clear;change(memory m a=memory s a);destruct(decide(memory m a=memory s a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg a No)))].
Qed.
End Qamj.

Module QQx.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa0 Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp.
Import SourceSemantics.
Import Qam3 QaFm Qd9 Qa6I Qa0 QaD Qbf QaSf Qds Qam4 Qamh Qami QamO Qo9 QaG QUo Qcv Qaw QZ QaZ QE2 QcK Qay QaK QU Qamj Qnb Qbc Qag QcD Qae Qit Qab Qam0 QaKt QaP QalQ QRm Q0X Qzv Q3g QaO.
 
Lemma YdqY {F} g p rest(s t:state 64 F)v:evaluate(Seq(If g p panLang.Skip)rest,s)=(Some(panSem.Return v),t) ->
(eval s g=Some(ValWord(n2w 0)) /\evaluate(rest,s)=(Some(panSem.Return v),t)) \/
(exists w,eval s g=Some(ValWord w) /\w<>n2w 0/\(evaluate(p,s)=(Some(panSem.Return v),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(rest,u)=(Some(panSem.Return v),t))).
Proof.
intros E;destruct(eval s g)as[[[w]| |]|]eqn:G.
{ destruct(decide(w=n2w 0))as[->|Nw];[left;split;[reflexivity|exact(guard_skip _ _ _ s _ G E)]|right;exists w;split;[reflexivity|split;[exact Nw|]]].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
assert(Bw:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn[ValWord]in E;rewrite Bw in E;cbn[negb]in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P;cbv beta iota in E;[left;exact E|right;exists u;split;[reflexivity|exact E]]. }
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E;discriminate E.
Qed.
 
Theorem YdqZ {F}(start s t:state 64 F)h hp out sec live kinds lo args nib nlen vp vl ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call None(strlit "node_new_leaf")args)s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
YzI hp h kinds live vp vl ->Yp9 s(w2n hp)lo live kinds nib nlen ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->vs=[ValWord nib;ValWord nlen;ValWord vp;ValWord vl]) ->
evaluate(panLang.Call None(strlit "node_new_leaf")args,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\YdqN s t h hp out sec live kinds lo(Yab hp(n2w 64))(fun x=>live x \/x=hp)(Yht kinds hp leaf_block).
Proof.
intros M B At Pool Paths V Ks ArgsEq Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(YdpT _ _ _ _ _ Run)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_);apply ArgsEq in Args;subst vs.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")nib/\Ya callee(strlit "nlen")nlen/\Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vl).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3&H4).
destruct(Ydlx start callee z h hp out sec live kinds nib nlen vp vl ret M B AtC Pool V H1 H2 H3 H4 Make)as(-> &_&Below&P2).
pose proof(YdmH start callee z h hp out sec live kinds nib nlen vp vl _ lo M B AtC Pool V H1 H2 H3 H4 Paths Ks Make)as Q2.
destruct(YdqU start callee z(ValWord hp)M B AtC(ex_intro _ nib(ex_intro _ _(ex_intro _ vp(ex_intro _ vl(conj H1(conj H2(conj H3 H4)))))))Make)
as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yo in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Yht in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Ydl]in Fit.
split;[reflexivity|].
assert(Same:forall n,live n ->(live n \/n=hp) /\Yht kinds hp leaf_block n=kinds n).
{ intros n I;split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(YdqQ z t h _ out sec _ _ lo Mu Gu ltac:(rewrite Dt,Dz;reflexivity)ltac:(rewrite Bt,Bz;reflexivity)P2 Q2)as(P3&Q3&K3).
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Dt|split;[exact Bt|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(YdmC s z hp(Yab hp(n2w 64))lo live kinds _ _ k0 l0 Al0 ltac:(lia)Dz Bz
ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor;[intros a A;rewrite Mu;exact(Above a A)|intros a A _;rewrite Mu;apply Below;lia].
Qed.
Theorem Ydqa {F}(start s t:state 64 F)h hp out sec live kinds lo args nib nlen child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call None(strlit "node_new_ext")args)s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
YgC live child ->Yp9 s(w2n hp)lo live kinds nib nlen ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->vs=[ValWord nib;ValWord nlen;ValWord child]) ->
evaluate(panLang.Call None(strlit "node_new_ext")args,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\YdqN s t h hp out sec live kinds lo(Yab hp(n2w 56))(fun x=>live x \/x=hp)(Yht kinds hp extension_block).
Proof.
intros M B At Pool Paths Ch Ks ArgsEq Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(YdpT _ _ _ _ _ Run)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_);apply ArgsEq in Args;subst vs.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")nib/\Ya callee(strlit "nlen")nlen/\Ya callee(strlit "child")child).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3).
destruct(Ydm5 start callee z h hp out sec live kinds nib nlen child ret M B AtC Pool Ch H1 H2 H3 Make)as(-> &_&Below&P2).
pose proof(YdmJ start callee z h hp out sec live kinds nib nlen child _ lo M B AtC Pool Ch H1 H2 H3 Paths Ks Make)as Q2.
destruct(YdqT start callee z(ValWord hp)M B AtC(ex_intro _ nib(ex_intro _ _(ex_intro _ child(conj H1(conj H2 H3)))))Make)
as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yo in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Yht in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Ydl]in Fit.
split;[reflexivity|].
assert(Same:forall n,live n ->(live n \/n=hp) /\Yht kinds hp extension_block n=kinds n).
{ intros n I;split;[now left|unfold Yht;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YoT(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(YdqQ z t h _ out sec _ _ lo Mu Gu ltac:(rewrite Dt,Dz;reflexivity)ltac:(rewrite Bt,Bz;reflexivity)P2 Q2)as(P3&Q3&K3).
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Dt|split;[exact Bt|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(YdmC s z hp(Yab hp(n2w 56))lo live kinds _ _ k0 l0 Al0 ltac:(lia)Dz Bz
ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor;[intros a A;rewrite Mu;exact(Above a A)|intros a A _;rewrite Mu;apply Below;lia].
Qed.
Definition ln(x:string)(o:N):exp 64:=panLang.Load One(Op asm.Add[lv x;panLang.Const(n2w o)]).
Definition Ydqb:exp 64:=panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 32);Panop Mul[lv "idx";panLang.Const(n2w 8)]]).
Definition cb_len:exp 64:=Op asm.Add[panLang.Const(n2w 1);ln "child" 40].
Definition cb_cat:prog 64:=DecCall(strlit "cat")One(strlit "nibbles_concat")[lv "nib";panLang.Const(n2w 1);ln "child" 32;ln "child" 40]
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))(panLang.Call None(strlit "node_new_leaf")[lv "cat";cb_len;ln "child" 48;ln "child" 56])panLang.Skip)
(panLang.Call None(strlit "node_new_ext")[lv "cat";cb_len;ln "child" 48])).
Definition cb_nib:prog 64:=DecCall(strlit "nib")One(strlit "alloc")[panLang.Const(n2w 8)]
(Seq(StoreByte(lv "nib")(lv "idx"))(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))(panLang.Call None(strlit "node_new_ext")[lv "nib";panLang.Const(n2w 1);lv "child"])panLang.Skip)cb_cat)).
Definition cb_one:prog 64:=Dec(strlit "child")One Ydqb(Dec(strlit "ck")One(ln "child" 0)
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)cb_nib)).
Definition Ydqc:prog 64:=Seq(If(Cmp asm.Equal(lv "vl")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 12)])panLang.Skip)
(panLang.Call None(strlit "node_new_leaf")[lv "node";panLang.Const(n2w 0);ln "node" 160;lv "vl"]).
Definition Ydqd:exp 64:=Op asm.And[Cmp asm.NotEqual(panLang.Const(n2w 0))(Cmp asm.Equal(lv "count")(panLang.Const(n2w 1)));
Cmp asm.NotEqual(panLang.Const(n2w 0))(Cmp asm.Equal(lv "vl")(panLang.Const(n2w 0)))].
Definition Ydqe:prog 64:=Seq(If(Cmp asm.Equal(lv "count")(panLang.Const(n2w 0)))Ydqc panLang.Skip)(Seq(If Ydqd cb_one panLang.Skip)(panLang.Return(lv "node"))).
Definition Ydqf:prog 64:=Dec(strlit "count")One(panLang.Const(n2w 0))(Dec(strlit "idx")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq Yb93(Dec(strlit "vl")One(ln "node" 168)Ydqe)))).
Lemma Ydqg:Yh guestFn__collapse_branch=Ydqf.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydqh {F}(s:state 64 F)c e v:eval s(Op asm.Add[panLang.Const c;e])=Some v ->
exists w,eval s e=Some(ValWord w) /\v=ValWord(c+w)%w.
Proof.
intros E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s e)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as<-;exists w;split;[reflexivity|rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Lemma word_of(m:Yyy)a:m a=panSem.Word(theWord(m a)).
Proof. destruct(m a);reflexivity. Qed.
 
Theorem Ydqi {F}(start s t:state 64 F)h hp out sec live kinds lo nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_cat s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
live child ->Yug(kinds child) ->Yp9 s(w2n hp)lo live kinds nib(n2w 1) ->
Ya s(strlit "nib")nib ->Ya s(strlit "child")child ->Ya s(strlit "ck")(YnW(kinds child)) ->
evaluate(cb_cat,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\YdqO s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Pb Ks Nb Ch Ck Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
destruct(Ydm9 s(w2n hp)lo live kinds child Paths Inc Pb)as(k&l&K32&K40&Kn).
unfold cb_cat in Run,At.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Nb in Args.
destruct(eval s(ln "child" 32))as[v32|]eqn:E32;[|discriminate Args].
destruct(eval s(ln "child" 40))as[v40|]eqn:E40;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y1h s(strlit "child")child 32 v32 Ch E32)as(w32& -> &M32);rewrite K32 in M32;injection M32 as<-.
destruct(Y1h s(strlit "child")child 40 v40 Ch E40)as(w40& -> &M40);rewrite K40 in M40;injection M40 as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "a")nib/\Ya callee(strlit "al")(n2w 1) /\Ya callee(strlit "b")k/\Ya callee(strlit "bl")(n2w(w2n l))).
{ rewrite !n2w_w2n;unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(Ha&Hal&Hb&Hbl).
destruct(YdqE start callee(Yh guestFn_nibbles_concat)M B ltac:(vm_compute;reflexivity)Site)as(hp0&Ptr&HBase&HLim&HAl).
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
assert(LB:w2n l<=w2n hp)by(destruct(proj1 Kn)as[->|(F1&_)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(Fit:1+w2n l+32<dimword 64)by(pose proof HLim as HL2;change scratchStart with 2952790016 in HL2;change(dimword 64)with 18446744073709551616;lia).
assert(Kn':Yp9 callee(w2n hp)lo live kinds k(n2w(w2n l)))by(rewrite n2w_w2n;exact Kn).
pose proof(YdqB callee z h hp out sec live kinds lo nib k 1(w2n l)v C HLim HAl Lo Pool Paths Ks Kn' Ha Hb Hal Hbl Fit Cat)as Cc.
cbv zeta in Cc;destruct Cc as(-> &PoolZ&PathsZ&NewSl&RoomZ&OldZ&DZ&BZ&KeepSl&AboveZ&TopZ).
set(next:=Yab hp(n2w(1+w2n l)))in*.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in*end.
assert(We:forall k0 w0,k0<>strlit "cat" ->Ya s k0 w0 ->Ya e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply Yat;[congruence|exact W]).
assert(Ct1:Ya e1(strlit "cat")hp)by apply YaS.
assert(Ch1:Ya e1(strlit "child")child)by(apply We;[discriminate|exact Ch]).
assert(Ck1:Ya e1(strlit "ck")(YnW(kinds child)))by(apply We;[discriminate|exact Ck]).
pose proof(proj1 Blocks child Inc)as CF.
assert(R:64<=Ydl(kinds child) \/kinds child=extension_block)by(destruct Pb as[E|E];rewrite E;cbn;[left;lia|right;reflexivity]).
assert(Field:forall o,o+8<=Ydl(kinds child) ->memory e1(child+n2w o)%w=memory s(child+n2w o)%w).
{ intros o O;change(memory z(child+n2w o)%w=memory s(child+n2w o)%w);apply OldZ;rewrite Yq by lia;lia. }
assert(SumEq:(n2w 1+l)%w=n2w(1+w2n l))by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
assert(L40:forall x,eval e1 cb_len=Some x ->x=ValWord(n2w 1+l)%w).
{ intros x EL;destruct(Ydqh e1 _ _ _ EL)as(x40&EX& ->).
destruct(Y1h e1(strlit "child")child 40(ValWord x40)Ch1 EX)as(x' &Ex&Mx);injection Ex as<-.
rewrite Field in Mx by(destruct Pb as[E|E];rewrite E;cbn;lia);rewrite K40 in Mx;injection Mx as<-;reflexivity. }
assert(Concat:YdqN s e1 h hp out sec live kinds lo next live kinds).
{ split;[exact PoolZ|split;[exact PathsZ|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact KeepSl|split;[constructor;[exact AboveZ|intros a Bound _;apply OldZ;lia]|split;[exact DZ|split;[exact BZ|exact TopZ]]]]]]]]]. }
pose proof PoolZ as(_&_&_&_&_&_&_&_&MemZ&_).
pose proof Pool as(_&_&_&_&_&_&_&_&MemS&_).
destruct Pb as[Kl|Ke].
-  
assert(G1:eval e1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))=Some(ValWord(n2w 1)))
by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X,Kl;vm_compute;reflexivity).
destruct(guard_taken _ _ _ e1 last _ G1 Tail)as[Tc|(u0&Tn&_)];[|exfalso;exact(Yb92 _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ e1 _ G1))as At2;cbn in At2.
pose proof(Ydlr h next kinds live(memory z)child 48 MemZ Inc ltac:(rewrite Kl;reflexivity))as V0.
change(48+8)with 56 in V0.
assert(ArgsL:forall vs,extra.OPT_MMAP(eval e1)[lv "cat";cb_len;ln "child" 48;ln "child" 56]=Some vs ->
vs=[ValWord hp;ValWord(n2w 1+l)%w;ValWord(theWord(memory z(child+n2w 48)%w));ValWord(theWord(memory z(child+n2w 56)%w))]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Ct1 in A.
destruct(eval e1 cb_len)as[x|]eqn:EL;[|discriminate A].
destruct(eval e1(ln "child" 48))as[y|]eqn:E48;[|discriminate A].
destruct(eval e1(ln "child" 56))as[w|]eqn:E56;[|discriminate A].
cbv beta iota in A;injection A as<-.
rewrite(L40 x eq_refl).
destruct(Y1h e1(strlit "child")child 48 y Ch1 E48)as(y' & -> &My).
destruct(Y1h e1(strlit "child")child 56 w Ch1 E56)as(w' & -> &Mw).
change(memory e1)with(memory z)in My,Mw;rewrite My,Mw;reflexivity. }
destruct(YdqZ start e1 last h next out sec live kinds lo _ hp(n2w 1+l)%w _ _ ret M B At2 PoolZ PathsZ V0
ltac:(rewrite SumEq;exact NewSl)ArgsL Tc)as(-> &Step).
exists next;split;[reflexivity|split;[|lia]].
exists(Yab next(n2w 64)),(fun x=>live x \/x=next),(Yht kinds next leaf_block);split;[|right;right;reflexivity].
exact(YdqP s e1 last h hp out sec live kinds lo next live kinds _ _ _ Concat Step).
-  
assert(G1:eval e1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))
by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X,Ke;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e1 _ G1 Tail)as Tc.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _(YdqG _ _ e1 G1)))as At2.
assert(Gc:YgC live(theWord(memory z(child+n2w 48)%w))).
{ destruct MemS as((Graph&_) &_);destruct(Graph child Inc)as(_&Ed);rewrite Ke in Ed;cbn[YHq]in Ed.
change(memory z(child+n2w 48)%w)with(memory e1(child+n2w 48)%w);rewrite Field by(rewrite Ke;cbn;lia);exact Ed. }
assert(ArgsE:forall vs,extra.OPT_MMAP(eval e1)[lv "cat";cb_len;ln "child" 48]=Some vs ->
vs=[ValWord hp;ValWord(n2w 1+l)%w;ValWord(theWord(memory z(child+n2w 48)%w))]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Ct1 in A.
destruct(eval e1 cb_len)as[x|]eqn:EL;[|discriminate A].
destruct(eval e1(ln "child" 48))as[y|]eqn:E48;[|discriminate A].
cbv beta iota in A;injection A as<-.
rewrite(L40 x eq_refl).
destruct(Y1h e1(strlit "child")child 48 y Ch1 E48)as(y' & -> &My).
change(memory e1)with(memory z)in My;rewrite My;reflexivity. }
destruct(Ydqa start e1 last h next out sec live kinds lo _ hp(n2w 1+l)%w _ ret M B At2 PoolZ PathsZ Gc
ltac:(rewrite SumEq;exact NewSl)ArgsE Tc)as(-> &Step).
exists next;split;[reflexivity|split;[|lia]].
exists(Yab next(n2w 56)),(fun x=>live x \/x=next),(Yht kinds next extension_block);split;[|right;right;reflexivity].
exact(YdqP s e1 last h hp out sec live kinds lo next live kinds _ _ _ Concat Step).
Qed.
Lemma Ydqj {F}(a b:state 64 F)w e1 e2:evaluate(StoreByte e1 e2,a)<>(Some(panSem.Return w),b).
Proof. intros R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;repeat(match type of R with context[match ?x with _=>_ end]=>destruct x end;cbv beta iota in R);congruence. Qed.
 
Lemma Ydqk {F}(s t:state 64 F)h hp out sec live kinds lo next:
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->aligned 3 hp ->
globals t=globals s|+ (strlit "heap_ptr",ValWord next) ->w2n hp<=w2n next ->
(forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->memory t a=memory s a) ->memaddrs t=memaddrs s ->be t=be s ->w2n next<=w2n Yz ->
YdqN s t h hp out sec live kinds lo next live kinds.
Proof.
intros Pool Paths Al G Le Keep D Be Lim.
pose proof Pool as(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec).
pose proof(w2n_lt hp)as HpL.
assert(Old:forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0)by(intros a0 A0;apply Keep;now left).
assert(Blk:Yj6(w2n next)live kinds).
{ destruct Blocks as(Bf&Bd);split;[intros n I;specialize(Bf n I);lia|exact Bd]. }
split;[|split;[|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[|split;[|split;[exact D|split;[exact Be|exact Lim]]]]]]]]].
- split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[lia|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blk|split;[exact Fl|split]]]]]].
+apply(Ydk1 h hp next kinds live(memory t));[lia|].
apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n&In&Lw&Up);pose proof(proj1 Blocks n In);apply Old;lia.
+rewrite Old;[exact Sec|rewrite Yq by lia;lia].
- apply(YdmD s t hp next lo live kinds live kinds Al Le Blocks D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl));
[intros n M0 NL;contradiction|exact Paths].
- intros k l Sk;exact(YdmC s t hp next lo live kinds live kinds k l Al Le D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)Sk).
- constructor;[intros a A;apply Keep;now right|intros a A _;exact(Old a A)].
Qed.
 
Theorem Ydql {F}(start s t:state 64 F)h hp out sec live kinds lo child idx ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_nib s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
live child ->kinds child<>hashed_block ->w2n idx<16 ->
Ya s(strlit "idx")idx ->Ya s(strlit "child")child ->Ya s(strlit "ck")(YnW(kinds child)) ->
evaluate(cb_nib,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\YdqO s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Nh Ib Ix Ch Ck Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
destruct(YdqF start s cb_nib M B ltac:(vm_compute;reflexivity)At)as(hp0&Ptr&HBase&HLim&HAl).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
unfold cb_nib in Run,At.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Alloc&_&Next&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 8)v C eq_refl Alloc)as(p&Pp&Grow&Top& -> &Mz&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Pp;rewrite Hp in Pp;injection Pp as<-.
pose proof(Grow HLim)as Room;change(w2n(@n2w 64 8))with 8 in Room.
set(next:=Yab hp(n2w 8))in*.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in*end.
assert(We:forall k0 w0,k0<>strlit "nib" ->Ya s k0 w0 ->Ya e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply Yat;[congruence|exact W]).
assert(N1:Ya e1(strlit "nib")hp)by apply YaS.
assert(I1:Ya e1(strlit "idx")idx)by(apply We;[discriminate|exact Ix]).
destruct(Ydq _ _ _ _ _(fun a b w=>Ydqj a b w _ _)Tail)as(e2&SB&Rest).
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ SB))as At2.
destruct(YEE(lv "nib")(lv "idx")e1 e2 hp(w2n hp)8 N1 ltac:(lia)SB)as(L2&G2&Keep8).
pose proof(YboJ e1 e2 hp 0(lv "nib")(lv "idx")idx ltac:(intros j J;lia)ltac:(cbn;lia)
ltac:(rewrite(proj1 WORD_ADD_0);exact N1)I1 Ib SB)as Pre1.
destruct(evaluate_invariants _ _ _ _ SB)as(D2&_&B2&_).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Da&_&Ba&_).
assert(Raise:YdqN s e2 h hp out sec live kinds lo next live kinds).
{ apply(Ydqk s e2 h hp out sec live kinds lo next Pool Paths HAl);[| |intros a A|change(memaddrs e2=memaddrs s);rewrite D2;exact Da|change(be e2=be s);rewrite B2;exact Ba|exact Top].
- rewrite G2;unfold e1;cbn[set_var set_locals globals];rewrite Gz;reflexivity.
- lia.
- rewrite Keep8 by(destruct A;[left|right];lia);change(memory z a=memory s a);rewrite Mz;reflexivity. }
pose proof Raise as(PoolN&PathsN&_).
assert(HA8:w2n hp mod 8=0)by(pose proof HAl as X;apply aligned_w2n in X;exact X).
pose proof(w2n_lt next)as NxL.
assert(Slice:Yp9 e2(w2n next)lo live kinds hp(n2w 1)).
{ split;[right;split;[change(w2n(@n2w 64 1))with 1;lia|exact Pre1]|split].
- intros x Cx(n&In&Lw&Up);pose proof(proj1 Blocks n In).
pose proof(YdlT hp(n2w 1)(w2n hp)x HA8(N.le_refl _)ltac:(change(w2n(@n2w 64 1))with 1;lia)Cx);lia.
- intros x Cx;apply Ydm8;pose proof(YdlT hp(n2w 1)(w2n hp)x HA8(N.le_refl _)ltac:(change(w2n(@n2w 64 1))with 1;lia)Cx);lia. }
assert(Ch2:Ya e2(strlit "child")child)by(unfold Ya;rewrite L2;exact(We(strlit "child")child ltac:(discriminate)Ch)).
assert(Ck2:Ya e2(strlit "ck")(YnW(kinds child)))by(unfold Ya;rewrite L2;exact(We(strlit "ck")(YnW(kinds child))ltac:(discriminate)Ck)).
assert(N2:Ya e2(strlit "nib")hp)by(unfold Ya;rewrite L2;exact N1).
assert(G3:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(if bool_decide(YnW(kinds child)=n2w 3)then n2w 1 else n2w 0)))
by(pose proof Ck2 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct(kinds child)eqn:Kc;[contradiction| | |].
-  
assert(G0:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e2 _ G0 Rest)as Cat.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(YdqG _ _ e2 G0)))as AtC.
destruct(Ydqi start e2 last h next out sec live kinds lo hp child ret M B AtC PoolN PathsN ltac:(lia)Inc
ltac:(rewrite Kc;now left)Slice N2 Ch2 ltac:(rewrite Kc;exact Ck2)Cat)as(r& -> & (h2&m2&k2&St2&L2r) &Ge).
exists r;split;[reflexivity|split;[|lia]];exists h2,m2,k2;split;[exact(YdqP s e2 last h hp out sec live kinds lo next live kinds h2 m2 k2 Raise St2)|exact L2r].
-  
assert(G0:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e2 _ G0 Rest)as Cat.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(YdqG _ _ e2 G0)))as AtC.
destruct(Ydqi start e2 last h next out sec live kinds lo hp child ret M B AtC PoolN PathsN ltac:(lia)Inc
ltac:(rewrite Kc;now right)Slice N2 Ch2 ltac:(rewrite Kc;exact Ck2)Cat)as(r& -> & (h2&m2&k2&St2&L2r) &Ge).
exists r;split;[reflexivity|split;[|lia]];exists h2,m2,k2;split;[exact(YdqP s e2 last h hp out sec live kinds lo next live kinds h2 m2 k2 Raise St2)|exact L2r].
-  
assert(G1:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by(rewrite G3;vm_compute;reflexivity).
destruct(guard_taken _ _ _ e2 last _ G1 Rest)as[Tc|(u0&Tn&_)];[|exfalso;exact(Yb92 _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ e2 _ G1))as AtE;cbn in AtE.
assert(ArgsE:forall vs,extra.OPT_MMAP(eval e2)[lv "nib";panLang.Const(n2w 1);lv "child"]=Some vs ->vs=[ValWord hp;ValWord(n2w 1);ValWord child]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite N2,Ch2 in A;injection A as<-;reflexivity. }
destruct(Ydqa start e2 last h next out sec live kinds lo _ hp(n2w 1)child ret M B AtE PoolN PathsN(or_intror Inc)Slice ArgsE Tc)as(-> &Step).
exists next;split;[reflexivity|split;[|lia]].
exists(Yab next(n2w 56)),(fun x=>live x \/x=next),(Yht kinds next extension_block);split;[|right;right;reflexivity].
exact(YdqP s e2 last h hp out sec live kinds lo next live kinds _ _ _ Raise Step).
Qed.
Lemma Ydqm {F}(s:state 64 F)e p v:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some v ->memaddrs s p.
Proof.
intros A V;cbn[eval]in V;rewrite A in V;destruct(is_wf_shape _ _)in V;[|discriminate V].
unfold mem_load in V;cbn[mem_load_f ValWord]in V;destruct(classical_dec(pred_set.IN p(memaddrs s)))in V;[exact i|discriminate V].
Qed.
 
Lemma Ydqn {F}(s:state 64 F)x v:memaddrs s=ordinaryDomain ->Ya s x(n2w 0) ->
eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w 0)]))=Some v ->False.
Proof.
intros Dm X E;pose proof(Ybd _ _ _(n2w 0)X)as A0;unfold increment in A0.
pose proof(Ydqm s _ _ v A0 E)as In;rewrite Dm in In.
assert(Z:(n2w 0+n2w 0:word 64)%w=byte_align(n2w 0))by(vm_compute;reflexivity).
rewrite Z in In;pose proof(Ya23 _ In)as(Lo&_).
change(w2n(@n2w 64 0))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
 
Theorem Ydqo {F}(start s t:state 64 F)h hp out sec live kinds lo node j ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_one s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
live node ->kinds node=branch_block ->j<16 ->Ya s(strlit "idx")(n2w j) ->Ya s(strlit "node")node ->
evaluate(cb_one,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\YdqO s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo In Kn J Ix Nd Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
unfold cb_one in Run,At.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vc&u&Ec&Body& ->).
pose proof(Ydnf s(strlit "node")(lv "idx")node j Nd Ix)as A0.
change(eval s(panLang.Load One(slot_expr(strlit "node")(lv "idx")))=Some vc)in Ec.
destruct(YXB s _ _ vc A0 Ec)as(child& -> &Mc).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ec eq_refl))as At1.
set(s0:=set_var(strlit "child")(ValWord child)s)in*.
assert(W0:forall k0 w0,k0<>strlit "child" ->Ya s k0 w0 ->Ya s0 k0 w0)by(intros k0 w0 X W;unfold s0;apply Yat;[congruence|exact W]).
assert(Ch0:Ya s0(strlit "child")child)by apply YaS.
assert(Lc:YgC live child).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHq]in Ed.
specialize(Ed j J);unfold Ynf in Ed;rewrite Mc in Ed;exact Ed. }
destruct(returned_decl _ _ _ _ _ _ _ Body)as(vk&u1&Ek&Body1& ->).
assert(Nz:child<>n2w 0).
{ intros ->;exact(Ydqn s0(strlit "child")vk(proj2 Ms)Ch0 Ek). }
assert(Inc:live child)by(destruct Lc as[Z|I];[contradiction|exact I]).
destruct(Y1h s0(strlit "child")child 0 vk Ch0 Ek)as(tag& -> &Mt).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s0 _ Ek eq_refl))as At2.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=YnW(kinds child)).
{ destruct Mem as((Graph&_) &_);destruct(Graph child Inc)as(T&_);change(memory s0 child)with(memory s child)in Mt;rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "ck")(ValWord(YnW(kinds child)))s0)in*.
assert(W1:forall k0 w0,k0<>strlit "ck" ->Ya s0 k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Ck1:Ya s1(strlit "ck")(YnW(kinds child)))by apply YaS.
destruct(YdqH _ _ _ s1 u1 ret C Body1)as(Gz&Rest).
assert(Nh:kinds child<>hashed_block).
{ intro Hk;pose proof Ck1 as X;unfold Ya in X;cbn[eval lv]in Gz;rewrite X,Hk in Gz;vm_compute in Gz;discriminate Gz. }
assert(G0:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)))by exact Gz.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(YdqG _ _ s1 G0)))as At3.
assert(Ib:w2n(@n2w 64 j)<16)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact J).
destruct(Ydql start s1 u1 h hp out sec live kinds lo child(n2w j)ret M B At3 Pool Paths Lo Inc Nh Ib
ltac:(apply W1;[discriminate|apply W0;[discriminate|exact Ix]])ltac:(apply W1;[discriminate|exact Ch0])Ck1 Rest)
as(r& -> &DG&Ge).
exists r;split;[reflexivity|split;[exact DG|exact Ge]].
Qed.
 
Lemma Ydqp {F}(s t:state 64 F):evaluate(cb_cat,s)<>(None,t).
Proof. intro E;unfold cb_cat in E;destruct(YcHi _ _ _ _ _ _ _ E)as(en&last&_&R&_);destruct(Ya4 _ _ _ _ R)as(u&_&T);exact(Yb92 _ _ _ _ T). Qed.
Lemma Ydqq {F}(s t:state 64 F):evaluate(cb_nib,s)<>(None,t).
Proof.
intro E;unfold cb_nib in E;destruct(YcHi _ _ _ _ _ _ _ E)as(en&last&_&R&_).
destruct(Ya4 _ _ _ _ R)as(u&_&R2);destruct(Ya4 _ _ _ _ R2)as(u2&_&R3);exact(Ydqp _ _ R3).
Qed.
Lemma Ydqr {F}(s t:state 64 F):evaluate(cb_one,s)<>(None,t).
Proof.
intro E;unfold cb_one in E;destruct(YdU _ _ _ _ _ _ E)as(v&u&_&R&_);destruct(YdU _ _ _ _ _ _ R)as(v2&u2&_&R2&_).
destruct(Ya4 _ _ _ _ R2)as(u3&_&R3);exact(Ydqq _ _ R3).
Qed.
Lemma Ydqs {F}(s t:state 64 F):evaluate(Ydqc,s)<>(None,t).
Proof. intro E;unfold Ydqc in E;destruct(Ya4 _ _ _ _ E)as(u&_&T);exact(Yb92 _ _ _ _ T). Qed.
Lemma Ydqt {F}(a b:state 64 F)w:evaluate(Yb93,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Ft:ordinary_with_bytes Yb93=true)by(vm_compute;reflexivity);pose proof(YfQ Yb93 Ft _ _ _ R)as Q;exact Q. Qed.
 
Theorem Ydqu {F}(start s t:state 64 F)h hp out sec live kinds lo node ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__collapse_branch)s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
live node ->kinds node=branch_block ->Ya s(strlit "node")node ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\YdqO s t h hp out sec live kinds lo r/\(r=node \/w2n hp<=w2n r).
Proof.
intros M B At Pool Paths Lo In Kn Nd Lim Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
rewrite Ydqg in Run,At;unfold Ydqf in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ix0:Ya entry(strlit "idx")(n2w 0))by(unfold entry;apply Yat;[discriminate|apply YaS]).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry;apply YaS).
assert(Nd0:Ya entry(strlit "node")node)
by(unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Nd]]]).
destruct(Ydq _ _ _ _ _(fun a b w=>Ydqt a b w)Run)as(m&Sc&Rest).
assert(Z16:(0:N)<=16)by lia.
assert(Z16':(0:N)<16)by lia.
destruct(Yb97 entry m 0 Z16 I0(ex_intro _ 0(conj Z16' Ix0))Sc)as(j&J&IxM).
pose proof(Yf5 no_reads(@Yg5 F)Yb93 eq_refl entry m None C Sc)as Obs.
assert(MemM:memory m=memory s)by exact(f_equal fst Obs).
assert(GlM:globals m=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Sc)as(DmM&_&BeM&_).
assert(NdM:Ya m(strlit "node")node).
{ unfold Ya;rewrite(Ybk(strlit "node")Yb93 eq_refl _ _ _ Sc Logic.I);exact Nd0. }
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Sc))as AtR.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(vv&u&Ev&Body& ->).
destruct(Y1h m(strlit "node")node 168 vv NdM Ev)as(vl& -> &Mvl).
pose proof(reached_child _ _ _ _ _ _ AtR(dec_run _ _ _ _ m _ Ev eq_refl))as AtB.
set(m1:=set_var(strlit "vl")(ValWord vl)m)in*.
assert(Step0:YdqN s m1 h hp out sec live kinds lo hp live kinds).
{ apply(YdqR s m1 h hp out sec live kinds lo);[exact MemM|exact GlM|change(memaddrs m=memaddrs s);rewrite DmM;reflexivity|change(be m=be s);rewrite BeM;reflexivity|exact Pool|exact Paths|exact Lim]. }
pose proof Step0 as(P1&Q1&_).
assert(Nd1:Ya m1(strlit "node")node)by(unfold m1;apply Yat;[discriminate|exact NdM]).
assert(Ix1:Ya m1(strlit "idx")(n2w j))by(unfold m1;apply Yat;[discriminate|exact IxM]).
assert(Vl1:Ya m1(strlit "vl")vl)by(unfold m1;apply YaS).
assert(C1:code m1=Yi)by(change(code m=Yi);rewrite(evaluate_code_invariant _ _ _ _ Sc);exact C).
unfold Ydqe in Body,AtB.
destruct(YdqY _ _ _ m1 u ret Body)as[(G0&Body2)|(w&Gw&Nw& [Zr|(u0&Zn&_)])].
- pose proof(reached_child _ _ _ _ _ _ AtB(seq_right_run _ _ _ _(YdqG _ _ m1 G0)))as AtS.
destruct(YdqY _ _ _ m1 u ret Body2)as[(G1&Ret)|(w1&Gw1&Nw1& [One|(u0&On&_)])].
+destruct(YlZ m1 u(lv "node")node ret Nd1 Ret)as(-> & ->).
exists node;split;[reflexivity|split;[|now left]].
exists hp,live,kinds;split;[|right;exact In].
exact(YdqP s m1 _ h hp out sec live kinds lo hp live kinds hp live kinds Step0
(YdqR m1 _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl P1 Q1 Lim)).
+pose proof(reached_child _ _ _ _ _ _ AtS(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ m1 _ Gw1))as AtO.
assert(Tk:negb(bool_decide(w1=n2w 0))=true)by(destruct(bool_decide(w1=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn in AtO;rewrite Tk in AtO.
destruct(Ydqo start m1 u h hp out sec live kinds lo node j ret M B AtO P1 Q1 Lo In Kn J Ix1 Nd1 One)as(r& -> & (h2&m2&k2&St2&L2) &Ge).
exists r;split;[reflexivity|split;[|right;exact Ge]].
exists h2,m2,k2;split;[exact(YdqP s m1 u h hp out sec live kinds lo hp live kinds h2 m2 k2 Step0 St2)|exact L2].
+exfalso;exact(Ydqr _ _ On).
-  
pose proof(reached_child _ _ _ _ _ _ AtB(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ m1 _ Gw))as AtZ.
assert(Tk:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn in AtZ;rewrite Tk in AtZ.
unfold Ydqc in Zr,AtZ.
destruct(YdqH _ _ _ m1 u ret C1 Zr)as(Gv&Tl).
pose proof(reached_child _ _ _ _ _ _ AtZ(seq_right_run _ _ _ _(YdqG _ _ m1 Gv)))as AtT.
pose proof P1 as(_&_&_&_&_&_&_&_&Mem1&_).
pose proof(Ydlr h hp kinds live(memory m1)node 160 Mem1 In ltac:(rewrite Kn;reflexivity))as V0.
change(160+8)with 168 in V0;change(memory m1)with(memory m)in V0;rewrite Mvl in V0;cbn[theWord]in V0.
assert(Ks0:Yp9 m1(w2n hp)lo live kinds node(n2w 0)).
{ split;[now left|split;[intros x(i&I&_);change(w2n(@n2w 64 0))with 0 in I;lia|intros x(i&I&_);change(w2n(@n2w 64 0))with 0 in I;lia]]. }
assert(ArgsZ:forall vs,extra.OPT_MMAP(eval m1)[lv "node";panLang.Const(n2w 0);ln "node" 160;lv "vl"]=Some vs ->
vs=[ValWord node;ValWord(n2w 0);ValWord(theWord(memory m(node+n2w 160)%w));ValWord vl]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Nd1,Vl1 in A.
destruct(eval m1(ln "node" 160))as[y|]eqn:E1;[|discriminate A].
cbv beta iota in A;injection A as<-.
destruct(Y1h m1(strlit "node")node 160 y Nd1 E1)as(y' & -> &My).
change(memory m1)with(memory m)in My;rewrite My;reflexivity. }
destruct(YdqZ start m1 u h hp out sec live kinds lo _ node(n2w 0)_ vl ret M B AtT P1 Q1 V0 Ks0 ArgsZ Tl)as(-> &Step).
exists hp;split;[reflexivity|split;[|right;lia]].
exists(Yab hp(n2w 64)),(fun x=>live x \/x=hp),(Yht kinds hp leaf_block);split;[|right;right;reflexivity].
exact(YdqP s m1 u h hp out sec live kinds lo hp live kinds _ _ _ Step0 Step).
- exfalso;exact(Ydqs _ _ Zn).
Qed.
End QQx.

Module Qamk.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa0 Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp.
Import SourceSemantics.
Import Qam3 QaFm Qd9 Qa6I Qa0 QaD Qbf QaSf Qds Qam4 Qamh Qami QamO Qo9 QaG Qcv Qaw QZ QaZ QE2 QcK Qay QaK QU Qamj QQx Qbc Qam0 QaP QalQ Qa7R QHv Qa7W Qk9 Qfu QPA Qk7.

 
Inductive dl_frame:=DExt(seg sl:word 64) |DBranch(idx:N).
Fixpoint dl_stack(m:Yyy)(top:word 64)(fs:list(word 64*dl_frame)):Prop:=
match fs with
|[]=>top=n2w 0
|(n,f)::rest=>top<>n2w 0/\scratchStart<=w2n top/\w2n top+40<=scratchEnd/\m(top+n2w 8)%w=panSem.Word n/\
(match f with
|DExt seg sl=>m(top+n2w 16)%w=panSem.Word(n2w 2) /\m(top+n2w 24)%w=panSem.Word seg/\m(top+n2w 32)%w=panSem.Word sl
|DBranch i=>m(top+n2w 16)%w=panSem.Word(n2w 3) /\m(top+n2w 32)%w=panSem.Word(n2w i) /\i<16 end) /\
exists prev,m top=panSem.Word prev/\dl_stack m prev rest end.
Fixpoint dl_ok {F}(s:state 64 F)(hp hp0:word 64)(live:word 64->Prop)kinds lo(fs:list(word 64*dl_frame)):Prop:=
match fs with
|[]=>True
|(n,f)::rest=>live n/\n<>n2w 0/\w2n n+8<=w2n hp0/\
(match f with DExt seg sl=>kinds n=extension_block/\Yp9 s(w2n hp)lo live kinds seg sl|DBranch _=>kinds n=branch_block end) /\
(match rest with[]=>True|(n',_)::_=>n'<>n end) /\dl_ok s hp hp0 live kinds lo rest end.
Definition Ydqv(fs:list(word 64*dl_frame))(res:word 64):=match fs with[]=>True|(n,_)::_=>res<>n end.
Lemma Ydqw(m m':Yyy)top fs:(forall a,scratchStart<=w2n a ->m' a=m a) ->dl_stack m top fs ->dl_stack m' top fs.
Proof.
intros Keep;revert top;induction fs as[|(n,f)rest IH];intros top S;[exact S|].
destruct S as(Nz&Lo&Hi&N8&Fr&prev&Pv&R).
assert(Off:forall o,o<40 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall o,o<40 ->m'(top+n2w o)%w=m(top+n2w o)%w)by(intros o O;apply Keep;rewrite Off by exact O;lia).
split;[exact Nz|split;[exact Lo|split;[exact Hi|split;[rewrite K by lia;exact N8|split]]]].
- destruct f;rewrite !K by lia;exact Fr.
- exists prev;split;[rewrite Keep by lia;exact Pv|exact(IH prev R)].
Qed.
Lemma Ydqx {F}(s t:state 64 F)h hp out sec live kinds lo hp' more ks hp0 fs:
YdqN s t h hp out sec live kinds lo hp' more ks ->dl_ok s hp hp0 live kinds lo fs ->dl_ok t hp' hp0 more ks lo fs.
Proof.
intros(_&_&_&_&Same&Ks&_);induction fs as[|(n,f)rest IH];intros D;[exact Logic.I|].
destruct D as(In&Nz&Lo&Fk&Adj&R);destruct(Same n In)as(Mn&Kn).
split;[exact Mn|split;[exact Nz|split;[exact Lo|split;[|split;[exact Adj|exact(IH R)]]]]].
destruct f as[seg sl|i];[rewrite Kn;exact(conj(proj1 Fk)(Ks _ _(proj2 Fk)))|rewrite Kn;exact Fk].
Qed.
Lemma Ydqy {F}(s:state 64 F)e c w:eval s(Cmp asm.Equal e(panLang.Const c))=Some(ValWord w) ->
exists v,eval s e=Some(ValWord v) /\w=(if bool_decide(v=c)then n2w 1 else n2w 0).
Proof.
intros E;cbn[eval]in E;destruct(eval s e)as[[[v]| |]|];cbn in E;try discriminate E.
injection E as<-;exists v;split;[reflexivity|reflexivity].
Qed.
 
Theorem Ydqz {F}(start s1 s2:state 64 F)h hp out sec live kinds lo top n seg sl res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb9V s1 ->
Ymg s1 h hp out sec live kinds ->YgE s1(w2n hp)lo live kinds ->YQO lo<=w2n hp ->w2n hp<=w2n Yz ->
live n ->kinds n=extension_block ->Yp9 s1(w2n hp)lo live kinds seg sl ->YgC live res ->res<>n ->
Ya s1(strlit "fnode")n ->Ya s1 YbJ top ->Ya s1(strlit "res")res ->
memory s1(top+n2w 24)%w=panSem.Word seg ->memory s1(top+n2w 32)%w=panSem.Word sl ->
evaluate(Yb9V,s1)=(None,s2) ->
exists r hp' more ks,YdqN s1 s2 h hp out sec live kinds lo hp' more ks/\YgC more r/\(r=n2w 0 \/r=n \/w2n hp<=w2n r) /\
Ya s2(strlit "res")r/\(forall k w,k<>strlit "res" ->Ya s1 k w ->Ya s2 k w).
Proof.
intros M B At Pool Paths Lo Lim In Kn Ks Lr Ne Fn Tp Rs M24 M32 Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold Yb9V,Yb9S in Run,At.
destruct(Yq6 _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact Run]]]. }
unfold Yb9U in Args;cbn[extra.OPT_MMAP]in Args.
assert(EF:eval s1(named "fnode")=Some(ValWord n))by exact Fn.
assert(ER:eval s1(named "res")=Some(ValWord res))by exact Rs.
rewrite EF,ER in Args.
destruct(eval s1(panLang.Load One(increment YbJ(n2w 24))))as[v24|]eqn:E24;[|discriminate Args].
destruct(eval s1 saved_slot)as[v32|]eqn:E32;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
unfold increment in E24;destruct(Y1h s1 YbJ top 24 v24 Tp E24)as(w24& -> &W24);rewrite M24 in W24;injection W24 as<-.
unfold saved_slot,increment in E32;destruct(Y1h s1 YbJ top 32 v32 Tp E32)as(w32& -> &W32);rewrite M32 in W32;injection W32 as<-.
assert(D:FLOOKUP Yi(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yh guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "node")n/\Ya callee(strlit "seg")seg/\Ya callee(strlit "sl")sl/\Ya callee(strlit "nc")res).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3&H4).
destruct(YdqX start callee z h hp out sec live kinds lo n seg sl res v M B Visit Pool Paths Lo In Kn Lr Ne Ks H1 H2 H3 H4 Lim Call)
as(r& -> & (hp' &more&ks&Step&Lc) &Rr).
exists r,hp',more,ks;split;[exact Step|split;[exact Lc|split;[exact Rr|split;[apply YaS|]]]].
intros k w X W;apply Yat;[congruence|exact W].
Qed.
 
Theorem Ydr0 {F}(start s1 s2:state 64 F)h hp out sec live kinds lo top n i res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb9T s1 ->
Ymg s1 h hp out sec live kinds ->YgE s1(w2n hp)lo live kinds ->YQO lo<=w2n hp ->w2n hp<=w2n Yz ->
live n ->kinds n=branch_block ->i<16 ->YgC live res ->res<>n ->
Ya s1(strlit "fnode")n ->Ya s1 YbJ top ->Ya s1(strlit "res")res ->memory s1(top+n2w 32)%w=panSem.Word(n2w i) ->
evaluate(Yb9T,s1)=(None,s2) ->
exists r hp' more ks,YdqN s1 s2 h hp out sec live kinds lo hp' more ks/\YgC more r/\(r=n \/w2n hp<=w2n r) /\
Ya s2(strlit "res")r/\(forall k w,k<>strlit "res" ->Ya s1 k w ->Ya s2 k w).
Proof.
intros M B At Pool Paths Lo Lim In Kn I Lr Ne Fn Tp Rs M32 Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
unfold Yb9T in Run,At.
destruct(Ya4 _ _ _ _ Run)as(s3&St&Col).
assert(ES:eval s1 saved_slot=Some(ValWord(n2w i))).
{ destruct(eval s1 saved_slot)as[sv|]eqn:E0.
- unfold saved_slot,increment in E0;destruct(Y1h s1 YbJ top 32 sv Tp E0)as(w& -> &W);rewrite M32 in W;injection W as ->;reflexivity.
- exfalso;assert(EA:eval s1 Yb9P=None).
{ unfold Yb9P;cbn[eval extra.OPT_MMAP];rewrite Fn,E0;reflexivity. }
unfold Yb9Q in St;rewrite evaluate_eqn in St;cbn[evaluate_body]in St;rewrite EA in St;discriminate St. }
pose proof(Ydnf s1(strlit "fnode")saved_slot n i Fn ES)as A0.
destruct(YbH s1 s3 Yb9P(Var Local(strlit "res"))(slot_address n i)res A0 Rs St)as(_&Cell&Away).
destruct(Ybj _ _ _ _ St)as(Loc&Gl).
destruct(evaluate_invariants _ _ _ _ St)as(D3&_&B3&_).
assert(MemT:forall a,memory s3 a=if decide(a=slot_address n i)then panSem.Word res else memory s1 a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Ydl]in NF.
assert(Os:w2n(slot_address n i)=w2n n+(32+i*8))by(unfold slot_address;apply Yq;lia).
assert(Chg:forall a,memory s3 a<>memory s1 a ->YvT live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[|contradiction].
exists n;split;[exact In|rewrite Kn,Os;cbn[Ydl];lia]. }
assert(Step1:YdqN s1 s3 h hp out sec live kinds lo hp live kinds).
{ split;[|split;[|split;[lia|split;[intros q Q;now left|split;[intros q Q;auto|split;[|split;[|split;[exact D3|split;[exact B3|exact Lim]]]]]]]]].
- apply(Ydlz s1 s3 h hp out sec live kinds Pool Gl).
+exact(Ydlu h hp kinds live n i res(memory s1)(memory s3)Blocks In Kn I Lr Ne Mem MemT).
+apply Away;unfold slot_address;intro E0;apply(Ydln h hp n kinds live(32+i*8)Blocks In(Ap n In)Room);[rewrite Kn;cbn[Ydl];lia|exact E0].
- apply(YdmK s1 s3 hp n lo live kinds[32+i*8]Blocks In);[|exact D3|exact B3| |exact Paths].
+intros o[<-|[]];rewrite Kn;split;[cbn[Ydl];lia|intros[E0|E0];discriminate E0].
+intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
- intros k0 l0 S0;exact(YdmA s1 s3(w2n hp)lo live kinds k0 l0 HpL D3 B3(fun a X=>or_introl(Chg a X))S0).
- constructor;[intros a A;apply Away;intro E0;subst a;lia|].
intros a _ Clear;destruct(decide(memory s3 a=memory s1 a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg a No)))]. }
pose proof Step1 as(P3&Q3&_).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ St))as AtC.
unfold Yb9S in Col,AtC.
destruct(Yq6 _ _ _ _ _ Col)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s3))).
{ eapply reached_child;[exact AtC|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact Col]]]. }
assert(Fn3:Ya s3(strlit "fnode")n)by(unfold Ya;rewrite Loc;exact Fn).
cbn[extra.OPT_MMAP eval named]in Args;rewrite Fn3 in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(C3:code s3=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
unfold lookup_code in Look;rewrite C3,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(H1:Ya callee(strlit "node")n).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(Ydqu start callee z h hp out sec live kinds lo n v M B Visit P3 Q3 Lo In Kn H1 Lim Call)
as(r& -> & (hp' &more&ks&Step2&Lc) &Rr).
exists r,hp',more,ks;split;[exact(YdqP s1 s3 _ h hp out sec live kinds lo hp live kinds hp' more ks Step1 Step2)|].
split;[exact Lc|split;[exact Rr|split;[apply YaS|]]].
intros k w X W;apply Yat;[congruence|unfold Ya in*;cbn[set_locals locals];rewrite Loc;exact W].
Qed.
Lemma Ydr1 {F}(s:state 64 F)k w:Ya s k w ->
eval s(Cmp asm.NotEqual(Var Local k)(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1)).
Proof. intros H;cbn[eval];rewrite H;cbn;destruct(bool_decide(w=n2w 0));reflexivity. Qed.
 
Theorem Ydr2 {F}(start s t:state 64 F)h hp out sec live kinds lo hp0 top fs res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YpY s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->w2n hp0<=w2n hp ->w2n hp<=w2n Yz ->
Ya s YbJ top ->Ya s(strlit "res")res ->dl_stack(memory s)top fs ->top<>n2w 0 ->dl_ok s hp hp0 live kinds lo fs ->
YgC live res ->Ydqv fs res ->
evaluate(YpY,s)=(None,t) ->
exists hp' more ks top' fs' res',YdqN s t h hp out sec live kinds lo hp' more ks/\Ya t YbJ top' /\Ya t(strlit "res")res' /\
dl_stack(memory t)top' fs' /\dl_ok t hp' hp0 more ks lo fs' /\YgC more res' /\Ydqv fs' res' /\(length fs'<length fs)%nat/\
(forall k w,k<>YbJ ->k<>strlit "res" ->k<>strlit "fnode" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool Paths Lo H0 Lim Tp Rs St Nz Ok Lr Tr Run.
destruct fs as[|(n,f)rest];[cbn in St;contradiction|].
destruct St as(_&SLo&SHi&N8&Fr&prev&Pv&Rest).
destruct Ok as(In&Nn&NLo&Fk&Adj&OkR).
cbn in Tr.
assert(HLs:w2n Yz=scratchStart)by(vm_compute;reflexivity).
rewrite Yb8L in Run,At.
destruct(YdU _ _ _ _ _ _ Run)as(vf&u&Ef&Body& ->).
unfold Yb8K,increment in Ef;destruct(Y1h s YbJ top 8 vf Tp Ef)as(w8& -> &W8);rewrite N8 in W8;injection W8 as<-.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ef eq_refl))as At1.
set(s1:=set_var(strlit "fnode")(ValWord n)s)in*.
assert(W1:forall k0 w0,k0<>strlit "fnode" ->Ya s k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Fn1:Ya s1(strlit "fnode")n)by apply YaS.
assert(Tp1:Ya s1 YbJ top)by(apply W1;[discriminate|exact Tp]).
assert(Rs1:Ya s1(strlit "res")res)by(apply W1;[discriminate|exact Rs]).
destruct(Ya4 _ _ _ _ Body)as(s2&Fin&Pop).
pose proof(reached_child _ _ _ _ _ _ At1(seq_left_run _ _ _))as AtF.
rewrite unwind_branches in Fin,AtF.
destruct(eval s1 Yb9W)as[[[gw]| |]|]eqn:G;
try(rewrite(evaluate_eqn(If _ _ _))in Fin;cbn[evaluate_body]in Fin;rewrite G in Fin;discriminate Fin).
destruct(Ydqy s1 _ _ _ G)as(v16&E16& ->).
destruct(Y1h s1 YbJ top 16(ValWord v16)Tp1 E16)as(w16&Ew&W16);injection Ew as<-.
 
assert(Post:exists r hp' more ks,YdqN s1 s2 h hp out sec live kinds lo hp' more ks/\YgC more r/\(r=n2w 0 \/r=n \/w2n hp<=w2n r) /\
Ya s2(strlit "res")r/\(forall k w,k<>strlit "res" ->Ya s1 k w ->Ya s2 k w)).
{ destruct f as[seg sl|i].
- destruct Fr as(T16&T24&T32);change(memory s1)with(memory s)in W16;rewrite T16 in W16;injection W16 as<-.
destruct Fk as(Ke&Ks).
assert(G1:eval s1 Yb9W=Some(ValWord(n2w 1)))by(rewrite G;vm_compute;reflexivity).
rewrite YrY in Fin by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ s1 _ G1))as AtE;cbn in AtE.
exact(Ydqz start s1 s2 h hp out sec live kinds lo top n seg sl res M B AtE Pool Paths Lo Lim In Ke Ks Lr Tr Fn1 Tp1 Rs1 T24 T32 Fin).
- destruct Fr as(T16&T32&I);change(memory s1)with(memory s)in W16;rewrite T16 in W16;injection W16 as<-.
assert(G0:eval s1 Yb9W=Some(ValWord(n2w 0)))by(rewrite G;vm_compute;reflexivity).
rewrite YnV in Fin by exact G0.
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ s1 _ G0))as AtBr;cbn in AtBr.
destruct(Ydr0 start s1 s2 h hp out sec live kinds lo top n i res M B AtBr Pool Paths Lo Lim In Fk I Lr Tr Fn1 Tp1 Rs1 T32 Fin)
as(r&hp' &more&ks&Step&Lc&Rr&R2&K2).
exists r,hp',more,ks;split;[exact Step|split;[exact Lc|split;[destruct Rr as[E|E];[right;left;exact E|right;right;exact E]|split;[exact R2|exact K2]]]]. }
destruct Post as(r&hp' &more&ks&Step&Lc&Rr&R2&K2).
pose proof Step as(P2&Q2&G' &_&Same&_&Above&_&_&Lim').
 
assert(Tp2:Ya s2 YbJ top)by(apply K2;[discriminate|exact Tp1]).
unfold Yb8J in Pop.
destruct(QaFn.assigned_value _ _ _ _ Pop)as(vp&Ep& ->).
unfold increment in Ep;destruct(Y1h s2 YbJ top 0 vp Tp2 Ep)as(w0& -> &W0).
rewrite(proj1 WORD_ADD_0)in W0.
assert(Keep:forall a,scratchStart<=w2n a ->memory s2 a=memory s a)by(intros a A;rewrite(deletion_above Above a)by lia;reflexivity).
rewrite Keep in W0 by lia;rewrite Pv in W0;injection W0 as<-.
exists hp',more,ks,prev,rest,r.
split;[exact Step|].
split;[apply YcJ;[discriminate|apply YaS]|].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|exact R2]]|].
split;[exact(Ydqw(memory s)(memory s2)prev rest Keep Rest)|].
split.
{ pose proof(Ydqx s s1 h hp out sec live kinds lo hp live kinds hp0 rest(YdqR s s1 h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)OkR)as O1.
pose proof(Ydqx s1 s2 h hp out sec live kinds lo hp' more ks hp0 rest Step O1)as O2.
exact(Ydqx s2(YcQ s(set_var YbJ(ValWord prev)s2)(strlit "fnode"))h hp' out sec more ks lo hp' more ks hp0 rest
(YdqR s2 _ h hp' out sec more ks lo eq_refl eq_refl eq_refl eq_refl P2 Q2 Lim')O2). }
split;[exact Lc|split;[|split;[cbn;lia|]]].
- destruct rest as[|(n',f')rest'];[exact Logic.I|cbn].
destruct OkR as(_&Nn' &Lo' &_).
intro E0;subst r;destruct Rr as[Z|[Z|Z]];[exact(Nn' Z)|exact(Adj Z)|lia].
- intros k w X1 X2 X3 W;apply YcJ;[congruence|apply Yat;[congruence|apply K2;[exact X2|apply W1;[exact X3|exact W]]]].
Qed.
 
Theorem Ydr3 {F}(start:state 64 F)h out sec lo hp0:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds top fs res,reached QG.entry_call start(While Ykk YpY)s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->w2n hp0<=w2n hp ->w2n hp<=w2n Yz ->
Ya s YbJ top ->Ya s(strlit "res")res ->dl_stack(memory s)top fs ->dl_ok s hp hp0 live kinds lo fs ->
YgC live res ->Ydqv fs res ->
evaluate(While Ykk YpY,s)=(None,t) ->
exists hp' more ks r,YdqN s t h hp out sec live kinds lo hp' more ks/\Ya t(strlit "res")r/\YgC more r/\
(forall k w,k<>YbJ ->k<>strlit "res" ->k<>strlit "fnode" ->Ya s k w ->Ya t k w).
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds top fs res At Pool Paths Lo H0 Lim Tp Rs St Ok Lr Tr E.
pose proof(Ydr1 s _ _ Tp)as G.
destruct(bool_decide(top=n2w 0))eqn:Z.
-  
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;change(eval s Ykk)with(eval s(Cmp asm.NotEqual(Var Local YbJ)(panLang.Const(n2w 0))))in E.
rewrite G in E;injection E as<-.
exists hp,live,kinds,res;split;[exact(YdqR s s h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[exact Rs|split;[exact Lr|intros k w _ _ _ W;exact W]].
- assert(Nz:top<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(G1:eval s Ykk=Some(ValWord(n2w 1)))by exact G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G1 in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(YpY,dec_clock s))as[[o|]u]eqn:Row.
+assert(Q:ordinary_with_bytes YpY=true)by(vm_compute;reflexivity).
pose proof(YfQ YpY Q _ _ _ Row)as Qo;destruct o;try contradiction;discriminate E.
+assert(Site:reached QG.entry_call start YpY(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G1|discriminate|exact C]]).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(Ydr2 start(dec_clock s)u h hp out sec live kinds lo hp0 top fs res M B Site Pool Paths Lo H0 Lim Tp Rs St Nz
(Ydqx s(dec_clock s)h hp out sec live kinds lo hp live kinds hp0 fs(YdqR s(dec_clock s)h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)Ok)Lr Tr Row)
as(hp1&m1&k1&top1&fs1&res1&Step1&Tp1&Rs1&St1&Ok1&Lr1&Tr1&_&K1).
pose proof Step1 as(P1&Q1&G1' &_&_&_&_&_&_&Lim1).
assert(Next:reached QG.entry_call start(While Ykk YpY)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G1|discriminate|exact C|exact Row|auto]]).
destruct(IH(clock u)ltac:(lia)u eq_refl t hp1 m1 k1 top1 fs1 res1 Next P1 Q1 ltac:(lia)ltac:(lia)Lim1 Tp1 Rs1 St1 Ok1 Lr1 Tr1 E)
as(hp2&m2&k2&r&Step2&R2&L2&K2).
exists hp2,m2,k2,r;split;[exact(YdqP s u t h hp out sec live kinds lo hp1 m1 k1 hp2 m2 k2 Step1 Step2)|].
split;[exact R2|split;[exact L2|intros k w X1 X2 X3 W;exact(K2 k w X1 X2 X3(K1 k w X1 X2 X3 W))]].
Qed.
End Qamk.

Module Qaml.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa0 Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp.
Import SourceSemantics.
Import Qam3 QaFm Qd9 Qa6I Qa0 QaD Qbf QaSf Qds Qam4 Qamh Qami QamO Qo9 QaG Qcv Qaw QZ QaZ QE2 QcK Qay QaK QU Qamj QQx Qbc Qam0 QaP QalQ Qa7R QHv Qa7W Qk9 Qfu QPA Qk7 Qamk Qfw QFI Qi0 QtH Qa6.

Definition Ydr4:prog 64:=Seq(Assign Local YbJ(lv "fr"))(Seq(Assign Local(strlit "node")(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 48)])))
(Seq(Assign Local(strlit "level")(Op asm.Add[lv "level";lv "sl"]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))).
Definition Ydr5:prog 64:=Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 0)])(lv "top"))
(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 8)])(lv "node"))(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 16)])(panLang.Const(n2w 2)))
(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 24)])(lv "seg"))(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 32)])(lv "sl"))Ydr4)))).
Lemma Ydr6:Yb8M(strlit "fr")=Ydr5.
Proof. vm_compute;reflexivity. Qed.
Definition Ydr7:prog 64:=Seq(Assign Local YbJ(lv "fr2"))(Seq(Assign Local(strlit "node")(panLang.Load One(slot_expr(strlit "node")(lv "idx"))))
(Seq(Assign Local(strlit "level")(Op asm.Add[lv "level";panLang.Const(n2w 1)]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))).
Definition Ydr8:prog 64:=Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 0)])(lv "top"))
(Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 8)])(lv "node"))(Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 16)])(panLang.Const(n2w 3)))
(Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 32)])(lv "idx"))Ydr7))).
Lemma Ydr9:Yb8M(strlit "fr2")=Ydr8.
Proof. vm_compute;reflexivity. Qed.
Import Qim.
 
Theorem YdrA {F}(s t:state 64 F)sp fp qs node seg sl level:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
0<w2n fp<=w2n sp ->Ya s YbJ(YEi qs) ->deletion_stack(memory s)(w2n sp)qs ->
Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "level")level ->
w2n node+56<=w2n fp ->
evaluate(YsQ true,s)=(None,t) ->
exists q child,Ya t YbJ q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\w2n fp<=w2n q/\w2n q+40<=w2n sp/\
deletion_stack(memory t)(w2n q)(q::qs) /\
(forall a,(forall o,o<40 ->a<>(q+n2w o)%w) ->memory t a=memory s a) /\
memory t(q+n2w 8)%w=panSem.Word node/\memory t(q+n2w 16)%w=panSem.Word(n2w 2) /\memory t(q+n2w 24)%w=panSem.Word seg/\memory t(q+n2w 32)%w=panSem.Word sl/\
memory s(node+n2w 48)%w=panSem.Word child/\Ya t(strlit "node")child/\Ya t(strlit "level")(level+sl)%w/\Ya t(strlit "go")(n2w 1) /\
(forall k w,k<>YbJ ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->Ya s k w ->Ya t k w) /\
memaddrs t=memaddrs s/\be t=be s.
Proof.
intros C Sp Fp Range Top Stack Nd Sg Sl Lv Below E.
destruct(Yb8a true s t sp fp qs C Sp Fp Range Top Stack
(conj(ex_intro _ node Nd)(ex_intro _ seg(ex_intro _ sl(conj Sg Sl))))E)as(q&Tq&Gt&Fq&Room&DS&High).
destruct(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_).
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YyT(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room' & -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
set(q':=Yp4(n2w 40)sp)in*.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fr:Ya entry(strlit "fr")q')by(unfold entry;cbn[Y7W];apply YaS).
assert(We:forall k w,k<>strlit "fr" ->Ya s k w ->Ya entry k w)by(intros k w X W;unfold entry;apply Yat;[cbn[Y7W];congruence|exact W]).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
assert(Rq:w2n q'+40<=w2n sp).
{ specialize(Room'(proj2 Range));change(w2n q'+40<=w2n sp)in Room';exact Room'. }
pose proof(w2n_lt sp)as SpL.
assert(Off:forall o,o<40 ->w2n(q'+n2w o)%w=w2n q'+o)by(intros o O;apply Yq;lia).
assert(Nq:forall o r,o<40 ->r<40 ->o<>r ->(q'+n2w o)%w<>(q'+n2w r)%w)
by(intros o r O R Dq E0;apply(f_equal w2n)in E0;rewrite !Off in E0 by assumption;lia).
cbn[Y7W]in Fill;rewrite Ydr6 in Fill;unfold Ydr5 in Fill.
destruct(Ya4 _ _ _ _ Fill)as(m1&S1&F1).
destruct(Ya4 _ _ _ _ F1)as(m2&S2&F2).
destruct(Ya4 _ _ _ _ F2)as(m3&S3&F3).
destruct(Ya4 _ _ _ _ F3)as(m4&S4&F4).
destruct(Ya4 _ _ _ _ F4)as(m5&S5&Tl).
destruct(Ybj _ _ _ _ S1)as(L1&G1).
destruct(Ybj _ _ _ _ S2)as(L2&G2).
destruct(Ybj _ _ _ _ S3)as(L3&G3).
destruct(Ybj _ _ _ _ S4)as(L4&G4).
destruct(Ybj _ _ _ _ S5)as(L5&G5).
assert(H1:forall k w,Ya entry k w ->Ya m1 k w)by(intros k w X;unfold Ya in*;rewrite L1;exact X).
assert(H2:forall k w,Ya entry k w ->Ya m2 k w)by(intros k w X;unfold Ya in*;rewrite L2,L1;exact X).
assert(H3:forall k w,Ya entry k w ->Ya m3 k w)by(intros k w X;unfold Ya in*;rewrite L3,L2,L1;exact X).
assert(H4:forall k w,Ya entry k w ->Ya m4 k w)by(intros k w X;unfold Ya in*;rewrite L4,L3,L2,L1;exact X).
assert(H5:forall k w,Ya entry k w ->Ya m5 k w)by(intros k w X;unfold Ya in*;rewrite L5,L4,L3,L2,L1;exact X).
assert(Te:Ya entry YbJ(YEi qs))by(apply We;[discriminate|exact Top]).
assert(Ne:Ya entry(strlit "node")node)by(apply We;[discriminate|exact Nd]).
assert(Se:Ya entry(strlit "seg")seg)by(apply We;[discriminate|exact Sg]).
assert(Le:Ya entry(strlit "sl")sl)by(apply We;[discriminate|exact Sl]).
assert(Ve:Ya entry(strlit "level")level)by(apply We;[discriminate|exact Lv]).
destruct(YbH entry m1 _(lv "top")(q'+n2w 0)%w(YEi qs)(Ybd _ _ _(n2w 0)Fr)Te S1)as(_&C1&W1).
destruct(YbH m1 m2 _(lv "node")(q'+n2w 8)%w node(Ybd _ _ _(n2w 8)(H1 _ _ Fr))(H1 _ _ Ne)S2)as(_&C2&W2).
destruct(YbH m2 m3 _(panLang.Const(n2w 2))(q'+n2w 16)%w(n2w 2)(Ybd _ _ _(n2w 16)(H2 _ _ Fr))eq_refl S3)as(_&C3&W3).
destruct(YbH m3 m4 _(lv "seg")(q'+n2w 24)%w seg(Ybd _ _ _(n2w 24)(H3 _ _ Fr))(H3 _ _ Se)S4)as(_&C4&W4).
destruct(YbH m4 m5 _(lv "sl")(q'+n2w 32)%w sl(Ybd _ _ _(n2w 32)(H4 _ _ Fr))(H4 _ _ Le)S5)as(_&C5&W5).
assert(Frame:forall a,(forall o,o<40 ->a<>(q'+n2w o)%w) ->memory m5 a=memory s a).
{ intros a X;rewrite W5,W4,W3,W2,W1 by(apply X;lia);change(memory z a=memory s a);rewrite Mem;reflexivity. }
destruct(evaluate_invariants _ _ _ _ S1)as(D1&_&B1&_).
unfold Ydr4 in Tl.
destruct(Ya4 _ _ _ _ Tl)as(m6&T1&Tl2).
rewrite(YN4 _ _ _ _ _(H5 _ _ Fr)T1)in Tl2.
destruct(Ya4 _ _ _ _ Tl2)as(m7&T2&Tl3).
destruct(QaFn.assigned_value _ _ _ _ T2)as(v7&E7& ->).
assert(N6:Ya(set_var YbJ(ValWord q')m5)(strlit "node")node)by(apply Yat;[discriminate|exact(H5 _ _ Ne)]).
destruct(Y1h _(strlit "node")node 48 v7 N6 E7)as(child& -> &M48).
assert(K48:memory s(node+n2w 48)%w=panSem.Word child).
{ change(memory m5(node+n2w 48)%w=panSem.Word child)in M48;rewrite Frame in M48;[exact M48|].
pose proof(w2n_lt fp);intros o O E0;apply(f_equal w2n)in E0;rewrite Off in E0 by exact O;rewrite Yq in E0 by lia;lia. }
destruct(Ya4 _ _ _ _ Tl3)as(m8&T3&T4).
destruct(QaFn.assigned_value _ _ _ _ T3)as(v8&E8& ->).
assert(V7:Ya(set_var(strlit "node")(ValWord child)(set_var YbJ(ValWord q')m5))(strlit "level")level)
by(apply Yat;[discriminate|apply Yat;[discriminate|exact(H5 _ _ Ve)]]).
destruct(YdqS _ _ _ _ _ V7 E8)as(wsl&Esl& ->).
assert(Sl7:Ya(set_var(strlit "node")(ValWord child)(set_var YbJ(ValWord q')m5))(strlit "sl")sl)
by(apply Yat;[discriminate|apply Yat;[discriminate|exact(H5 _ _ Le)]]).
unfold Ya in Sl7;cbn[eval lv]in Esl;rewrite Sl7 in Esl;injection Esl as<-.
destruct(QaFn.assigned_value _ _ _ _ T4)as(v9&E9& ->);cbn in E9;injection E9 as<-.
assert(Qe:q=q').
{ lazymatch type of Tq with Ya ?st _ _=>assert(Tq':Ya st YbJ q')end.
{ apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]]. }
unfold Ya in Tq,Tq';rewrite Tq' in Tq;injection Tq as ->;reflexivity. }
subst q.
exists q',child;split;[exact Tq|split;[exact Gt|split;[exact Fq|split;[exact Room|split;[exact DS|]]]]].
split;[intros a X;change(memory m5 a=memory s a);exact(Frame a X)|].
split;[change(memory m5(q'+n2w 8)%w=panSem.Word node);rewrite W5,W4,W3 by(apply Nq;lia);exact C2|].
split;[change(memory m5(q'+n2w 16)%w=panSem.Word(n2w 2));rewrite W5,W4 by(apply Nq;lia);exact C3|].
split;[change(memory m5(q'+n2w 24)%w=panSem.Word seg);rewrite W5 by(apply Nq;lia);exact C4|].
split;[exact C5|split;[exact K48|]].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]|].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|].
split;[apply YcJ;[discriminate|apply YaS]|].
split;[|split;[exact Dt|exact Bt]].
intros k w X1 X2 X3 X4 W.
destruct(decide(k=strlit "fr"))as[->|Xf].
- unfold Ya in*;cbn[YcQ set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[_|Nn];[exact W|contradiction].
- apply YcJ;[cbn[Y7W];congruence|].
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|]]]].
exact(H5 _ _(We k w Xf W)).
Qed.
 
Theorem YdrB {F}(s t:state 64 F)sp fp qs node i level:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
0<w2n fp<=w2n sp ->Ya s YbJ(YEi qs) ->deletion_stack(memory s)(w2n sp)qs ->
Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w i) ->i<16 ->Ya s(strlit "level")level ->
w2n node+176<=w2n fp ->
evaluate(YsQ false,s)=(None,t) ->
exists q child,Ya t YbJ q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\w2n fp<=w2n q/\w2n q+40<=w2n sp/\
deletion_stack(memory t)(w2n q)(q::qs) /\
(forall a,(forall o,o<40 ->a<>(q+n2w o)%w) ->memory t a=memory s a) /\
memory t(q+n2w 8)%w=panSem.Word node/\memory t(q+n2w 16)%w=panSem.Word(n2w 3) /\memory t(q+n2w 32)%w=panSem.Word(n2w i) /\
memory s(slot_address node i)=panSem.Word child/\Ya t(strlit "node")child/\Ya t(strlit "level")(level+n2w 1)%w/\Ya t(strlit "go")(n2w 1) /\
(forall k w,k<>YbJ ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->Ya s k w ->Ya t k w) /\
memaddrs t=memaddrs s/\be t=be s.
Proof.
intros C Sp Fp Range Top Stack Nd Ix I Lv Below E.
destruct(Yb8a false s t sp fp qs C Sp Fp Range Top Stack
(conj(ex_intro _ node Nd)(ex_intro _(n2w i)Ix))E)as(q&Tq&Gt&Fq&Room&DS&High).
destruct(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_).
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YyT(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room' & -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
set(q':=Yp4(n2w 40)sp)in*.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fr:Ya entry(strlit "fr2")q')by(unfold entry;cbn[Y7W];apply YaS).
assert(We:forall k w,k<>strlit "fr2" ->Ya s k w ->Ya entry k w)by(intros k w X W;unfold entry;apply Yat;[cbn[Y7W];congruence|exact W]).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
assert(Rq:w2n q'+40<=w2n sp).
{ specialize(Room'(proj2 Range));change(w2n q'+40<=w2n sp)in Room';exact Room'. }
pose proof(w2n_lt sp)as SpL.
assert(Off:forall o,o<40 ->w2n(q'+n2w o)%w=w2n q'+o)by(intros o O;apply Yq;lia).
assert(Nq:forall o r,o<40 ->r<40 ->o<>r ->(q'+n2w o)%w<>(q'+n2w r)%w)
by(intros o r O R Dq E0;apply(f_equal w2n)in E0;rewrite !Off in E0 by assumption;lia).
cbn[Y7W]in Fill;rewrite Ydr9 in Fill;unfold Ydr8 in Fill.
destruct(Ya4 _ _ _ _ Fill)as(m1&S1&F1).
destruct(Ya4 _ _ _ _ F1)as(m2&S2&F2).
destruct(Ya4 _ _ _ _ F2)as(m3&S3&F3).
destruct(Ya4 _ _ _ _ F3)as(m4&S4&Tl).
destruct(Ybj _ _ _ _ S1)as(L1&G1).
destruct(Ybj _ _ _ _ S2)as(L2&G2).
destruct(Ybj _ _ _ _ S3)as(L3&G3).
destruct(Ybj _ _ _ _ S4)as(L4&G4).
assert(H1:forall k w,Ya entry k w ->Ya m1 k w)by(intros k w X;unfold Ya in*;rewrite L1;exact X).
assert(H2:forall k w,Ya entry k w ->Ya m2 k w)by(intros k w X;unfold Ya in*;rewrite L2,L1;exact X).
assert(H3:forall k w,Ya entry k w ->Ya m3 k w)by(intros k w X;unfold Ya in*;rewrite L3,L2,L1;exact X).
assert(H4:forall k w,Ya entry k w ->Ya m4 k w)by(intros k w X;unfold Ya in*;rewrite L4,L3,L2,L1;exact X).
assert(Te:Ya entry YbJ(YEi qs))by(apply We;[discriminate|exact Top]).
assert(Ne:Ya entry(strlit "node")node)by(apply We;[discriminate|exact Nd]).
assert(Ie:Ya entry(strlit "idx")(n2w i))by(apply We;[discriminate|exact Ix]).
assert(Ve:Ya entry(strlit "level")level)by(apply We;[discriminate|exact Lv]).
destruct(YbH entry m1 _(lv "top")(q'+n2w 0)%w(YEi qs)(Ybd _ _ _(n2w 0)Fr)Te S1)as(_&C1&W1).
destruct(YbH m1 m2 _(lv "node")(q'+n2w 8)%w node(Ybd _ _ _(n2w 8)(H1 _ _ Fr))(H1 _ _ Ne)S2)as(_&C2&W2).
destruct(YbH m2 m3 _(panLang.Const(n2w 3))(q'+n2w 16)%w(n2w 3)(Ybd _ _ _(n2w 16)(H2 _ _ Fr))eq_refl S3)as(_&C3&W3).
destruct(YbH m3 m4 _(lv "idx")(q'+n2w 32)%w(n2w i)(Ybd _ _ _(n2w 32)(H3 _ _ Fr))(H3 _ _ Ie)S4)as(_&C4&W4).
assert(Frame:forall a,(forall o,o<40 ->a<>(q'+n2w o)%w) ->memory m4 a=memory s a).
{ intros a X;rewrite W4,W3,W2,W1 by(apply X;lia);change(memory z a=memory s a);rewrite Mem;reflexivity. }
unfold Ydr7 in Tl.
destruct(Ya4 _ _ _ _ Tl)as(m6&T1&Tl2).
rewrite(YN4 _ _ _ _ _(H4 _ _ Fr)T1)in Tl2.
destruct(Ya4 _ _ _ _ Tl2)as(m7&T2&Tl3).
destruct(QaFn.assigned_value _ _ _ _ T2)as(v7&E7& ->).
assert(N6:Ya(set_var YbJ(ValWord q')m4)(strlit "node")node)by(apply Yat;[discriminate|exact(H4 _ _ Ne)]).
assert(I6:Ya(set_var YbJ(ValWord q')m4)(strlit "idx")(n2w i))by(apply Yat;[discriminate|exact(H4 _ _ Ie)]).
pose proof(Ydnf _(strlit "node")(lv "idx")node i N6 I6)as A7.
destruct(YXB _ _ _ v7 A7 E7)as(child& -> &M7).
assert(K7:memory s(slot_address node i)=panSem.Word child).
{ change(memory m4(slot_address node i)=panSem.Word child)in M7;rewrite Frame in M7;[exact M7|].
pose proof(w2n_lt fp);intros o O E0;apply(f_equal w2n)in E0;rewrite Off in E0 by exact O;unfold slot_address in E0;rewrite Yq in E0 by lia;lia. }
destruct(Ya4 _ _ _ _ Tl3)as(m8&T3&T4).
destruct(QaFn.assigned_value _ _ _ _ T3)as(v8&E8& ->).
assert(V7:Ya(set_var(strlit "node")(ValWord child)(set_var YbJ(ValWord q')m4))(strlit "level")level)
by(apply Yat;[discriminate|apply Yat;[discriminate|exact(H4 _ _ Ve)]]).
destruct(YdqS _ _ _ _ _ V7 E8)as(w1&E1& ->);cbn in E1;injection E1 as<-.
destruct(QaFn.assigned_value _ _ _ _ T4)as(v9&E9& ->);cbn in E9;injection E9 as<-.
assert(Qe:q=q').
{ lazymatch type of Tq with Ya ?st _ _=>assert(Tq':Ya st YbJ q')end.
{ apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]]. }
unfold Ya in Tq,Tq';rewrite Tq' in Tq;injection Tq as ->;reflexivity. }
subst q.
exists q',child;split;[exact Tq|split;[exact Gt|split;[exact Fq|split;[exact Room|split;[exact DS|]]]]].
split;[intros a X;change(memory m4 a=memory s a);exact(Frame a X)|].
split;[change(memory m4(q'+n2w 8)%w=panSem.Word node);rewrite W4,W3 by(apply Nq;lia);exact C2|].
split;[change(memory m4(q'+n2w 16)%w=panSem.Word(n2w 3));rewrite W4 by(apply Nq;lia);exact C3|].
split;[exact C4|split;[exact K7|]].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]|].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|].
split;[apply YcJ;[discriminate|apply YaS]|].
split;[|split;[exact Dt|exact Bt]].
intros k w X1 X2 X3 X4 W.
destruct(decide(k=strlit "fr2"))as[->|Xf].
- unfold Ya in*;cbn[YcQ set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[_|Nn];[exact W|contradiction].
- apply YcJ;[cbn[Y7W];congruence|].
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|]]]].
exact(H4 _ _(We k w Xf W)).
Qed.
Import QDb QalS Qal4.
Lemma YdrC hp h kinds(live:word 64->Prop):YzI hp h kinds live(n2w 0)(n2w 0).
Proof. split;[split;[change(w2n(@n2w 64 0))with 0;change heapEnd with 33806089704;lia|intro X;vm_compute in X;discriminate X]|intro X;vm_compute in X;discriminate X]. Qed.
 
Lemma YdrD {F}(s t:state 64 F)h hp out sec live kinds lo node:
code s=Yi ->Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->live node ->
Ya s(strlit "node")node ->evaluate(YXq,s)=(None,t) ->
Ymg t h hp out sec live kinds/\YgE t(w2n hp)lo live kinds/\locals t=locals s/\
memaddrs t=memaddrs s/\be t=be s/\(forall a,memory t a<>memory s a ->YvT live kinds a) /\
(forall k l,Yp9 s(w2n hp)lo live kinds k l ->Yp9 t(w2n hp)lo live kinds k l).
Proof.
intros C Pool Paths In N Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL;pose proof(proj1 Blocks node In)as NF;pose proof(YoT(kinds node)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
destruct(Ybi3 s t node C N Run)as(G&W).
assert(Loc:locals t=locals s).
{ destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&u&_&_&_&_& ->);reflexivity. }
assert(St:Ydll t h(n2w 0)(n2w 0)hp out sec live kinds).
{ apply(Ydlo s t h(n2w 0)(n2w 0)hp out sec live kinds node C);
[apply(proj2(Ydlv _ _ _ _ _ _ _ _ _));exact(conj Pool(YdrC hp h kinds live))|exact In|exact N|exact Run]. }
destruct(proj1(Ydlv _ _ _ _ _ _ _ _ _)St)as(Pt&_).
assert(Wo:forall a,memory t a<>memory s a ->exists o,List.In o[8;16;24] /\a=(node+n2w o)%w).
{ intros a Ch;rewrite W in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Ex:forall a,memory t a<>memory s a ->YvT live kinds a).
{ intros a Ch;destruct(Wo a Ch)as(o&Io& ->);exists node;split;[exact In|].
destruct Io as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
split;[exact Pt|split;[|split;[exact Loc|split;[exact D|split;[exact Be|split;[exact Ex|]]]]]].
- apply(YdmK s t hp node lo live kinds[8;16;24]Blocks In);[|exact D|exact Be|exact Wo|exact Paths].
intros o Io;split;[destruct Io as[<-|[<-|[<-|[]]]];lia|intros _;destruct Io as[<-|[<-|[<-|[]]]];split;discriminate].
- intros k l K;exact(YdmA s t _ _ _ _ _ _ HpL D Be(fun a X=>or_introl(Ex a X))K).
Qed.
 
Lemma YdrE(m m':Yyy)low qs top fs:deletion_stack m low qs ->top=YEi qs ->length qs=length fs ->
dl_stack m top fs ->(forall a,low<=w2n a ->m' a=m a) ->dl_stack m' top fs.
Proof.
revert low top fs;induction qs as[|q qs IH];intros low top fs DS Tp Ln S Keep;destruct fs as[|(n,f)rest];try discriminate Ln;[exact S|].
cbn in Tp;subst top;destruct DS as(Lo&Nz&Lk&DR).
destruct S as(_&SLo&Hi&N8&Fr&prev&Pv&R).
rewrite Lk in Pv;injection Pv as<-.
assert(Off:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall o,o<40 ->m'(q+n2w o)%w=m(q+n2w o)%w)by(intros o O;apply Keep;rewrite Off by exact O;lia).
split;[exact Nz|split;[exact SLo|split;[exact Hi|split;[rewrite K by lia;exact N8|split]]]].
- destruct f;rewrite !K by lia;exact Fr.
- exists(YEi qs);split;[rewrite Keep by lia;exact Lk|].
exact(IH(w2n q+40)(YEi qs)rest DR eq_refl ltac:(cbn in Ln;congruence)R(fun a A=>Keep a ltac:(lia))).
Qed.
Definition YdrF:prog 64:=Seq(Assign Local(strlit "res")(lv "node"))
(If(Cmp asm.Equal(ln "node" 40)(Op asm.Sub[lv "klen";lv "level"]))
(DecCall(strlit "eq")One(strlit "memeq")[ln "node" 32;Op asm.Add[lv "key";lv "level"];Op asm.Sub[lv "klen";lv "level"]]
(If(Cmp asm.NotEqual(lv "eq")(panLang.Const(n2w 0)))(Assign Local(strlit "res")(panLang.Const(n2w 0)))panLang.Skip))panLang.Skip).
Definition er_ext:prog 64:=Dec(strlit "seg")One(ln "node" 32)(Dec(strlit "sl")One(ln "node" 40)
(DecCall(strlit "pl")One(strlit "common_prefix_length")[lv "seg";lv "sl";Op asm.Add[lv "key";lv "level"];Op asm.Sub[lv "klen";lv "level"]]
(If(Cmp asm.Lower(lv "pl")(lv "sl"))(Assign Local(strlit "res")(lv "node"))(YsQ true)))).
Definition YdrG:prog 64:=If(Cmp asm.Equal(ln "node" 168)(panLang.Const(n2w 0)))(Assign Local(strlit "res")(lv "node"))
(Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 160)])(panLang.Const(n2w 0)))(Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 168)])(panLang.Const(n2w 0)))
(panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[lv "node"]))).
Definition YdrH:prog 64:=If(Cmp asm.Equal(lv "level")(lv "klen"))YdrG(Dec(strlit "idx")One(LoadByte(Op asm.Add[lv "key";lv "level"]))(YsQ false)).
Definition YdrI:prog 64:=Dec(strlit "k")One(ln "node" 0)(Seq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)
(Seq YXq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))YdrF(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))er_ext YdrH)))).
Definition YdrJ:prog 64:=If(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))(Assign Local(strlit "res")(panLang.Const(n2w 0)))YdrI.
Lemma YdrK:YaI3=YdrJ.
Proof. vm_compute;reflexivity. Qed.
Import Qqg QIj.
 
Lemma YdrL {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YdrF,s)=(None,t) ->
memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\
(exists r,Ya t(strlit "res")r/\(r=node \/r=n2w 0)) /\(forall k w,k<>strlit "res" ->k<>strlit "eq" ->Ya s k w ->Ya t k w).
Proof.
intros C Nd Run.
assert(Ro:Ylx YaEy YdrF=true)by(vm_compute;reflexivity).
pose proof(Yf5 YaEy(@YPg F)YdrF Ro s t None C Run)as Obs.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact D|split;[exact Be|]]]].
unfold YdrF in Run.
destruct(Ya4 _ _ _ _ Run)as(u&A1&R).
rewrite(YN4 _ _ _ _ _ Nd A1)in R.
set(u1:=set_var(strlit "res")(ValWord node)s)in*.
assert(Wu:forall k w,k<>strlit "res" ->Ya s k w ->Ya u1 k w)by(intros k w X W;unfold u1;apply Yat;[congruence|exact W]).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval u1(Cmp asm.Equal(ln "node" 40)(Op asm.Sub[lv "klen";lv "level"])))as[[[gw]| |]|]eqn:G;try discriminate R.
destruct(negb(bool_decide(gw=n2w 0))).
- destruct(Yhk _ _ _ _ _ _ _ R)as(vs&pc&ls&rt&val&z&u2&_&_&_&Fin& ->).
set(e1:=set_var(strlit "eq")val(set_locals(locals u1)z))in*.
assert(We:forall k w,k<>strlit "eq" ->Ya u1 k w ->Ya e1 k w)by(intros k w X W;unfold e1;apply Yat;[congruence|exact W]).
rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin.
destruct(eval e1(Cmp asm.NotEqual(lv "eq")(panLang.Const(n2w 0))))as[[[w2]| |]|]eqn:G2;try discriminate Fin.
destruct(negb(bool_decide(w2=n2w 0))).
+destruct(QaFn.assigned_value _ _ _ _ Fin)as(v0&E0& ->);cbn in E0;injection E0 as<-.
split;[exists(n2w 0);split;[apply YcJ;[discriminate|apply YaS]|now right]|].
intros k w X1 X2 W;apply YcJ;[congruence|apply Yat;[congruence|exact(We k w X2(Wu k w X1 W))]].
+rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin;injection Fin as<-.
split;[exists node;split;[apply YcJ;[discriminate|apply We;[discriminate|apply YaS]]|now left]|].
intros k w X1 X2 W;apply YcJ;[congruence|exact(We k w X2(Wu k w X1 W))].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as<-.
split;[exists node;split;[apply YaS|now left]|].
intros k w X1 X2 W;exact(Wu k w X1 W).
Qed.
 
Lemma YdrM {F}(s t:state 64 F)h hp out sec live kinds lo v:
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
globals t=globals s|+ (strlit "scratch_ptr",v) ->(forall a,memory t a<>memory s a ->w2n hp<=w2n a) ->
memaddrs t=memaddrs s ->be t=be s ->
Ymg t h hp out sec live kinds/\YgE t(w2n hp)lo live kinds/\
(forall k l,Yp9 s(w2n hp)lo live kinds k l ->Yp9 t(w2n hp)lo live kinds k l).
Proof.
intros Pool Paths G W D Be.
pose proof Pool as(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec).
pose proof(w2n_lt hp)as HpL.
assert(Old:forall a,w2n a<w2n hp ->memory t a=memory s a).
{ intros a A;destruct(decide(memory t a=memory s a))as[E|X];[exact E|pose proof(W a X);lia]. }
split;[|split].
- split;[unfold Yo in*;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact P]|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[exact R|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blocks|split;[exact Fl|split]]]]]].
+apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n&In&Lw&Up);pose proof(proj1 Blocks n In);apply Old;lia.
+rewrite Old;[exact Sec|rewrite Yq by lia;lia].
- apply(YdmB s t(w2n hp)lo live kinds HpL D Be);[intros a X;right;exact(W a X)| |exact Paths].
intros n In Pb;pose proof(proj1 Blocks n In);assert(R2:48<=Ydl(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Old;rewrite Yq by lia;lia.
- intros k l Kl;exact(YdmA s t _ _ _ _ _ _ HpL D Be(fun a X=>or_intror(W a X))Kl).
Qed.
Lemma YdrN {F}(s t:state 64 F)hp hp0 live kinds lo fs:
(forall k l,Yp9 s(w2n hp)lo live kinds k l ->Yp9 t(w2n hp)lo live kinds k l) ->
dl_ok s hp hp0 live kinds lo fs ->dl_ok t hp hp0 live kinds lo fs.
Proof.
intros K;induction fs as[|(n,f)rest IH];intros D;[exact Logic.I|].
destruct D as(In&Nz&Lo&Fk&Adj&R);split;[exact In|split;[exact Nz|split;[exact Lo|split;[|split;[exact Adj|exact(IH R)]]]]].
destruct f;[exact(conj(proj1 Fk)(K _ _(proj2 Fk)))|exact Fk].
Qed.
 
Definition YdrO {F}(s:state 64 F)(h hp out sec:word 64)live kinds lo(key klen level node top sp fp:word 64)fs qs:=
Ymg s h hp out sec live kinds/\YgE s(w2n hp)lo live kinds/\YQO lo<=w2n hp/\w2n hp<=w2n Yz/\
Yp9 s(w2n hp)lo live kinds key klen/\w2n level<=w2n klen/\
Ya s(strlit "key")key/\Ya s(strlit "klen")klen/\Ya s(strlit "level")level/\Ya s(strlit "node")node/\Ya s YbJ top/\
YgC live node/\dl_stack(memory s)top fs/\dl_ok s hp hp live kinds lo fs/\Ydqv fs node/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
0<w2n fp<=w2n sp/\scratchStart<=w2n fp/\w2n sp<=scratchEnd/\
deletion_stack(memory s)(w2n sp)qs/\top=YEi qs/\length qs=length fs.
Lemma YdrP {F}(s:state 64 F)x y a b w:Ya s x a ->Ya s y b ->
eval s(Cmp asm.Lower(Var Local x)(Var Local y))=Some(ValWord w) ->(w=n2w 0 ->w2n b<=w2n a) /\(w<>n2w 0 ->w2n a<w2n b).
Proof.
intros A B E;cbn[eval]in E;rewrite A,B in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n a)(w2n b))as[L|L];injection E as<-;split;intro X;try lia.
- apply(f_equal w2n)in X;vm_compute in X;discriminate X.
- exfalso;exact(X eq_refl).
Qed.
 
Lemma YdrQ {F}(s z:state 64 F)f vs b ls rt val:
code s=Yi ->YaEy f=true ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z=memory s/\globals z=globals s.
Proof.
intros C A L E;rewrite C in L.
pose proof(@YPg F f A vs b ls rt L(set_locals ls(dec_clock s))z _ C E)as Obs.
exact(conj(f_equal fst Obs)(f_equal snd Obs)).
Qed.
Import Qa6J Qalz.
 
Theorem YdrR {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start er_ext s ->
YdrO s h hp out sec live kinds lo key klen level node top sp fp fs qs ->live node ->node<>n2w 0 ->kinds node=extension_block ->
evaluate(er_ext,s)=(None,t) ->
(memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\Ya t(strlit "res")node/\
(forall k w,k<>strlit "res" ->k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->Ya s k w ->Ya t k w)) \/
(exists q child seg sl,YdrO t h hp out sec live kinds lo key klen(level+sl)%w child q q fp((node,DExt seg sl)::fs)(q::qs) /\
Ya t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a)).
Proof.
intros M B At(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln)In Nz Kn Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF.
destruct(Ydm9 s(w2n hp)lo live kinds node Paths In ltac:(rewrite Kn;now right))as(seg&sl&K32&K40&Ksg).
unfold er_ext in Run,At.
destruct(YdU _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->).
destruct(Y1h s(strlit "node")node 32 v1 Nd E1)as(w1& -> &M1);rewrite K32 in M1;injection M1 as<-.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ E1 eq_refl))as At1.
set(s1:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Nd1:Ya s1(strlit "node")node)by(apply Yat;[discriminate|exact Nd]).
destruct(YdU _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->).
destruct(Y1h s1(strlit "node")node 40 v2 Nd1 E2)as(w2& -> &M2);change(memory s1)with(memory s)in M2;rewrite K40 in M2;injection M2 as<-.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s1 _ E2 eq_refl))as At2.
set(s2:=set_var(strlit "sl")(ValWord sl)s1)in*.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya s2 k w)
by(intros k w X Y W;unfold s2,s1;apply Yat;[congruence|apply Yat;[congruence|exact W]]).
assert(Sg2:Ya s2(strlit "seg")seg)by(unfold s2;apply Yat;[discriminate|apply YaS]).
assert(Sl2:Ya s2(strlit "sl")sl)by(unfold s2;apply YaS).
assert(K2:Ya s2(strlit "key")key)by(apply W2;[discriminate|discriminate|exact K]).
assert(Kl2:Ya s2(strlit "klen")klen)by(apply W2;[discriminate|discriminate|exact Kl]).
assert(Lv2:Ya s2(strlit "level")level)by(apply W2;[discriminate|discriminate|exact Lv]).
assert(Ck:clock s2<>0).
{ intro Z;pose proof R2 as R2';rewrite evaluate_eqn in R2';cbn[evaluate_body]in R2';destruct(extra.OPT_MMAP _ _);[|discriminate R2'];
destruct(lookup_code _ _ _)as[[? [? ?]]|];[rewrite Z in R2';discriminate R2'|discriminate R2']. }
destruct(Yhk _ _ _ _ _ _ _ R2)as(vs&pc&ls&rt&val&z&u3&Args&Look&Call&Fin& ->).
pose proof Args as Args0;pose proof Look as Look0.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Sg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_common_prefix_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s2=Yi),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YdrQ s2 z(strlit "common_prefix_length")_ _ _ _ val C ltac:(vm_compute;reflexivity)Look0 Call)as(Mz&Gz).
destruct(evaluate_invariants _ _ _ _ Call)as(Dz&_&Bz&_).
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "al")sl/\Ya callee(strlit "bl")(klen-level)%w).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Hw as(Hal&Hbl).
destruct(Yb0s callee z sl(klen-level)%w val C Hal Hbl Call)as(w& -> &Wsl&Wbl).
rewrite(YdnY klen level Le),w2n_n2w,N.mod_small in Wbl by(pose proof(w2n_lt klen);lia).
assert(AtF:reached QG.entry_call start(If(Cmp asm.Lower(lv "pl")(lv "sl"))(Assign Local(strlit "res")(lv "node"))(YsQ true))
(set_var(strlit "pl")(ValWord w)(set_locals(locals s2)z))).
{ eapply reached_child;[exact At2|eapply continuation_run;[eexists;split;[exact Args0|split;[exact Look0|exact Ck]]|exact Call|reflexivity|reflexivity]]. }
set(e3:=set_var(strlit "pl")(ValWord w)(set_locals(locals s2)z))in*.
assert(W3:forall k w0,k<>strlit "pl" ->Ya s2 k w0 ->Ya e3 k w0)by(intros k w0 X W;unfold e3;apply Yat;[congruence|exact W]).
assert(Pl3:Ya e3(strlit "pl")w)by(unfold e3;apply YaS).
assert(Sl3:Ya e3(strlit "sl")sl)by(apply W3;[discriminate|exact Sl2]).
rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin.
destruct(eval e3(Cmp asm.Lower(lv "pl")(lv "sl")))as[[[gw]| |]|]eqn:G;try discriminate Fin.
destruct(YdrP e3 _ _ w sl gw Pl3 Sl3 G)as(G0&G1).
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ e3 _ G))as AtB.
destruct(decide(gw=n2w 0))as[->|Ngw].
-  
right.
assert(Bz0:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
rewrite Bz0 in Fin,AtB;cbn[negb]in Fin,AtB.
pose proof(G0 eq_refl)as Ge.
assert(HLs:w2n Yz=scratchStart)by(vm_compute;reflexivity).
assert(Ce:code e3=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(SP3:FLOOKUP(globals e3)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp));rewrite Gz;exact SP).
assert(FP3:FLOOKUP(globals e3)(strlit "frame_mem_ptr")=Some(ValWord fp))by(change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gz;exact FP).
assert(DS3:deletion_stack(memory e3)(w2n sp)qs)by(change(deletion_stack(memory z)(w2n sp)qs);rewrite Mz;exact DS).
assert(Tp3:Ya e3 YbJ(YEi qs))by(rewrite<-TQ;apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Tp]]).
assert(Nd3:Ya e3(strlit "node")node)by(apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Nd]]).
assert(Sg3:Ya e3(strlit "seg")seg)by(apply W3;[discriminate|exact Sg2]).
assert(Lv3:Ya e3(strlit "level")level)by(apply W3;[discriminate|exact Lv2]).
destruct(YdrA e3 u3 sp fp qs node seg sl level Ce SP3 FP3 Rg Tp3 DS3 Nd3 Sg3 Sl3 Lv3 ltac:(lia)Fin)
as(q&child&Tq&Gq&Fq&Room&DS' &Frame&R8&R16&R24&R32&Kc&Nc&Lvq&Goq&Keepq&Dq&Bq).
pose proof(w2n_lt sp)as SpL.
assert(Offq:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply Yq;lia).
assert(Chg:forall a,memory u3 a<>memory s a ->w2n hp<=w2n a).
{ intros a X;destruct(classical_dec(exists o,o<40/\a=(q+n2w o)%w))as[(o&O& ->)|NX].
- rewrite Offq by exact O;lia.
- exfalso;apply X;rewrite Frame;[change(memory z a=memory s a);rewrite Mz;reflexivity|intros o O E0;apply NX;exists o;auto]. }
assert(Gt:globals u3=globals s|+ (strlit "scratch_ptr",ValWord q))by(rewrite Gq;change(globals z|+ (strlit "scratch_ptr",ValWord q)=globals s|+ (strlit "scratch_ptr",ValWord q));rewrite Gz;reflexivity).
assert(Dt:memaddrs u3=memaddrs s)by(rewrite Dq;change(memaddrs z=memaddrs s);rewrite Dz;reflexivity).
assert(Bt:be u3=be s)by(rewrite Bq;change(be z=be s);rewrite Bz;reflexivity).
destruct(YdrM s u3 h hp out sec live kinds lo(ValWord q)Pool Paths Gt Chg Dt Bt)as(PoolT&PathsT&KsT).
assert(Kc':memory s(node+n2w 48)%w=panSem.Word child)by(change(memory z(node+n2w 48)%w=panSem.Word child)in Kc;rewrite Mz in Kc;exact Kc).
destruct Mem as((Graph&_&_&Edges&_) &_).
assert(Lcc:YgC live child).
{ destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHq]in Ed;rewrite Kc' in Ed;exact Ed. }
assert(Cne:child<>node).
{ pose proof(Edges node In)as Ed;rewrite Kn in Ed;rewrite Kc' in Ed;exact Ed. }
assert(Keep_t:forall k w0,k<>YbJ ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->
Ya s k w0 ->Ya(YcQ s(YcQ s1(YcQ s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))k w0).
{ intros k w0 X1 X2 X3 X4 X5 X6 X7 W;apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|]]].
apply Keepq;[exact X1|exact X2|exact X3|exact X4|apply W3;[exact X7|apply W2;[exact X5|exact X6|exact W]]]. }
assert(Lv':w2n level+w2n sl<=w2n klen)by lia.
exists q,child,seg,sl.
split;[|split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|exact Goq]]]|]].
2:{ intros a Low;change(memory u3 a=memory s a);destruct(decide(memory u3 a=memory s a))as[Yes|No];[exact Yes|specialize(Chg a No);lia]. }
split;[exact PoolT|split;[exact PathsT|split;[exact Lo|split;[exact Lim|split;[exact(KsT _ _ Ks)|split]]]]].
{ pose proof(Yq level(w2n sl)ltac:(pose proof(w2n_lt klen);lia))as X;rewrite n2w_w2n in X;rewrite X;lia. }
assert(LvT:forall k w0,k<>strlit "pl" ->k<>strlit "sl" ->k<>strlit "seg" ->Ya u3 k w0 ->
Ya(YcQ s(YcQ s1(YcQ s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))k w0)
by(intros k w0 X1 X2 X3 W;apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|exact W]]]).
split;[apply Keep_t;[discriminate..|exact K]|].
split;[apply Keep_t;[discriminate..|exact Kl]|].
split;[apply LvT;[discriminate..|exact Lvq]|].
split;[apply LvT;[discriminate..|exact Nc]|].
split;[apply LvT;[discriminate..|exact Tq]|].
split;[exact Lcc|].
assert(KeepSp:forall a,w2n sp<=w2n a ->memory u3 a=memory s a).
{ intros a A;rewrite Frame;[change(memory z a=memory s a);rewrite Mz;reflexivity|intros o O E0;subst a;rewrite Offq in A by exact O;lia]. }
split.
{ cbn[dl_stack];split;[intro Z;subst q;change(w2n(@n2w 64 0))with 0 in Fq;lia|].
split;[lia|split;[lia|split;[exact R8|split;[exact(conj R16(conj R24 R32))|]]]].
exists(YEi qs);split;[destruct DS' as(_&_&Lk&_);exact Lk|].
rewrite TQ in St;exact(YdrE(memory s)(memory u3)(w2n sp)qs(YEi qs)fs DS eq_refl Ln St KeepSp). }
split.
{ cbn[dl_ok];split;[exact In|split;[exact Nz|split;[lia|split;[exact(conj Kn(KsT _ _ Ksg))|split]]]].
- destruct fs as[|(n',f')rest];[exact Logic.I|cbn in Tr;exact(not_eq_sym Tr)].
- exact(YdrN s(YcQ s(YcQ s1(YcQ s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))hp hp live kinds lo fs KsT Ok). }
split;[exact Cne|].
split;[change(FLOOKUP(globals u3)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gt,FLOOKUP_UPDATE;reflexivity|].
split;[change(FLOOKUP(globals u3)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact FP]|].
split;[lia|split;[exact SS|split;[lia|split;[exact DS'|split;[reflexivity|cbn;congruence]]]]].
-  
left.
pose proof(G1 Ngw)as Glt.
assert(Bn:bool_decide(gw=n2w 0)=false)by(destruct(bool_decide(gw=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
rewrite Bn in Fin;cbn[negb]in Fin.
assert(Nd3:Ya e3(strlit "node")node)by(apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Nd]]).
rewrite(YN4 _ _ _ _ _ Nd3 Fin).
split;[change(memory z=memory s);exact Mz|split;[change(globals z=globals s);exact Gz|split;[change(memaddrs z=memaddrs s);exact Dz|split;[change(be z=be s);exact Bz|split]]]].
+apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]].
+intros k w0 X1 X2 X3 X4 W;apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|]]].
apply Yat;[congruence|apply W3;[exact X4|apply W2;[exact X2|exact X3|exact W]]].
Qed.
Import QjG QalT.
 
Theorem YdrS {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdrH s ->
YdrO s h hp out sec live kinds lo key klen level node top sp fp fs qs ->live node ->node<>n2w 0 ->kinds node=branch_block ->
evaluate(YdrH,s)=(None,t) ->
(exists hp' more ks r,YdqN s t h hp out sec live kinds lo hp' more ks/\YgC more r/\(r=node \/w2n hp<=w2n r) /\
Ya t(strlit "res")r/\(forall k w,k<>strlit "res" ->k<>strlit "idx" ->Ya s k w ->Ya t k w)) \/
(exists q child i,YdrO t h hp out sec live kinds lo key klen(level+n2w 1)%w child q q fp((node,DBranch i)::fs)(q::qs) /\
Ya t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a)).
Proof.
intros M B At(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln)In Nz Kn Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF.
assert(HLs:w2n Yz=scratchStart)by(vm_compute;reflexivity).
unfold YdrH in Run,At.
assert(GL:eval s(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen)then n2w 1 else n2w 0)))
by(pose proof Lv as A;pose proof Kl as Bq;unfold Ya in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
destruct(bool_decide(level=klen))eqn:EL.
-  
left.
rewrite YrY in Run by exact GL.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ GL))as AtV;cbn in AtV.
unfold YdrG in Run,AtV.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Cmp asm.Equal(ln "node" 168)(panLang.Const(n2w 0))))as[[[gv]| |]|]eqn:GV;try discriminate Run.
destruct(Ydqy s _ _ _ GV)as(vl&EV& ->).
destruct(Y1h s(strlit "node")node 168(ValWord vl)Nd EV)as(vl' &Ev&M168);injection Ev as<-.
pose proof(reached_child _ _ _ _ _ _ AtV(branch_run _ _ _ s _ GV))as AtW.
destruct(bool_decide(vl=n2w 0))eqn:Ev0;cbn[negb]in Run,AtW.
+  
rewrite(YN4 _ _ _ _ _ Nd Run).
exists hp,live,kinds,node;split;[exact(YdqR s _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[now right|split;[now left|split;[apply YaS|intros k w X _ W;apply Yat;[congruence|exact W]]]].
+  
destruct(Ya4 _ _ _ _ Run)as(u1&W1&R1);destruct(Ya4 _ _ _ _ R1)as(u2&W2&Col).
destruct(header_store s u1(strlit "node")node 160(panLang.Const(n2w 0))(n2w 0)Nd eq_refl W1)as(Lu&Gu&S1).
assert(Nu:Ya u1(strlit "node")node)by(unfold Ya;rewrite Lu;exact Nd).
destruct(header_store u1 u2(strlit "node")node 168(panLang.Const(n2w 0))(n2w 0)Nu eq_refl W2)as(Lu2&Gu2&S2).
destruct(evaluate_invariants _ _ _ _ W1)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ W2)as(D2&_&B2&_).
assert(MemT:forall a,memory u2 a=if decide(a=(node+n2w 168)%w)then panSem.Word(n2w 0)else if decide(a=(node+n2w 160)%w)then panSem.Word(n2w 0)else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
assert(O160:w2n(node+n2w 160)%w=w2n node+160)by(apply Yq;lia).
assert(O168:w2n(node+n2w 168)%w=w2n node+168)by(apply Yq;lia).
assert(Chg:forall a,memory u2 a<>memory s a ->YvT live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[exists node;split;[exact In|rewrite Kn,O168;cbn;lia]|].
destruct(decide _)as[->|_];[exists node;split;[exact In|rewrite Kn,O160;cbn;lia]|contradiction]. }
assert(Step1:YdqN s u2 h hp out sec live kinds lo hp live kinds).
{ split;[|split;[|split;[lia|split;[intros q Q;now left|split;[intros q Q;auto|split;[|split;[|split;[rewrite D2;exact D1|split;[rewrite B2;exact B1|exact Lim]]]]]]]]].
- apply(Ydlz s u2 h hp out sec live kinds Pool(eq_trans Gu2 Gu)).
+exact(Ydlt h hp kinds live node(n2w 0)(n2w 0)(memory s)(memory u2)Blocks In Kn Mem(YdrC hp h kinds live)MemT).
+rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(Ydln h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Ydl];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(Ydln h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Ydl];lia)E)|reflexivity].
- apply(YdmK s u2 hp node lo live kinds[160;168]Blocks In);
[intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[Ydl];lia|intros[E|E];discriminate E|cbn[Ydl];lia|intros[E|E];discriminate E]
|rewrite D2;exact D1|rewrite B2;exact B1
|intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|];destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]
|exact Paths].
- intros k0 l0 S0;exact(YdmA s u2(w2n hp)lo live kinds k0 l0 HpL ltac:(rewrite D2;exact D1)ltac:(rewrite B2;exact B1)(fun a X=>or_introl(Chg a X))S0).
- constructor;[|intros a _ Clear;destruct(decide(memory u2 a=memory s a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg a No))) ]].
intros a A;rewrite MemT;destruct(decide _)as[->|_];[lia|];destruct(decide _)as[->|_];[lia|reflexivity]. }
pose proof Step1 as(P2&Q2&_).
assert(AtC:reached QG.entry_call start(panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[lv "node"])u2).
{ eapply reached_child;[eapply reached_child;[exact AtW|apply seq_right_run;exact W1]|apply seq_right_run;exact W2]. }
destruct(Yq6 _ _ _ _ _ Col)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock u2))).
{ eapply reached_child;[exact AtC|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact Col]]]. }
assert(Nu2:Ya u2(strlit "node")node)by(unfold Ya;rewrite Lu2;exact Nu).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Nu2 in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(C2:code u2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W2),(evaluate_code_invariant _ _ _ _ W1);exact C).
unfold lookup_code in Look;rewrite C2,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(H1:Ya callee(strlit "node")node).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(Ydqu start callee z h hp out sec live kinds lo node v M B Visit P2 Q2 Lo In Kn H1 Lim Call)
as(r& -> & (hp' &more&ks&Step2&Lc2) &Rr).
exists hp',more,ks,r;split;[exact(YdqP s u2 _ h hp out sec live kinds lo hp live kinds hp' more ks Step1 Step2)|].
split;[exact Lc2|split;[exact Rr|split;[apply YaS|]]].
intros k w X _ W;apply Yat;[congruence|unfold Ya in*;cbn[set_locals locals];rewrite Lu2,Lu;exact W].
-  
right.
rewrite YnV in Run by exact GL.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ GL))as AtD;cbn in AtD.
assert(Ne:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(Lt:w2n level<w2n klen).
{ destruct(N.eq_dec(w2n level)(w2n klen))as[E|E];[exfalso;apply Ne;rewrite<-(n2w_w2n level),<-(n2w_w2n klen),E;reflexivity|lia]. }
assert(Z1:(klen-level)%w<>n2w 0).
{ intro E0;rewrite(YdnY klen level Le)in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt klen);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(YdnJ s key klen level(w2n hp)HpL(proj1 Ks)Le Z1)as(i&I&_&Byte).
destruct(YdU _ _ _ _ _ _ Run)as(vi&u&Vi&Body& ->).
pose proof Vi as Vi0;unfold lv in Vi;rewrite(Ydnh s _ _ key level K Lv),Byte in Vi;injection Vi as<-.
pose proof(reached_child _ _ _ _ _ _ AtD(dec_run _ _ _ _ s _ Vi0 eq_refl))as AtP.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in*.
assert(W1:forall k w0,k<>strlit "idx" ->Ya s k w0 ->Ya s1 k w0)by(intros k w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Tp1:Ya s1 YbJ(YEi qs))by(rewrite<-TQ;apply W1;[discriminate|exact Tp]).
destruct(YdrB s1 u sp fp qs node i level C SP FP Rg Tp1 DS ltac:(apply W1;[discriminate|exact Nd])ltac:(unfold s1;apply YaS)I
ltac:(apply W1;[discriminate|exact Lv])ltac:(lia)Body)
as(q&child&Tq&Gq&Fq&Room' &DS' &Frame&R8&R16&R32&Kc&Nc&Lvq&Goq&Keepq&Dq&Bq).
pose proof(w2n_lt sp)as SpL.
assert(Offq:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply Yq;lia).
assert(Chg:forall a,memory u a<>memory s a ->w2n hp<=w2n a).
{ intros a X;destruct(classical_dec(exists o,o<40/\a=(q+n2w o)%w))as[(o&O& ->)|NX].
- rewrite Offq by exact O;lia.
- exfalso;apply X;rewrite Frame;[reflexivity|intros o O E0;apply NX;exists o;auto]. }
destruct(YdrM s u h hp out sec live kinds lo(ValWord q)Pool Paths Gq Chg Dq Bq)as(PoolT&PathsT&KsT).
change(memory s1)with(memory s)in Kc.
destruct Mem as((Graph&_&_&Edges&_) &_).
assert(Lcc:YgC live child).
{ destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHq]in Ed;specialize(Ed i I);unfold Ynf in Ed;rewrite Kc in Ed;exact Ed. }
assert(Cne:child<>node).
{ pose proof(Edges node In)as Ed;rewrite Kn in Ed;specialize(Ed i I);unfold Ynf in Ed;rewrite Kc in Ed;exact Ed. }
assert(LvT:forall k w0,k<>strlit "idx" ->Ya u k w0 ->Ya(YcQ s u(strlit "idx"))k w0)
by(intros k w0 X W;apply YcJ;[congruence|exact W]).
assert(Keep_t:forall k w0,k<>YbJ ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->k<>strlit "idx" ->
Ya s k w0 ->Ya(YcQ s u(strlit "idx"))k w0)
by(intros k w0 X1 X2 X3 X4 X5 W;apply LvT;[exact X5|apply Keepq;[exact X1|exact X2|exact X3|exact X4|apply W1;[exact X5|exact W]]]).
exists q,child,i.
split;[|split;[apply LvT;[discriminate|exact Goq]|]].
2:{ intros a Low;change(memory u a=memory s a);destruct(decide(memory u a=memory s a))as[Yes|No];[exact Yes|specialize(Chg a No);lia]. }
split;[exact PoolT|split;[exact PathsT|split;[exact Lo|split;[exact Lim|split;[exact(KsT _ _ Ks)|split]]]]].
{ pose proof(Yq level 1 ltac:(pose proof(w2n_lt klen);lia))as X;rewrite X;lia. }
split;[apply Keep_t;[discriminate..|exact K]|].
split;[apply Keep_t;[discriminate..|exact Kl]|].
split;[apply LvT;[discriminate|exact Lvq]|].
split;[apply LvT;[discriminate|exact Nc]|].
split;[apply LvT;[discriminate|exact Tq]|].
split;[exact Lcc|].
assert(KeepSp:forall a,w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Frame;[reflexivity|intros o O E0;subst a;rewrite Offq in A by exact O;lia]. }
split.
{ cbn[dl_stack];split;[intro Z;subst q;change(w2n(@n2w 64 0))with 0 in Fq;lia|].
split;[lia|split;[lia|split;[exact R8|split;[exact(conj R16(conj R32 I))|]]]].
exists(YEi qs);split;[destruct DS' as(_&_&Lk&_);exact Lk|].
rewrite TQ in St;exact(YdrE(memory s)(memory u)(w2n sp)qs(YEi qs)fs DS eq_refl Ln St KeepSp). }
split.
{ cbn[dl_ok];split;[exact In|split;[exact Nz|split;[lia|split;[exact Kn|split]]]].
- destruct fs as[|(n',f')rest];[exact Logic.I|cbn in Tr;exact(not_eq_sym Tr)].
- exact(YdrN s(YcQ s u(strlit "idx"))hp hp live kinds lo fs KsT Ok). }
split;[exact Cne|].
split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gq,FLOOKUP_UPDATE;reflexivity|].
split;[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gq,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact FP]|].
split;[lia|split;[exact SS|split;[lia|split;[exact DS'|split;[reflexivity|cbn;congruence]]]]].
Qed.
 
Definition YdrT {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(top:word 64)fs:=exists hp' more ks r,
YdqN s t h hp out sec live kinds lo hp' more ks/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "res")r/\YgC more r/\
Ydqv fs r/\Ya t YbJ top/\dl_stack(memory t)top fs/\dl_ok t hp' hp more ks lo fs.
Lemma YdrU {F}(s0 t:state 64 F)k h hp out sec live kinds lo key klen level node top sp fp fs qs:
k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "node" ->k<>YbJ ->
YdrO t h hp out sec live kinds lo key klen level node top sp fp fs qs ->YdrO(YcQ s0 t k)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros X1 X2 X3 X4 X5(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln).
split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[exact Lim|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply YcJ;[congruence|exact K]|split;[apply YcJ;[congruence|exact Kl]|split;[apply YcJ;[congruence|exact Lv]|]]].
split;[apply YcJ;[congruence|exact Nd]|split;[apply YcJ;[congruence|exact Tp]|split;[exact Lc|split;[exact St|]]]].
split;[exact(YdrN t(YcQ s0 t k)hp hp live kinds lo fs(fun _ _ X=>X)Ok)|].
exact(conj Tr(conj SP(conj FP(conj Rg(conj SS(conj SE(conj DS(conj TQ Ln)))))))).
Qed.
Lemma YdrV {F}(s s0 t:state 64 F)k h hp out sec live kinds lo top fs:
k<>strlit "go" ->k<>strlit "res" ->k<>YbJ ->
YdrT s t h hp out sec live kinds lo top fs ->YdrT s(YcQ s0 t k)h hp out sec live kinds lo top fs.
Proof.
intros X1 X2 X3(hp' &more&ks&r&Step&Go&Rs&Lr&Tr&Tp&St&Ok).
exists hp',more,ks,r;split;[exact Step|split;[apply YcJ;[congruence|exact Go]|split;[apply YcJ;[congruence|exact Rs]|]]].
split;[exact Lr|split;[exact Tr|split;[apply YcJ;[congruence|exact Tp]|split;[exact St|]]]].
exact(YdrN t(YcQ s0 t k)hp' hp more ks lo fs(fun _ _ X=>X)Ok).
Qed.
Lemma YdrW {F}(t:state 64 F)k v h hp out sec live kinds lo key klen level node top sp fp fs qs:
k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "node" ->k<>YbJ ->
YdrO t h hp out sec live kinds lo key klen level node top sp fp fs qs ->YdrO(set_var k v t)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros X1 X2 X3 X4 X5(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln).
split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[exact Lim|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply Yat;[congruence|exact K]|split;[apply Yat;[congruence|exact Kl]|split;[apply Yat;[congruence|exact Lv]|]]].
split;[apply Yat;[congruence|exact Nd]|split;[apply Yat;[congruence|exact Tp]|split;[exact Lc|split;[exact St|]]]].
split;[exact(YdrN t(set_var k v t)hp hp live kinds lo fs(fun _ _ X=>X)Ok)|].
exact(conj Tr(conj SP(conj FP(conj Rg(conj SS(conj SE(conj DS(conj TQ Ln)))))))).
Qed.
Lemma YdrX {F}(s:state 64 F)hp hp0 live kinds lo fs node r:dl_ok s hp hp0 live kinds lo fs ->Ydqv fs node ->
(r=n2w 0 \/r=node \/w2n hp0<=w2n r) ->Ydqv fs r.
Proof.
intros Ok Tr Rr;destruct fs as[|(n,f)rest];[exact Logic.I|cbn in Tr|-*].
destruct Ok as(_&Nz&Lo&_);intro E0;subst r;destruct Rr as[Z|[Z|Z]];[exact(Nz Z)|exact(Tr(eq_sym Z))|lia].
Qed.
Import Q4Z Qam1 QHp.
 
Theorem YdrY {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yi2 s ->
YdrO s h hp out sec live kinds lo key klen level node top sp fp fs qs ->evaluate(Yi2,s)=(None,t) ->
YdrT s t h hp out sec live kinds lo top fs \/
exists level' node' top' sp' fs' qs',YdrO t h hp out sec live kinds lo key klen level' node' top' sp' fp fs' qs' /\Ya t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->~YvT live kinds a ->memory t a=memory s a).
Proof.
intros M B At Inv Run.
pose proof Inv as(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
assert(HLs:w2n Yz=scratchStart)by(vm_compute;reflexivity).
rewrite erase_reset_site in Run,At.
destruct(Ya4 _ _ _ _ Run)as(s0&A0&Tl).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A0))as AtT.
destruct(QaFn.assigned_value _ _ _ _ A0)as(v0&E0& ->);cbn in E0;injection E0 as<-.
set(s0:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Inv0:YdrO s0 h hp out sec live kinds lo key klen level node top sp fp fs qs)by(apply YdrW;[discriminate..|exact Inv]).
assert(Go0:Ya s0(strlit "go")(n2w 0))by apply YaS.
rewrite YdrK in Tl,AtT;unfold YdrJ in Tl,AtT.
assert(Nd0:Ya s0(strlit "node")node)by(apply Yat;[discriminate|exact Nd]).
assert(GN:eval s0(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0)then n2w 1 else n2w 0)))
by(pose proof Nd0 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct(bool_decide(node=n2w 0))eqn:Z.
-  
left.
rewrite YrY in Tl by exact GN.
destruct(QaFn.assigned_value _ _ _ _ Tl)as(vr&Er& ->);cbn in Er;injection Er as<-.
exists hp,live,kinds,(n2w 0);split;[exact(YdqR s _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[apply Yat;[discriminate|exact Go0]|split;[apply YaS|split;[now left|split]]].
+exact(YdrX s hp hp live kinds lo fs node(n2w 0)Ok Tr(or_introl eq_refl)).
+split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Tp]]|split;[exact St|]].
exact(YdrN s(set_var(strlit "res")(ValWord(n2w 0))s0)hp hp live kinds lo fs(fun _ _ X=>X)Ok).
- assert(Nz:node<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
assert(In:live node)by(destruct Lc as[E1|I];[contradiction|exact I]).
rewrite YnV in Tl by exact GN.
pose proof(reached_child _ _ _ _ _ _ AtT(branch_run _ _ _ s0 _ GN))as AtK;cbn in AtK.
unfold YdrI in Tl,AtK.
destruct(YdU _ _ _ _ _ _ Tl)as(vk&u&Ek&Body& ->).
destruct(Y1h s0(strlit "node")node 0 vk Nd0 Ek)as(tag& -> &Mt).
pose proof(reached_child _ _ _ _ _ _ AtK(dec_run _ _ _ _ s0 _ Ek eq_refl))as At1.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=YnW(kinds node)).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(T&_);change(memory s0 node)with(memory s node)in Mt;rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "k")(ValWord(YnW(kinds node)))s0)in*.
assert(Inv1:YdrO s1 h hp out sec live kinds lo key klen level node top sp fp fs qs)by(apply YdrW;[discriminate..|exact Inv0]).
assert(K1:Ya s1(strlit "k")(YnW(kinds node)))by apply YaS.
assert(C1:code s1=Yi)by exact C.
destruct(Ya4 _ _ _ _ Body)as(u1&Gd&Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(YnW(kinds node)=n2w 0)then n2w 1 else n2w 0)))
by(pose proof K1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in G0;cbn in G0.
refine(Ydo6(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[exact G0|intro E1;apply(f_equal w2n)in E1;vm_compute in E1;discriminate E1]. }
pose proof(YMt _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(Ya4 _ _ _ _ Rest1)as(s2&Iv&Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Iv))as AtD.
pose proof Inv1 as(_&_&_&_&_&_&_&_&_&Nd1&_).
destruct(Ybi3 s1 s2 node C Nd1 Iv)as(Gl2&_).
destruct(YdrD s1 s2 h hp out sec live kinds lo node C Pool Paths In Nd1 Iv)as(P2&Q2&L2&D2&B2&Chg2&K2).
assert(Hi2:forall a,w2n hp<=w2n a ->memory s2 a=memory s a).
{ intros a A;destruct(decide(memory s2 a=memory s1 a))as[E1|X];[exact E1|exfalso].
destruct(Chg2 a X)as(n&I&Lw&Up);pose proof(proj1 Blocks n I);lia. }
assert(Step01:YdqN s s2 h hp out sec live kinds lo hp live kinds).
{ split;[exact P2|split;[exact Q2|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact K2|split;[constructor;[exact Hi2|intros a _ Clear;destruct(decide(memory s2 a=memory s1 a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg2 a No)))]]|split;[exact D2|split;[exact B2|exact Lim]]]]]]]]]. }
assert(Inv2:YdrO s2 h hp out sec live kinds lo key klen level node top sp fp fs qs).
{ destruct Inv1 as(_&_&_&_&Ks1&_&K' &Kl' &Lv' &_&Tp' &_&St' &Ok' &_&SP' &FP' &_).
split;[exact P2|split;[exact Q2|split;[exact Lo|split;[exact Lim|split;[exact(K2 _ _ Ks1)|split;[exact Le|]]]]]].
unfold Ya in K',Kl',Lv',Nd1,Tp'.
split;[unfold Ya;rewrite L2;exact K'|split;[unfold Ya;rewrite L2;exact Kl'|split;[unfold Ya;rewrite L2;exact Lv'|]]].
split;[unfold Ya;rewrite L2;exact Nd1|split;[unfold Ya;rewrite L2;exact Tp'|split;[exact Lc|split]]].
- exact(Ydqw(memory s)(memory s2)top fs(fun a A=>Hi2 a ltac:(lia))St).
- split;[exact(YdrN s1 s2 hp hp live kinds lo fs K2 Ok')|split;[exact Tr|]].
split;[rewrite Gl2;exact SP'|split;[rewrite Gl2;exact FP'|split;[exact Rg|split;[exact SS|split;[exact SE|]]]]].
split;[exact(Yb8X(memory s)(memory s2)qs(w2n sp)DS(fun a A=>Hi2 a ltac:(lia)))|exact(conj TQ Ln)]. }
pose proof Inv2 as(_&_&_&_&_&_&_&_&_&Nd2&Tp2&_&St2&Ok2&_).
assert(Go2:Ya s2(strlit "go")(n2w 0))by(unfold Ya;rewrite L2;exact(Yat s0(strlit "k")_(strlit "go")(n2w 0)ltac:(discriminate)Go0)).
assert(K2w:Ya s2(strlit "k")(YnW(kinds node)))by(unfold Ya;rewrite L2;exact K1).
assert(G1:eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(YnW(kinds node)=n2w 1)then n2w 1 else n2w 0)))
by(pose proof K2w as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
assert(G2:eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(YnW(kinds node)=n2w 2)then n2w 1 else n2w 0)))
by(pose proof K2w as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
 
assert(StopSame:forall t',memory t'=memory s2 ->globals t'=globals s2 ->memaddrs t'=memaddrs s2 ->be t'=be s2 ->
forall r,Ya t'(strlit "res")r ->(r=node \/r=n2w 0) ->Ya t'(strlit "go")(n2w 0) ->Ya t' YbJ top ->
YdrT s t' h hp out sec live kinds lo top fs).
{ intros t' Mm Gg Dd Bb r Rs Rv Gt Tt.
destruct(YdqQ s2 t' h hp out sec live kinds lo Mm Gg Dd Bb P2 Q2)as(P3&Q3&K3).
exists hp,live,kinds,r;split;[exact(YdqP s s2 t' h hp out sec live kinds lo hp live kinds hp live kinds Step01(YdqR s2 t' h hp out sec live kinds lo Mm Gg Dd Bb P2 Q2 Lim))|].
split;[exact Gt|split;[exact Rs|split;[destruct Rv as[->| ->];[right;exact In|now left]|split]]].
- exact(YdrX s hp hp live kinds lo fs node r Ok Tr ltac:(destruct Rv as[->| ->];[now right;left|now left])).
- split;[exact Tt|split;[rewrite Mm;exact St2|exact(YdrN s2 t' hp hp live kinds lo fs K3 Ok2)]]. }
destruct(kinds node)eqn:Kn;[contradiction| | |].
+  
left.
assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 1)))by(rewrite G1;vm_compute;reflexivity).
rewrite YrY in Disp by exact G1'.
assert(C2:code s2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Iv);exact C).
destruct(YdrL s2 _ node C2 Nd2 Disp)as(Mm&Gg&Dd&Bb& (r&Rs&Rv) &Kp).
apply YdrV;[discriminate..|].
apply(StopSame _ Mm Gg Dd Bb r Rs Rv);[apply Kp;[discriminate|discriminate|exact Go2]|apply Kp;[discriminate|discriminate|exact Tp2]].
+  
assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))by(rewrite G1;vm_compute;reflexivity).
assert(G2':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(n2w 1)))by(rewrite G2;vm_compute;reflexivity).
rewrite YnV in Disp by exact G1';rewrite YrY in Disp by exact G2'.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ s2 _ G1'))as AtE1;cbn in AtE1.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ s2 _ G2'))as AtE;cbn in AtE.
destruct(YdrR start s2 _ h hp out sec live kinds lo key klen level node top sp fp fs qs M B AtE Inv2 In Nz Kn Disp)
as[(Mm&Gg&Dd&Bb&Rs&Kp)|(q&child&seg&sl&Inv3&Go3&Stay)].
*left;apply YdrV;[discriminate..|].
apply(StopSame _ Mm Gg Dd Bb node Rs(or_introl eq_refl));[apply Kp;[discriminate..|exact Go2]|apply Kp;[discriminate..|exact Tp2]].
*right;exists(level+sl)%w,child,q,q,((node,DExt seg sl)::fs),(q::qs).
split;[apply YdrU;[discriminate..|exact Inv3]|split;[apply YcJ;[discriminate|exact Go3]|]].
intros a Low Clear;pose proof Step01 as(_&_&_&_&_&_&Frame&_);exact(eq_trans(Stay a Low)(deletion_older Frame a Low Clear)).
+  
assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))by(rewrite G1;vm_compute;reflexivity).
assert(G2':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(rewrite G2;vm_compute;reflexivity).
rewrite YnV in Disp by exact G1';rewrite YnV in Disp by exact G2'.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ s2 _ G1'))as AtE1;cbn in AtE1.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ s2 _ G2'))as AtB;cbn in AtB.
destruct(YdrS start s2 _ h hp out sec live kinds lo key klen level node top sp fp fs qs M B AtB Inv2 In Nz Kn Disp)
as[(hp' &more&ks&r&Step&Lr&Rr&Rs&Kp)|(q&child&i&Inv3&Go3&Stay)].
*left;apply YdrV;[discriminate..|].
pose proof Step as(_&_&Gh&_&_&_&Above&_&_&Lim').
exists hp',more,ks,r;split;[exact(YdqP s s2 _ h hp out sec live kinds lo hp live kinds hp' more ks Step01 Step)|].
split;[apply Kp;[discriminate|discriminate|exact Go2]|split;[exact Rs|split;[exact Lr|split]]].
-- exact(YdrX s hp hp live kinds lo fs node r Ok Tr ltac:(destruct Rr as[->|R];[now right;left|now right;right])).
-- split;[apply Kp;[discriminate|discriminate|exact Tp2]|split].
++exact(Ydqw(memory s2)_ top fs(fun a A=>Above a ltac:(lia))St2).
++exact(Ydqx s2 _ h hp out sec live kinds lo hp' more ks hp fs Step Ok2).
*right;exists(level+n2w 1)%w,child,q,q,((node,DBranch i)::fs),(q::qs).
split;[apply YdrU;[discriminate..|exact Inv3]|split;[apply YcJ;[discriminate|exact Go3]|]].
intros a Low Clear;pose proof Step01 as(_&_&_&_&_&_&Frame&_);exact(eq_trans(Stay a Low)(deletion_older Frame a Low Clear)).
Qed.
Lemma YdrZ {F}(s:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:
YdrO s h hp out sec live kinds lo key klen level node top sp fp fs qs ->YdrO(dec_clock s)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&R).
exact(conj Pool(conj Paths(conj Lo(conj Lim(conj Ks(conj Le(conj K(conj Kl(conj Lv(conj Nd(conj Tp(conj Lc(conj St
(conj(YdrN s(dec_clock s)hp hp live kinds lo fs(fun _ _ X=>X)Ok)(conj Tr R))))))))))))))).
Qed.
 
Theorem Ydra {F}(start:state 64 F)h out sec lo key klen:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds level node top sp fp fs qs,reached QG.entry_call start YLq s ->
YdrO s h hp out sec live kinds lo key klen level node top sp fp fs qs ->Ya s(strlit "go")(n2w 1) ->
evaluate(YLq,s)=(None,t) ->
exists hp' more ks r top' fs',Ymg t h hp' out sec more ks/\YgE t(w2n hp')lo more ks/\
w2n hp<=w2n hp' /\w2n hp'<=w2n Yz/\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\
Ya t(strlit "res")r/\YgC more r/\Ydqv fs' r/\Ya t YbJ top' /\dl_stack(memory t)top' fs' /\dl_ok t hp' hp more ks lo fs' /\(forall a,w2n a+8<=w2n hp ->~YvT live kinds a ->memory t a=memory s a).
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds level node top sp fp fs qs At Inv Go E.
unfold YLq in At,E.
assert(G:eval s YeY=Some(ValWord(n2w 1)))by(cbn[YeY Yx8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yi2,dec_clock s))as[[o|]u]eqn:Row.
- assert(Q:ordinary_with_bytes Yi2=true)by(vm_compute;reflexivity).
pose proof(YfQ Yi2 Q _ _ _ Row)as Qo;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yi2(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(YdrY start(dec_clock s)u h hp out sec live kinds lo key klen level node top sp fp fs qs M B Site(YdrZ s h hp out sec live kinds lo key klen level node top sp fp fs qs Inv)Row)
as[(hp' &more&ks&r&Step&Go0&Rs&Lr&Tr&Tp&St&Ok)|(level' &node' &top' &sp' &fs' &qs' &Inv' &Go1&Stay)].
+assert(Stop:eval u YeY=Some(ValWord(n2w 0)))by(cbn[YeY Yx8 eval];rewrite Go0;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-.
destruct Step as(P&Q&Gh&Fr&Sm&_&Frame&_&_&Lim').
exists hp',more,ks,r,top,fs;split;[exact P|split;[exact Q|split;[exact Gh|split;[exact Lim'|split;[exact Sm|split;[exact Fr|split;[exact Rs|split;[exact Lr|split;[exact Tr|split;[exact Tp|split;[exact St|exact(conj Ok(deletion_older Frame))]]]]]]]]]]].
+assert(Next:reached QG.entry_call start(While YeY Yi2)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(IH(clock u)ltac:(lia)u eq_refl t hp live kinds level' node' top' sp' fp fs' qs' Next Inv' Go1 E)
as(hp' &more&ks&r&tp&records&P&Q&Rise&L&Same&Born&R&Ch&Tr&Tp&Stack&Ok&Rest).
exists hp',more,ks,r,tp,records;split;[exact P|split;[exact Q|split;[exact Rise|split;[exact L|split;[exact Same|split;[exact Born|split;[exact R|split;[exact Ch|split;[exact Tr|split;[exact Tp|split;[exact Stack|split;[exact Ok|]]]]]]]]]]]];intros a Low Clear;exact(eq_trans(Rest a Low Clear)(Stay a Low Clear)).
Qed.
Import QaKZ Qcn.
Definition Ydrb:prog 64:=Dec YbJ One(panLang.Const(n2w 0))(Dec(strlit "res")One(panLang.Const(n2w 0))(Dec(strlit "go")One(panLang.Const(n2w 1))
(Seq YLq(Seq(While Ykk YpY)(panLang.Return(lv "res")))))).
Lemma Ydrc:Yh guestFn__mpt_delete_node_body=Ydrb.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydrd {F}(a b:state 64 F)w:evaluate(YLq,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Q:ordinary_with_bytes YLq=true)by(vm_compute;reflexivity);exact(YfQ YLq Q _ _ _ R). Qed.
Lemma Ydre {F}(a b:state 64 F)w:evaluate(While Ykk YpY,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Q:ordinary_with_bytes(While Ykk YpY)=true)by(vm_compute;reflexivity);exact(YfQ _ Q _ _ _ R). Qed.
 
Theorem Ydrf {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node ret:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
Yp9 s(w2n hp)lo live kinds key klen ->w2n level<=w2n klen ->
Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")klen ->Ya s(strlit "level")level ->
YgC live node ->
evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists hp2 more ks r,ret=ValWord r/\Ymg t h hp2 out sec more ks/\YgE t(w2n hp2)lo more ks/\
w2n hp<=w2n hp2/\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\YgC more r/\(forall a,w2n a+8<=w2n hp ->~YvT live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At Pool Paths Lo Ks Le Nd K Kl Lv Lc Run.
destruct(YcGB start s M B Sites At)as(hp1&fp&sp& (Hp1&Fp&Sp) &Ord).
pose proof Pool as(Hp&_).
unfold Yo in Hp;rewrite Hp in Hp1;injection Hp1 as<-.
destruct Ord as(OB&OH&OF&OS&OE&_).
assert(HLs:w2n Yz=scratchStart)by(vm_compute;reflexivity).
rewrite Ydrc in Run,At;unfold Ydrb in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(We:forall k w,k<>YbJ ->k<>strlit "res" ->k<>strlit "go" ->Ya s k w ->Ya entry k w).
{ intros k w X1 X2 X3 W;unfold entry;apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
assert(Inv:YdrO entry h hp out sec live kinds lo key klen level node(n2w 0)sp fp[][]).
{ split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[lia|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply We;[discriminate..|exact K]|split;[apply We;[discriminate..|exact Kl]|split;[apply We;[discriminate..|exact Lv]|]]].
split;[apply We;[discriminate..|exact Nd]|].
split;[unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]|].
split;[exact Lc|split;[reflexivity|split;[exact Logic.I|split;[exact Logic.I|]]]].
split;[exact Sp|split;[exact Fp|split;[change scratchStart with 2952790016 in OF;lia|split;[exact OF|split;[exact OE|]]]]].
split;[exact Logic.I|split;[reflexivity|reflexivity]]. }
assert(Go:Ya entry(strlit "go")(n2w 1))by(unfold entry;apply YaS).
destruct(Ydq _ _ _ _ _(fun a b w=>Ydrd a b w)Run)as(m&Lp&R2).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AtL.
destruct(Ydra start h out sec lo key klen M B entry m hp live kinds level node(n2w 0)sp fp[][]AtL Inv Go Lp)
as(hp' &more&ks&r&top' &fs' &P&Q&Gh&Lim' &Sm&Fr&Rs&Lr&Tr&Tp&St&Ok&Descent).
destruct(Ydq _ _ _ _ _(fun a b w=>Ydre a b w)R2)as(m2&Uw&Ret).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Lp))as AtR.
pose proof(reached_child _ _ _ _ _ _ AtR(seq_left_run _ _ _))as AtU.
destruct(Ydr3 start h out sec lo hp M B m m2 hp' more ks top' fs' r AtU P Q ltac:(lia)Gh Lim' Tp Rs St Ok Lr Tr Uw)
as(hp2&more2&ks2&r2& (P2&Q2&G2&F2&S2&_&Unwind&_) &R2' &L2&_).
destruct(YlZ m2 _(lv "res")r2 ret R2' Ret)as(-> & ->).
exists hp2,more2,ks2,r2;split;[reflexivity|split;[exact P2|split;[exact Q2|split;[lia|split]]]].
- intros n I;destruct(Sm n I)as(Mn&Kn);destruct(S2 n Mn)as(Mn2&Kn2);split;[exact Mn2|congruence].
- split;[|split;[exact L2|]].
2:{ intros a Low Clear;change(memory m2 a=memory s a);rewrite(deletion_older Unwind a ltac:(lia));[exact(Descent a Low Clear)|].
intros(n&I&Cell);destruct(Fr n I)as[Old|New];[apply Clear;exists n;rewrite<-(proj2(Sm n Old));auto|lia]. }
intros n I;destruct(F2 n I)as[J|J];[destruct(Fr n J)as[X|X];[now left|right;lia]|right;lia].
Qed.
End Qaml.

Module Qamm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamN QamL QamK QamZ QamH QamM Q4L Qamg Qamf Qamd QYa QMn Qal5 Qal4 Qaml QalX QBC Qal7 Qal9 QbH Qai QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QU Qci Qae.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=QamH.scalar_site.
Definition Ydrg {F}(start:state 64 F):Prop:=forall en s h out buf,
reached QG.entry_call start replay en ->lreach replay en Ytl s ->
Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
YQH Ytl s(fun st=>Ydp5 st h out(n2w 1)buf)Ydp9.

Lemma Ydrh {F}(start en caller:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->Ydq7 start ->Ydrg start ->
reached QG.entry_call start replay en ->lreach replay en p caller ->(p=scalar \/p=Ydp9) ->
exists h out buf,Ya caller(strlit "mpt")h/\Ya caller(strlit "vbuf")buf/\w2n buf+96<dimword 64/\
w2n h+16<=w2n buf/\Ydp5 caller h out(n2w 1)buf.
Proof.
intros M B P S Registry Delete Outer At Mark.
assert(Target:YdpK p=true/\QamL.YdpB p=true)by(destruct Mark as[->| ->];split;reflexivity).
destruct(Registry en Outer)as(ws&hp&lo&hi&Floor&Space&Heap&Lim&Fit&Hi&Ws&Layout&Frames).
destruct(Ydpr start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At(proj1 Target))
as(s&h&out&buf&Visit&Tail&H&Buf&Cap&Room&Init).
destruct QamL.pass_checked as(_&MH&VH&_).
exists h,out,buf;split;[unfold Ya;rewrite(YiH _ _ _ _ _ MH Tail);exact H|].
split;[unfold Ya;rewrite(YiH _ _ _ _ _ VH Tail);exact Buf|split;[exact Cap|split;[exact Room|]]].
exact(YdpF start en s caller h out(n2w 1)buf p M B Outer Visit H Buf Cap Room
(Delete en s h out buf Outer Visit H Buf Cap Room)Init Tail(proj2 Target)).
Qed.
Local Definition storage_set(p:prog 64):=match p with
|Call _ f(Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "mpt")|_=>false end.
Local Example actual_setters:List.filter storage_set(subs replay)=[storage_insert_site;Ydp9].
Proof. vm_compute;reflexivity. Qed.

Theorem Ydri {F}(start en caller:state 64 F)kind a b c d:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->Ydq7 start ->Ydrg start ->
reached QG.entry_call start replay en ->
lreach replay en(Call kind(strlit "mpt_set")[Var Local(strlit "mpt");a;b;c;d])caller ->
exists h hp out root live kinds ptr len,Ya caller(strlit "mpt")h/\
eval caller c=Some(ValWord ptr) /\eval caller d=Some(ValWord len) /\
Ymf caller h hp out root(n2w 1)live kinds/\YzI hp h kinds live ptr len.
Proof.
intros M B P S Registry Delete Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter storage_set(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_setters in Seen;destruct Seen as[Eq|[Eq|[]]];injection Eq as<- <- <- <- <-.
- destruct(Ydp2 start en caller M B Outer At)as(st&Scalar&Info).
destruct(Ydrh start en st scalar M B P S Registry Delete Outer Scalar(or_introl eq_refl))as(h&out&buf&H&Buf&Cap&Room&hp&root&live&kinds&Fit&Graph&Paths&Away).
destruct(Info h hp out root(n2w 1)live kinds buf _ H Buf Cap Graph Paths Away)as(n&_&Ptr&Len&Handle&End&_&Value).
do 8 eexists;exact(conj Handle(conj Ptr(conj Len(conj End Value)))).
- destruct(Ydrh start en caller Ydp9 M B P S Registry Delete Outer At(or_intror eq_refl))as(h&out&buf&H&_&_&_&hp&root&live&kinds&_&Graph&_).
do 8 eexists;exact(conj H(conj eq_refl(conj eq_refl(conj Graph(YdrC hp h kinds live))))).
Qed.

Definition Ydrj {F}(start:state 64 F):Prop:=forall en caller kind a b c d,
reached QG.entry_call start replay en ->
lreach replay en(Call kind(strlit "mpt_set")[Var Local(strlit "state_mpt");a;b;c;d])caller ->
exists h,Ya caller(strlit "state_mpt")h/\YcHO caller h.

Theorem Ydrk {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->Ydq7 start ->Ydrg start ->
Ydrj start ->YcHo start.
Proof.
intros M B P S Registry Delete Accounts kind key a b c d caller Which At.
destruct(Ydq5 start caller kind key a b c d(proj1 M)Which At)as(en&Outer&Site).
destruct Which as[->| ->];[exact(Accounts en caller kind a b c d Outer Site)|].
destruct(Ydri start en caller kind a b c d M B P S Registry Delete Outer Site)
as(h&hp&out&root&live&kinds&ptr&len&H&_&_&Graph&_).
exists h;split;[exact H|apply Ydq6;exists hp,out,root,(n2w 1),live,kinds;exact Graph].
Qed.
End Qamm.

Module Qamn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qck QaT QcP QaM QHd Qao QqC QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE Qrh QLk QLr QLP QtH Qav QfR QKM QtK QbK Qvt QLQ QIj QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QaKX QaK Qag Qa4 Qk9 Qeg QcX QMi QaKU QbL Qip QFK QF3 QaKZ Qcn QMs QaZ Qfo.


Import Qa3 QPA QaFm Qa6H Qa6I Qli QlM QcD Q0c QaLr QaKw QYm.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qay Qam QaLp QaLq Qaw QaB QaM6 Q5F QPa QaLo QaLs QaMF QRm QaLt QjO QVv Qzv QSB Qdu Qaml Qam4 Qamj Qamk Qam3 Qal5 Qal3 Qal4 QalU QalX QaLl.
Definition Ydrl:prog 64:=match Y4X with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Ydrm:Y4X=DecCall(strlit "mark")One(strlit "scratch_mark")[]Ydrl.
Proof. vm_compute;reflexivity. Qed.
Import QG6 Qad QBC.
Import alignment.
Lemma Y2u {F} kind f args(s t:state 64 F):evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate E.
Qed.
 
Lemma Ydrn {F}(s t:state 64 F)h hp out sec live kinds lo:
memory t=memory s ->(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->
Ymg t h hp out sec live kinds/\YgE t(w2n hp)lo live kinds.
Proof.
intros Mm G D Be(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec)Paths.
split.
- split;[unfold Yo in*;rewrite G by discriminate;exact P|split;[rewrite G by discriminate;exact O|]].
split;[exact R|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blocks|split;[exact Fl|split;[rewrite Mm;exact Mem|rewrite Mm;exact Sec]]]]]]].
- apply(YdmB s t(w2n hp)lo live kinds(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|intros;rewrite Mm;split;reflexivity|exact Paths].
Qed.
 
Theorem Ydro {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node ret:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->reached QG.entry_call start Y4X s ->
Ymg s h hp out sec live kinds ->YgE s(w2n hp)lo live kinds ->YQO lo<=w2n hp ->
Yp9 s(w2n hp)lo live kinds key klen ->w2n level<=w2n klen ->
Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")klen ->Ya s(strlit "level")level ->
YgC live node ->
evaluate(Y4X,s)=(Some(panSem.Return ret),t) ->
exists hp2 more ks r,ret=ValWord r/\Ymg t h hp2 out sec more ks/\YgE t(w2n hp2)lo more ks/\
w2n hp<=w2n hp2/\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\YgC more r/\(forall a,w2n a+8<=w2n hp ->~YvT live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At Pool Paths Lo Ks Le Nd K Kl Lv Lc E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
rewrite Ydrm in E,At.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&mark&z&last&Args&Look&_&Mark&_&Next&Tail& ->).
cbn in Args;injection Args as<-.
pose proof(Yai _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
unfold Ydrl in Next,Tail;cbn in Next,Tail.
do 2(lazymatch type of Tail with evaluate(Dec ?k _ ?e ?q,?en)=_=>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&BodyRun& ->);injection Read as<-;
pose proof(reached_child _ _ _ _ _ _ Next(dec_run k One e q en _ eq_refl eq_refl))as Next2;
clear Tail Next;rename BodyRun into Tail;rename Next2 into Next end).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;
destruct(Ydq a b caller end_ ret ltac:(intros x y v R;destruct(YcJn _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
pose proof(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))as AtT.
pose proof(Y2u _ _ _ caller mid Try)as Ck.
destruct(YcJn _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Wc:forall k w,k<>strlit "mark" ->k<>strlit "e" ->k<>strlit "res" ->Ya s k w ->Ya caller k w).
{ intros k w X1 X2 X3 W;unfold caller,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _);[congruence|]);exact W. }
assert(Visit:reached QG.entry_call start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact AtT|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact Ck]]]. }
cbn[extra.OPT_MMAP eval]in A.
assert(Nc:Ya caller(strlit "node")node)by(apply Wc;[discriminate..|exact Nd]).
assert(Kc:Ya caller(strlit "key")key)by(apply Wc;[discriminate..|exact K]).
assert(Klc:Ya caller(strlit "klen")klen)by(apply Wc;[discriminate..|exact Kl]).
assert(Lvc:Ya caller(strlit "level")level)by(apply Wc;[discriminate..|exact Lv]).
rewrite Nc,Kc,Klc,Lvc in A.
injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YNm,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
assert(Cc:code caller=Yi)by exact C.
unfold lookup_code in L;rewrite Cc,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")klen/\Ya entry(strlit "level")level).
{ unfold entry,Ya;cbn[YNm set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N1&K1&Kl1&Lv1).
destruct(Ydrf start entry finish h hp out sec live kinds lo key klen level node rv M B Sites Visit Pool Paths Lo Ks Le N1 K1 Kl1 Lv1 Lc Inner)
as(hp2&more&ks&r& -> &P&Q&Gh&Sm&Fr&Lr&Keep).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaD a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcJo done_ u _ Cf Release)as(Loc&Memory&Globals).
destruct(evaluate_invariants _ _ _ _ Release)as(Dom&_&Endian&_).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlZ u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
destruct(Ydrn done_ u h hp2 out sec more ks lo Memory Globals Dom Endian P Q)as(P' &Q').
exists hp2,more,ks,r;split;[reflexivity|split;[exact P'|split;[exact Q'|split;[exact Gh|split;[exact Sm|split;[exact Fr|split;[exact Lr|]]]]]]].
intros a Low Clear;change(memory u a=memory s a);rewrite Memory;exact(Keep a Low Clear).
Qed.
 


Theorem Ydrp {F}(start s t:state 64 F)h hp out node sec live kinds key len region:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->reached QG.entry_call start YBn s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->Ymf s h hp out node sec live kinds ->
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->
YgE s(w2n hp)region live kinds ->YQO region<=w2n hp ->YQO region<=w2n key ->aligned 3 key ->YcJb s(w2n hp)live kinds key len ->
evaluate(YBn,s)=(None,t) ->
exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\exists next more ks,Ymg t h next out sec more ks/\YgE t(w2n next)region more ks/\Y9E hp live kinds next more ks/\YgC more r/\(forall a,w2n a+8<=w2n hp ->~YvT live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At H Old G Pair Region LoH KLo KAl Buf E.
destruct G as(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&SP&PA).
destruct Handle as(_&Sec).
destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact E]]]. }
pose proof(YP _ _(proj1 M)_ _ At)as C.
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0)]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")len/\Ya entry(strlit "level")(n2w 0)).
{ unfold entry,Ya;cbn[YNm set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N&K&Kl&Lv).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1&_)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pool:Ymg entry h hp out sec live kinds)by exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec))))))))).
assert(Ks:Yp9 entry(w2n hp)region live kinds key len)
by(split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply Ydm8;exact(YdoX key len _ a KAl KLo Fit Ca)]]).

destruct(Ydro start entry z h hp out sec live kinds region key len(n2w 0)node v M B Sites Visit Pool Region LoH Ks
ltac:(change(w2n(@n2w 64 0))with 0;lia)N K Kl Lv Valid Run)as(hp2&more&ks&r& -> &P2&Q2&Rise&Same&Born&L2&Keep).
exists r;split;[apply Yat;[discriminate|exact H]|split;[apply YaS|]].
exists hp2,more,ks;exact(conj P2(conj Q2(conj(conj Rise(conj Same Born))(conj L2 Keep)))).
Qed.
End Qamn.

Module Qamo.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QYm QaKv QyM QaKx QaKy QRm QaLn QaLl.
Import alignment.
Import Q0X QSB Q3g QHs Qal5 Qad QBy Qal3 Qal4 QalT Qale Qal6.
Theorem Ydrq {F}(start st before:state 64 F)handle hp out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->Yo st hp ->
FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+32<=w2n hp ->
child_run setter_body st Y1W before ->
forall a,Ygs out<=w2n a ->w2n a+8<=w2n hp ->memory before a=memory st a.
Proof.
intros M B Site Hm Hp Out Room Edge.
destruct(YcEZ start st M B Site)as(h&n&Ptr&Lim&K&Fit);unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcEu start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcEx entry z hp n val Yc8 Yc7 YG out)as Transfer.
assert(Window:forall a,Ygs out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=YiB a(memory st a)).
assert(Foot:owned_below frame hp)by(intros x0 ->;exact Hi).
assert(Safe:YxW frame Yc8 Yc7 out).
{ apply YcFQ;intros x0 ->;exact Lo. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
exact Window.
Qed.
End Qamo.

Module Qamp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qal5 Qalw QalX Qam4 Qam6 Qal4 QJ Qaf QG QQ QEQ QqC QaY QU QN QT QBC Q0X QaLl Q0c QaKw QaN Qaw QaB QaZ QaD QalU Qa6I Qao Qrh Qbx QfR Qq3 QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qamn Qaml Qcn Qamo QUh QSB.
Theorem Ydrr {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:
Ygs out<=low ->low<=w2n hp ->
mapped start ->base_addr start=n2w sourceBase ->YgD start ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")(n2w 0) ->Ya s(strlit "vlen")(n2w 0) ->
Ymf s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,Ymf t h next out r sec more ks/\
YgE t(w2n next)(OutsideInterval low(w2n h)end_)more ks/\
Y9E hp live kinds next more ks/\
forall w,Ygs out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YvT live kinds w ->memory t w=memory s w.
Proof.
intros FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=OutsideInterval low(w2n h)end_)in*.
assert(Fit:YQO region<=w2n hp).
{ unfold region;cbn[YQO];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcHt _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
pose proof Graph as(_&Hash&_&Above&_).
pose proof(Ydrq start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold Ygs in Above;lia)Edge)as Older.
destruct(YdnI start s en h hp out root sec live kinds(n2w 0) (n2w 0)region M B At H Graph(YdrC hp h kinds live)Paths Fit Edge)
as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
assert(Locs:Ya en(strlit "vptr")(n2w 0) /\Ya en(strlit "vlen")(n2w 0)).
{ destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDe _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFO en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaD p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")(n2w 0) /\Ya caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YHo in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBn YxX,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(YrY _ _ _ _ G)in Step.
destruct(Ydrp start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia)Fresh Al Buf Step)
as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child&Outside).
destruct(Ydoa before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool New Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ intros w Lo Hi Away Clear;destruct(YcHq before endstate h r ret Hret Rret Store)as(_&_&Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite(Outside w ltac:(lia)Clear);exact(Older w Lo Hi). }
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End Qamp.

Module Qamq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamp Qcn Qal5 QalX Qam4 Qm6 Qal4 QJ Qaf QG QQ Qao QqC QaY QU QN QT QBC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example setter_decl:FLOOKUP Yi(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import QSB.
Theorem Ydrs {F}(start caller last:state 64 F)kind m address keylen body ls rt ret
h hp out root sec live kinds end_ low:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)]in
Ygs out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->YgD start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
Ya caller m h ->
Ymf caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE caller(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->
exists next r more ks,Ymf last h next out r sec more ks/\
YgE last(w2n next)(OutsideInterval low(w2n h)end_)more ks/\
Y9E hp live kinds next more ks/\
forall w,Ygs out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YvT live kinds w ->memory last w=memory caller w.
Proof.
intros args FloorBound Below M B Sites At Enter Run H Graph Gap Fit Paths.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydh caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle& -> &Handle&Hm).
destruct(Ydh caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr&_&Pointer&Vp).
destruct(Ydh caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size&_&Size&Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
injection Pointer as<-. injection Size as<-.
refine(Ydrr start(set_locals ls(dec_clock caller))last h hp out root sec live kinds end_ ret low FloorBound Below
M B Sites _ Hm Vp Vn Graph Gap Fit Paths Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
Theorem Ydrt {F}(start caller last:state 64 F)kind m address keylen body ls rt ret
h hp out root sec live kinds end_ low:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)]in
Ygs out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->YgD start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
Ya caller m h ->
Ymf caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE caller(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->
exists next r more ks,Ymf last h next out r sec more ks/\
YgE last(w2n next)(OutsideInterval low(w2n h)end_)more ks/\
Y9E hp live kinds next more ks.
Proof.
intros args Floor Below M B Sites At Enter Run H Graph Gap Fit Paths.
destruct(Ydrs start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ low Floor Below M B Sites At Enter Run H Graph Gap Fit Paths)as(n&r&l&k&G&P&Growth&_).
exists n,r,l,k;auto.
Qed.
Theorem Ydru {F}(start caller last:state 64 F)kind m address keylen body ls rt ret
h hp out root sec live kinds end_:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)]in
mapped start ->base_addr start=n2w sourceBase ->YgD start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
Ya caller m h ->
Ymf caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE caller(w2n hp)(OutsideInterval(Ygs out)(w2n h)end_)live kinds ->
exists next r more ks,Ymf last h next out r sec more ks/\
YgE last(w2n next)(OutsideInterval(Ygs out)(w2n h)end_)more ks/\
Y9E hp live kinds next more ks.
Proof.
intros args M B Sites At Enter Run H Graph.
pose proof Graph as(_&_&Room&Low&_).
exact(Ydrt start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ _(N.le_refl _)ltac:(lia)M B Sites At Enter Run H Graph).
Qed.
End Qamq.

Module Qamr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamY QamC QamB QamA Qald Qalb Qamm Qad QamN QamL QamK QamZ QamH QamM Q4L Qamg Qamf Qamd QYa QMn Qal5 Qal4 Qaml QalX QBC Qal7 Qal9 QbH Qai QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QU Qci Qae Qamq Qcn Qhw QsP.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydrv {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
YQH account_tail s(fun st=>YN1 st h out sec)Ydon.
Proof.
intros M B Sites Outer Visit H caller t At(hp&root&live&kinds&Graph&Paths)Run.
destruct(call_none _ _ _ _ Run)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start Ydon caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "state_mpt")h).
{ unfold Ya;rewrite(YiH _ _ _ _ _(proj2 QamB.account_checked)At);exact H. }
pose proof(proj1(proj2(proj2 Graph)))as Room.
destruct(Ydru start caller last(Some(None,None))(strlit "state_mpt")(Var Local(strlit "addr3"))(panLang.Const(n2w 20))
body ls rt ret h hp out root sec live kinds(w2n h+16)
M B Sites Reached Enter Exec Handle Graph ltac:(lia)Room Paths)
as(next&r&more&ks&End&Safe&_).
exists next,r,more,ks;exact(conj End Safe).
Qed.
End Qamr.

Module Qams.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaWQ QaD Qag Qaf QJ Qac Qoe Qakz Qaa QN QaVG Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation Ydrw:=(Yh guestFn_cache_get_root).

Local Definition read_cached_root:prog 64:=
DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=
Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.

Local Example storage_root_frame_shape:
YckL=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]YckN.
Proof. reflexivity. Qed.

Local Example cache_root_frame_shape:
Ydrw=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.

Local Example storage_frame_decls:
FLOOKUP Yi(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(YFr,One)) /\
FLOOKUP Yi(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(YckL,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Ydrx {F}(s t:state 64 F)p r:
Ylx(fun _=>false)p=true ->code s=Yi ->
evaluate(p,s)=(r,t) ->Yl t=Yl s.
Proof.
intros Checked Code Run.
exact(YHX p Checked s t r Code Run).
Qed.

Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=
forall en fin ret,reached root start YFr en ->
evaluate(YFr,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.

Theorem Ydry {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=Yi ->
(forall a b,Yl b=Yl a ->P a ->P b) ->
optional_account_frame YckL s P ->
P s ->evaluate(YckL,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(YQ1 _ _ _ _ _ YckL s s t ret
ltac:(rewrite<-storage_root_frame_shape;apply reached_root)Run)
as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body(Frame s(set_locals ls(dec_clock s))eq_refl Own))as Keep.
pose proof(YP _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in*end.
pose proof(Ydrx z last YckN _ eq_refl C Tail)as Pure.
exact(Frame mid(YcQ s last(strlit "a"))Pure Keep).
Qed.

Theorem Ydrz {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=Yi ->
(forall a b,Yl b=Yl a ->P a ->P b) ->
optional_account_frame Ydrw s P ->
P s ->evaluate(Ydrw,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(YQ1 _ _ _ _ _ Ydrw s s t ret
ltac:(rewrite<-cache_root_frame_shape;apply reached_root)Run)
as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in*.
rewrite Code in Lookup.
pose proof(ProofBatch0063.Qakz.Ydic(strlit "htab_has")eq_refl vs body ls rt Lookup
(set_locals ls(dec_clock s))mid(Some(panSem.Return value))Code Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=Yi)by exact(YP _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>
set(q:=If guard left right)in*end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z(YcQ s u(strlit "has"))
(Ydrx z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached Ydrw s read_cached_root u).
{ change(reached Ydrw s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later(seq_right_run _ _ _ _ Guard)). }
pose proof(Ydrx z u q _ eq_refl CodeZ Guard)as G.
pose proof(YP _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(YQ1 _ _ _ _ _ Ydrw s u last ret Next Tail)
as(vs' &callee&ls' &rt' &result&post&fin&_&L&At&Body' &Later' &Tail' & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in*.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame YckL inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v(Yn _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(Ydry inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in*end.
pose proof(YP _ _ Code _ _ Later')as CodeNext.
exact(Frame post(YcQ s(YcQ u fin(strlit "r"))(strlit "has"))
(Ydrx next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End Qams.
