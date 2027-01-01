From Candidate Require Import ProofBatch0088 ProofBatch0084 ProofBatch0089 ProofBatch0059 ProofBatch0010 ProofBatch0035 ProofBatch0036 ProofBatch0021 ProofBatch0063 ProofBatch0006 ProofBatch0007 ProofBatch0054 ProofBatch0025 ProofBatch0057 ProofBatch0000 ProofBatch0011 ProofBatch0024 ProofBatch0013 ProofBatch0043 ProofBatch0062 ProofBatch0002 ProofBatch0045 ProofBatch0023 ProofBatch0003 ProofBatch0064 ProofBatch0004 ProofBatch0091 ProofBatch0078 ProofBatch0029 ProofBatch0081 ProofBatch0058 ProofBatch0080 ProofBatch0090 ProofBatch0082 ProofBatch0067 ProofBatch0056 ProofBatch0073 ProofBatch0077 ProofBatch0047 ProofBatch0012 ProofBatch0014 ProofBatch0022 ProofBatch0001 ProofBatch0019 ProofBatch0034 ProofBatch0018 ProofBatch0074 ProofBatch0026 ProofBatch0055 ProofBatch0065 ProofBatch0075 ProofBatch0046 ProofBatch0066 ProofBatch0005 ProofBatch0040 ProofBatch0070 ProofBatch0028 ProofBatch0009 ProofBatch0039 ProofBatch0037 ProofBatch0069 ProofBatch0008 ProofBatch0032 ProofBatch0072 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0060 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0053 ProofBatch0049 ProofBatch0030 ProofBatch0051 ProofBatch0044 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0061 ProofBatch0071 ProofBatch0083 ProofBatch0017 ProofBatch0079 ProofBatch0076 ProofBatch0086 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith Relations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module Q4s.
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
Import QP2 Qtl QSN QUo SiteTracker QF4 Qe0 QFr QeS QtL QjO QvD QAJ Qmt QCd QDD QZ Qap QaG Qaq Qes Qfa QQ Qae QN QT QJ Qtb QU Qac Qab Qaj Qeh Qag QaA QoD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg6W:=match YeJ with Seq(If _ c _)_=>c|_=>panLang.Skip end.
Definition Yg6X:=match Yg6W with Dec _ _ _(If _ _ b)=>b|_=>panLang.Skip end.
Definition Yg6Y:=match Yg6X with Seq _(Seq r _)=>r|_=>panLang.Skip end.
Example creation_set_retdata_shape:Yg6Y=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Proof. reflexivity. Qed.
Definition Yg6Z {F}(x u:state 64 F):= (exists a b c,evaluate(YiJ,x)=(None,a) /\evaluate(YVq,a)=(None,b) /\ evaluate(YqQ,b)=(None,c) /\evaluate(Yqd,c)=(None,u)) \/ (exists a y args body ls rt val z,evaluate(Ydt,x)=(None,a) /\evaluate(Yg6Y,a)=(None,y) /\ QJ.entry_call y(strlit "address_to_u256")args body ls rt/\ evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) /\u=set_var(strlit "av")val(set_locals(locals y)z)).
Lemma Yg6a {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ Yg6Z(set_var(strlit "empty")v ds)u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfsi e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
pose proof(Yl4(strlit "parent")YcH eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg6Z.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&Pa3&Ra3)];[notsite Here|].
destruct(call_leaf _ _ _ _ _ _ Ra3 Logic.I)as(_& ->).
exists a,y;eexists;exists body,ls,rt,val,z;split;[exact Ea|split;[exact Ey|split;[exact En|split;[exact Run|reflexivity]]]].
Qed.
Import Qs0 Qdb Qbq.
  Definition Yg6b:=fold_left YaEq(map strlit["bswap64";"u256_from_be";"address_to_u256"])no_reads.
Lemma Yg6c {F}:@read_env F Yg6b.
Proof. exact(Yp4 YaEq(@read_env F)(@YaEr F)_ _ Yh3). Qed.
Lemma Yg6d {F}(y z:state 64 F)args body ls rt val:code y=Yi ->QJ.entry_call y(strlit "address_to_u256")args body ls rt ->evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->memory z=memory y/\globals z=globals y.
Proof.
intros C(vs&_&Look&_)Run;rewrite C in Look.
assert(A:Yg6b(strlit "address_to_u256")=true)by(vm_compute;reflexivity).
pose proof(Yg6c _ A vs body ls rt Look(set_locals ls(dec_clock y))z _ C Run)as D.
exact(conj(f_equal fst D)(f_equal snd D)).
Qed.
  Lemma Yg6e {F}(a y:state 64 F)(parent ew:word 64):code a=Yi ->YF a parent ->YH parent ->FLOOKUP(globals a)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yg6Y,a)=(None,y) ->YfS9 a y parent/\YPM a y.
Proof.
intros C Ev Fr Emp E.
assert(K:YPM a y).
{ intros k I;refine(Yao k YfSN _(Yg6Y,a)C _ None y E).
- exact(proj1(forallb_forall _ _)(proj1 YfSR)k I).
- revert k I;apply(forallb_forall(fun k=>keeps_key k YfSN Yg6Y));vm_compute;reflexivity. }
split;[|exact K].
rewrite creation_set_retdata_shape in E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals a)(strlit "empty"))as[ve|]in Args;try discriminate Args.
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros w Hw;change(memory z w=memory a w).
lazymatch type of Run with evaluate(_,?en)=_=>exact(YdhO en z parent ew rv C Ev eq_refl Emp Fr Run w Hw)end.
Qed.
  Definition Yg6f:=Eval vm_compute in call_closure 5000[] (Qca.callees YcH).
Definition Yg6g f:=existsb(fun g=>bool_decide(g=f))Yg6f.
Lemma Yg6h {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(YcH,sn)=(r,mid) ->FLOOKUP(globals mid)(strlit "evm_empty")=FLOOKUP(globals sn)(strlit "evm_empty").
Proof.
intros C E;refine(Yao _ Yg6g _(YcH,sn)C _ r mid E);vm_compute;reflexivity.
Qed.
    Theorem Yg6i {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\exists hp,Yn mid hp/\w2n hp<=scratchStart) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yhs u parent/\Yd95 u parent.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg6a e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room&hp&Hp&Hpl).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yhs x parent)by(apply(YfsZ mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yss x parent prev)by exact(YfSg mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6h sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSc x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
destruct(YfSZ x u parent Px W K)as(Pu&Wu).
exact(conj(YKC _ _ _ K Evx)(conj Pu Wu)).
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydt _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6e a y parent ew(proj1 Ma)(YKC _ _ _ Ka Evx)Fr(YfSV _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6d y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfS9 x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfSF _ _ _ _(YfSD _ _ _ Pa)Wy a0 H0). }
assert(K:YPM x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfSU _ _ _ Ka Ky k I). }
destruct(YfSZ x w parent Px W K)as(Pu&Wu).
exact(conj(YKC _ _ _ K Evx)(conj Pu Wu)).
Qed.
Theorem Yg6j {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yss e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\exists hp,Yn mid hp/\w2n hp<=scratchStart) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->YF u parent/\Yhs u parent/\Yd95 u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yfsa e u q args rec parent prev hp ew M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
exact(Yg6i e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Q4s.
Module QbRR.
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
Import QP2 SiteTracker QF4 Qe0 QFr QeS QtL QjO QzB QvD QAJ Qmt QZ Qap Qaq QN QT QJ Qtb QU.
Import QUo QhD Qab.
Import QSN Q4s QCd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg6k {F}(e ds:state 64 F)(q:prog 64)(u:state 64 F):= (exists a b c,evaluate(YiJ,ds)=(None,a) /\evaluate(YVq,a)=(None,b) /\ evaluate(YqQ,b)=(None,c) /\u=c/\q=Yqd) \/ (exists a,evaluate(Ydt,ds)=(None,a) /\lreach(Yh guestFn_finish_child)e YuE a/\u=a/\q=Yqd).
Lemma Yg6l {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "set_retdata")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ Yg6k e ds q u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Yl4(strlit "kind")YcH eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfsQ sn mid gwz Test Message Create)as Same end.
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg6k.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[exact Pa1|split;[reflexivity|rewrite Eq;reflexivity]]].
Qed.
  Definition Yg6m {F}(x:state 64 F)(q:prog 64)(u:state 64 F):= (exists a b c,evaluate(YiJ,x)=(None,a) /\evaluate(YVq,a)=(None,b) /\ evaluate(YqQ,b)=(None,c) /\u=c/\q=Yqd) \/ (exists a,evaluate(Ydt,x)=(None,a) /\u=a/\q=Yg6Y).
Lemma Yg6n {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "set_retdata")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ Yg6m(set_var(strlit "empty")v ds)q u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfsi e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
pose proof(Yl4(strlit "parent")YcH eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg6m.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[reflexivity|rewrite Eq;reflexivity]].
Qed.
End QbRR.
Module QbRS.
Import QXe QUo QR9.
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
Import QN Qap QQ QaQ Qb2 QoL QrX QbD QA1 QBa Qas QbOs QZ QT QbOt QPW Qc8 QL9 Qey QfB QY5 Qct QtD Qdu Qb5.
Import QbRP QbRQ QhD SiteTracker QSN Qtl Qes QaG Qaq Qmt QjU Qac QU QEo Qfa.
Import Qae QtL QvD QbRR QDD QbF3 QSY QrV QaV Qb61 QJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yg6o {F}(head s:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ya9 s child rec ->Yju s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YX7 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence -> (forall q t args,lreach(Yh guestFn_finish_child)s q t ->YJ q(strlit "memcpy")args ->Yeu2 t args) /\ (forall q t args,lreach(Yh guestFn_finish_child)s q t ->YJ q(strlit "stack_push")args ->YF t parent/\Yhs t parent/\Yd95 t parent) /\ (forall q t args body ls rt r z,lreach(Yh guestFn_finish_child)s q t ->YJ q(strlit "set_retdata")args ->QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->Yah r ->handled_child_return(set_locals ls(dec_clock t))body r).
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor.
pose proof Stack as(Ev&Cur& (ew&Empty) &PS).
pose proof Link as(Par&_&Tag&_).
assert(Word:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Par).
assert(Placed:Yhs s parent).
{ destruct PS as(b&sp&cap&fp&top&_&_&_&_&_&_&_&S&T&H&I&J).
destruct Saved as(b' &sp' &cap' &A&B&D&E&F1&F2&F3).
exists b',sp',cap',fp,top;repeat split;try tauto;lia. }
assert(Room:Yss s parent previous)by(left;exact(proj1 SO)).
destruct(proj1(proj1 Gs))as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(R:YH child/\YqF s child).
{ destruct Joint as(_& (ev&rc&a&b&Fc&_&_& (V&_) & (h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&Rows) &L) &_).
unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
destruct(YWl s h bound child msg old fresh warm a b _ W Group Rows L)as(_&TA&TB).
split;[exact Fc|right;exists h,a,b;split;[unfold YfF in*;tauto|change(w2n h<=scratchStart)in Hi;exact(N.le_trans _ _ _ Hi(proj1 Fc))]]. }
pose proof(Yfsp s child parent M Ev(proj1 R)Fr ltac:(lia)(proj2 R))as Roll.
assert(Merge:forall ds a,lreach(Yh guestFn_finish_child)s YeJ ds ->memory ds=memory s ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals s)k) ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart).
{ intros u v Ds Mem Act Keys0 Run.
pose proof(Yg6T s u rec parent previous kind message Cur Link Kind Ds)as Frame.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Ch:Ya u(strlit "child")child)by(unfold Ya;rewrite(YW2 s u Ds);exact Ev).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Ds))as Mu.
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
destruct(YfzP head u v child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Run)as(Gv&_&Fields).
destruct(proj1(proj1 Gv))as(h&_&_&_&Ptr&_&Hi&_).
split;[exact Fields|exists h;exact(conj Ptr Hi)].
}
split.
{ intros q t args Reach Here.
refine(Yg6R s t q args rec parent M Cur Par Fr(Yg6S s parent rec SO Buf)_ Reach Here).
intros ds arm u len D Mem Evd Which Run Scope Size Pos RoomSize.
exact(Yfsm s rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge ds arm u len parent rec D Mem Evd Which Run Scope Size Pos Cur RoomSize). }
split.
- intros q t args Reach Here.
refine(match Yfsb s t q args rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge Reach Here with|or_introl Bad=>False_rect _(Yg6V s rec kind Cur Tag Kind Bad) |or_intror Good=>Good end).
- intros q t args body ls rt r z Reach Here Enter Run Flow.
destruct(Yg6l s t q args Reach Here)as[Bad|(ds&Ds&Mem&Act&Keys&Prefix)].
{ exact(False_rect _(Yg6V s rec kind Cur Tag Kind Bad)). }
pose proof(Act rec parent Cur Word)as Ed.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Ds))as Md.
assert(Keep:YF t parent/\parent_fields ds t parent).
{ destruct Prefix as[(a&b&c&Ea&Eb&Ec& -> &_)|(a&Ea&_& -> &_)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
pose proof(YI _ _ _ _ Ea Md)as Ma.
pose proof(pre_keys YiJ _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(pre_keys Yo9 _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YKC _ _ _ Ka Ed)as Ae.
exact(conj(YKC _ _ _ Kc Ae)(YfSE _ _ _ _(Roll ds a Ds Mem Ed Keys Ea) (YfSH a c parent None(proj1 Ma)Ae Fr Acc))).
- exact(conj(YKC _ _ _(pre_keys Ydt _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)Ed) (proj1(Merge ds a Ds Mem Ed Keys Ea))). }
destruct Keep as(Et&Ft).
assert(Zero:Yl t parent 216=panSem.Word(n2w 0)).
{ rewrite(Ft 216 ltac:(cbn;tauto));unfold Yl;rewrite Mem;exact(proj1 SO). }
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Reach))as Mt.
destruct(YfVd t args body ls rt(proj1 Mt)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock t))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 Mt)Run). }
destruct(N.eq_dec(w2n nv)0)as[Z|NZ].
+assert(nv=n2w 0)by(rewrite<-(n2w_w2n nv),Z;reflexivity);subst nv.
eapply clear_retdata_case;[exact Et|exact Fr|exact Ln].
+eapply grow_retdata_case with(ev:=parent)(len:=nv)(cap:=n2w 0);[exact Et|exact Fr|exact Ln| |change(0<w2n nv);lia].
exact(YWg en parent 216 _ Mt Fr Et ltac:(cbn;tauto)Zero).
Qed.
End QbRS.
Module Q7Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QbQ QZ Qgk QaG QaH QJ Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QeG Qam Qcs QaV Qjc QcG Qby Qae Qad Q2V QRp QcK Q6P Q9m Qb5x Q98 QpT Qakt Qaks QU4 QzW Qk2 QbX QdF QbQ Qka.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yg6p(call z:state 64 F)ev len cap rv:mapped call ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YF call ev ->YH ev ->Ya call(strlit "n")len ->eval call(Ybc(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->reg call ->exists dst,Yl z ev 144=Word dst/\Yl z ev 216=Word len/\ YeuP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns z dst(w2n len) /\ reg z/\(forall a,watch a ->memory z a=memory call a).
Proof.
intros M Owned Room Before Ev Fr Arg Cap Grow Run Reg.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yrv ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(YdfO call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydef call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydeb hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity|unfold top,Ydeb,Yac;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
exists hp;split;[exact Destination|split;[exact Capacity|split]].
- refine(YeuS call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top(w2n len)M Reg Owned Frame ltac:(lia)_ _);now rewrite Keys,FLOOKUP_UPDATE.
- split;[refine(YhJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE|].
intros a A;apply Keep;pose proof(Fits _ _ Owned);pose proof(Before a A);lia.
Qed.
Definition Yg6q(call:state 64 F)ev:=Yl call ev 216=Word(n2w 0) \/exists dst cap,Yl call ev 144=Word dst/\Yl call ev 216=Word cap/\ YeuP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Lemma Yg6r(call:state 64 F)ev(len cap:word 64):mapped call ->YF call ev ->YH ev ->Yg6q call ev ->eval call(Ybc(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybc(strlit "ev")144)=Some(ValWord dst) /\ YeuP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Proof.
clear watch;intros M Ev Fr[Zero|(dst&saved&D&C&A)]Read NZ Fits.
- rewrite(QSY.YWg call ev 216 _ M Fr Ev ltac:(cbn;auto)Zero)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
- rewrite(QSY.YWg call ev 216 _ M Fr Ev ltac:(cbn;auto)C)in Read.
injection Read as<-;exists dst;split;[exact(QSY.YWg call ev 144 _ M Fr Ev ltac:(cbn;auto)D)|exact A].
Qed.
Theorem Yg6s(x z:state 64 F)args body ls rt r ev:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YF x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(forall len cap,Ya call(strlit "n")len ->eval call(Ybc(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybc(strlit "ev")144)=Some(ValWord dst) /\ YeuP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->evaluate(body,call)=(r,z) ->Yah r ->step call z.
Proof.
intros M Owned Room Before Ev Fr(empty&Empty)Enter call Reuse Run Flow.
pose proof(YF6 x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ypj(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QzW.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfI val Shape)as(len& ->).
destruct(YcD x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yrv ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(decide(len=n2w 0))as[->|Nonzero].
- destruct(Y9C call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(Yetx _ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Owned Room Before _ Run).
split;[intros;now rewrite G|intros a Low;exact(W a(Away a Low))].
- destruct(YEV call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(YeuR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call z ev dst cap len rv M Room Before Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run). }
intros Reg;destruct(Yg6p call z ev len cap rv M Owned Room Before Ev Fr Arg Cap Grow Run Reg)as(dst&_&_&_&Result);exact Result.
Qed.
End Retdata.
End Q7Q.
Module QbRT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQr QcG QkS QQ Qae QJ Qab QU Qby QT Qad.
Open Scope N_scope.
Import Qb9J Qb9I Qse Qbo.
Theorem Yg6t {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:let reg:=fun st=>YbK st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 -> (forall en fin hp ret,reached YEq s(Yh guestFn_set_code)en ->Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->w2n hp+w2n n<=w2n Yy ->Yn s hp ->Yf2A s en hp ->reg en ->evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->reg fin/\forall a,watch a ->memory fin a=memory en a) ->evaluate(YEq,s)=(r,t) ->YaX r ->reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf25 s t err(proj1 M)Run). }
2:{ exfalso;refine(YdNu _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf2C s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr(YhJ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec)as(Rt&W).
split;[exact(YgR fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QbRT.
Module QbRU.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Q9S Qaj QAH.
Theorem Yg6u {F}(s t:state 64 F)child ret:Ya s(strlit "child")child ->evaluate(Yh guestFn_create_finish,s)=(Some(panSem.Return ret),t) ->exists n(x u:state 64 F),Yl s child 128=panSem.Word n/\FLOOKUP(locals x)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\w2n n<=65536/\Ya x(strlit "n")n/\code x=code s/\memaddrs x=memaddrs s/\Yx x=Yx s/\Yx u=Yx t/\reached(Yh guestFn_create_finish)s YcRm x/\evaluate(YcRm,x)=(Some(panSem.Return ret),u).
Proof.
intros Kid Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(codeval&z&ReadCode&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nval&u&Read&Checks& ->).
lazymatch type of Checks with evaluate(Seq ?p ?q,?st)=_=>pose proof(YcRk p q st u ret eq_refl Checks)as Later;set(x:=st)in Later end.
assert(Reached:reached(Yh guestFn_create_finish)s YcRm x).
{ pose proof(reached_root(Yh guestFn_create_finish)s)as P.
destruct(YbO9 _ _ _ _ _ _ _ _ _ P Run)as(v&end1&V1&P1&E1&_);rewrite ReadCode in V1;injection V1 as<-;rewrite Body in E1;injection E1 as<-.
destruct(YbO9 _ _ _ _ _ _ _ _ _ P1 Body)as(v&end2&V2&P2&E2&_);rewrite Read in V2;injection V2 as<-.
lazymatch type of Checks with evaluate(Seq ?a ?b,?st)=_=>pose proof(YcRl a b st u ret eq_refl Checks)as G;pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run a b st st G))as P3 end.
lazymatch type of Later with evaluate(Seq ?a ?b,x)=_=>pose proof(YcRl a b x u ret eq_refl Later)as G2;exact(reached_child _ _ _ _ _ _ P3(seq_right_run a b x x G2))end. }
assert(V:FLOOKUP(locals x)(strlit "n")=Some nval)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Later;cbn[evaluate_body]in Later;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Later.
cbn[evaluate_body eval]in Later;rewrite V in Later;destruct nval as[[n]| | ];try discriminate Later.
cbn[ValWord word_cmp]in Later;rewrite word_lo_w2n in Later;change(w2n(n2w 65536:word 64))with 65536 in Later.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
- cbn iota in Later;rewrite(evaluate_eqn(Raise _ _))in Later;cbn[evaluate_body eval]in Later;destruct(FLOOKUP _ _)in Later;try destruct(_&&_)%bool in Later;discriminate Later.
- exists n,x,u;split.
2:{ split;[unfold x;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|]. split;[exact Small|split;[exact V|repeat split;try reflexivity;try exact Reached]].
cbn iota in Later;rewrite(evaluate_eqn panLang.Skip)in Later;exact Later. }
lazymatch type of Read with eval ?st _=_=>assert(K:Ya st(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid);exact(YlY _ _ _ _(QU.Ybj st _ _(n2w 128)K)Read)end.
Qed.
End QbRU.
Module QbRV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qaa Qap Qad Qby Qae QJ QQ QG QN QT QbI QHK Qw3 QRj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yg6v {F}(x t:state 64 F)f args body ls rt r frame hp:let call:=set_locals ls(dec_clock x)in mapped x ->YF x frame ->YH frame ->YqE f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->Yn call hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame call t hp hp/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals call)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals call)(strlit "bal_idx_accts").
Proof.
intros call M Active Fr Fee Enter Run Ptr A Cap.
pose proof(Yeod x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yh0 body call a(proj1 M)(YUW x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- constructor;[exact Ptr|exact Top|exact A|exact(conj(N.le_refl _)Cap)|apply G|apply G|exact D|exact B|exact Low];cbn;auto.
- split;apply G;unfold dispatch_names;cbn;intuition congruence.
Qed.
End QbRV.
Module QbRW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qaw5 QaG Qap QRj QcG Qby Qae QJ QQ QG QT QN Qbt QdF Qak QaV QdX Qa4 ProtectedGlobal Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yg6w f:=f=strlit "refill_frame_state_gas" \/f=strlit "frame_halt".
Theorem Yg6x {F}(s t:state 64 F)f args p ls rt child r:mapped s ->Yg6w f ->QJ.entry_call s f args p ls rt ->YH child ->YF s child ->let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->Yah r ->forall h,Yn en h ->w2n h<=w2n Yy ->alignment.aligned 3 h ->table_heap_frame en t h h/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts").
Proof.
intros M Names Enter Fr Ev en Run Flow h Ptr Max Al.
destruct(YcD s t f args p ls rt r(proj1 M)ltac:(destruct Names as[->| ->];vm_compute;reflexivity)Enter Run Flow)as[v ->].
assert(Check:Yeoc p=true/\forall a,w2n a+8<=w2n h ->memory t a=memory en a).
{ destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
split;[vm_compute;reflexivity|intros a Low].
destruct(YEV en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YEV en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
apply(Yayd en t child left spill v Ev L S Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia].
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(err&_&Err& ->).
split;[vm_compute;reflexivity|intros a Low].
destruct(YEV en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YEV en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(Yaye en t child spent left err v Ev Err S L Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia]. }
destruct Check as(G&Words);unfold Yeoc in G;rewrite forallb_forall in G.
assert(Globals:forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k).
{ intros k K;exact(YbU k _(YbM k 4)p(G k K)en t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[constructor|split];try assumption;try(apply Globals;cbn;tauto).
- unfold Yn;rewrite Globals by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Max).
Qed.
End QbRW.
Module QbRX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT Qgk.
Open Scope N_scope.
Import Parameters.
Import Qab QJ QbK Qdx Qbo QaV.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
  Lemma Yg6y(Q:state 64 F->Prop)f args tag key h:tag=strlit "EvmErr" -> (forall s body ls rt r z,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z) ->Yez root start P h ->forall s r t,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->evaluate(panLang.Call(Some(None,Some(tag,(key,h))))f args,s)=(r,t) ->YaX r ->P t.
Proof.
intros Tg Fn Hp s r t At Live Tag E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(same u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(same u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Flow)as Before.
match goal with|-P ?z=>exact(same u z eq_refl Before)end.
Qed.
End Handled.
End QbRX.
Module QbRY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbRW QcZ QJ QT QN QcK Qa4 Qij QaG Qam QaK QQ QG Qac Qby Qae Qap Qad Qaw5 Qbo QaV QbP Qyx ProtectedGlobal QU.
Open Scope N_scope.
Definition Yg6z:=match Yjy with|Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq(panLang.Call(Some(None,Some(_,(_,h))))_ _)_))))_)_=>h|_=>panLang.Skip end.
Definition Yg70:=map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt"].
Definition Yg71:=check_name(strlit "ev")(check_name(strlit "ev")(YHB(strlit "ev"))(strlit "ceil32"))(strlit "words_of").
Example deposit_keeps_ev:forallb(fun f=>call_global_check(strlit "ev")(enabled Yg71)(Ypj f))Yg70=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg72 {F}(s t:state 64 F)f args p ls rt child r:code s=Yi ->List.In f Yg70 ->QJ.entry_call s f args p ls rt ->YF s child ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YF t child.
Proof.
intros C Member Enter Active Run;pose proof deposit_keeps_ev as Check;rewrite forallb_forall in Check.
pose proof(YF6 s f args p ls rt C Enter)as Eq.
unfold YF;rewrite(YbU _ _(@YbAi F _ _ _(@YbAi F _ _ _(Yoh _)))p ltac:(rewrite Eq;apply Check;exact Member) (set_locals ls(dec_clock s))t r C Run);exact Active.
Qed.
Definition Yg73:=panLang.Store(YfP(strlit "ev")120)(Var Global(strlit "evm_empty")).
Definition Yg74:=panLang.Store(YfP(strlit "ev")128)(Const(n2w 0)).
Definition Yvl f args:prog 64:=panLang.Call(Some(None,None))f args.
Example deposit_handler_shape:Yg6z=Seq(Yvl(strlit "state_restore")[Var Local(strlit "snapshot")]) (Seq(Yvl(strlit "refill_frame_state_gas")[])(Seq(Yvl(strlit "frame_halt")[Var Local(strlit "err")]) (Seq Yg73 Yg74))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yg75 {F}(s t:state 64 F)q frame h r:mapped s ->YF s frame ->YH frame ->YiN s(strlit "evm_empty") ->Yn s h ->alignment.aligned 3 h ->w2n h<=w2n Yy -> (q=Yg73 \/q=Yg74) ->evaluate(q,s)=(r,t) ->YaX r ->table_heap_frame s t h h/\globals t=globals s.
Proof.
intros M Child Fr(empty&Empty)Hp Al Max Kind E Flow.
assert(Norm:r=None).
{ destruct r as[res|];[|reflexivity];destruct res;cbn in Flow;try contradiction;destruct Kind as[->| ->];unfold Yg73,Yg74 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E. }
subst r;assert(Store:exists off val w,off<=200/\q=panLang.Store(YfP(strlit "ev")off)val/\eval s val=Some(ValWord w)).
{ destruct Kind as[->| ->];[exists 120, (Var Global(strlit "evm_empty")),empty|exists 128,(Const(n2w 0)),(n2w 0)];repeat split;try lia;assumption. }
destruct Store as(off&val&w&Bound& -> &Read).
destruct(YeTd s t _ _ E)as(_&G&_);split;[|exact G].
destruct(YbT s t _ _ _ _(YdQ s _ frame off Child)Read E)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);constructor;try assumption.
- unfold Yn;now rewrite G.
- exact(conj(N.le_refl _)Max).
- now rewrite G.
- now rewrite G.
- intros a A;apply Keep;apply(heap_away_child frame a Fr);[change(w2n Yy)with scratchStart in Max;lia|exact Bound].
Qed.
Import QUz QbK Qdx Qaj Qab Qaq QGV.
Definition YFA:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yg6z)))) (strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")].
Import QbRX.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YF s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:YiN start(strlit "evm_empty")).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->YJ q f args ->forall s p ls rt r z,reached root start q s ->P s ->YF s child -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Lemma Yg76 q f args:List.In f Yg70 ->YJ q f args ->forall s p ls rt r z,reached root start q s ->live s -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg72 s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg6w f).
{ unfold Yg6w;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg6x s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H A I(same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma Yg77 f args:f<>strlit "create_finish" ->List.In f Yg70 ->Yez root start live(Yvl f args).
Proof.
intros NotFinish Member;refine(Y3E root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YF;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(Yg76 q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[Yvl Yfm local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma Yg78 q:(q=Yg73 \/q=Yg74) ->Yez root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg75 s t q child h r Ms Ev Fr(Yse _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|now rewrite G|exact Ps]|unfold YF;now rewrite G].
Qed.
Theorem Yg79:forall s r t,reached root start YFA s ->live s ->Ya s(strlit "msg")message ->evaluate(YFA,s)=(r,t) ->YaX r ->live t.
Proof.
assert(SameLive:forall s t,Yj t=Yj s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YF(Yj t)child);rewrite E;exact A. }
unfold YFA;apply(Yg6y root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(Yg76 YFA(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbND.
+apply Yg77;[discriminate|cbn;tauto].
+apply Yg77;[discriminate|cbn;tauto].
+apply Yg77;[discriminate|cbn;tauto].
+apply Yg78;now left.
+apply Yg78;now right.
Qed.
End Catch.
End QbRY.
Module QbRZ.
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
Import Qbp QaX Qcs Qef.
Import Qcf QUj ProtectedGlobal Qa4.
Definition Yg7A:=List.map strlit["charge_state_gas";"charge_gas";"add_sat"].
Definition Yg7B:list N:=[64;72;184;192].
Example deposit_helpers_checked:forallb(YbOV(Ydz Yg7A)Yg7B)Yg7A=true/\ forallb(preserves_key(strlit "ev")4)Yg7A=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbRZ.
Module QbRa.
Import QbRU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qap Qad Qby Qae QJ QQ QN QT QHK Qw3.
Import QbRV QbRY QQr Qaj QbRZ Qac Qcf ProtectedGlobal QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qbj QB3 QAH Qa1 QaN6 Qbk Q8M QU QaA Qtb.
Import extra.
Local Opaque evaluate Yi.
Section Return.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Local Lemma Yg7C(s t:state 64 F)f args:mapped s ->YF s child ->YqE f=true ->evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->P s ->P t/\YF t child.
Proof.
intros M A Fee Run Ps;destruct(Ydh s t None f args Run)as(b&ls&rt&v&z&Enter&E&Last&_).
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg6v s z f args b ls rt _ child h M A Fr Fee Enter E Ptr Al Max)as(H&Ac&Ix).
pose proof(Transfer en z h M H Ac Ix(Move s en M eq_refl eq_refl eq_refl Ps))as Pz.
split.
- apply(Move z t(YI _ _ _ _ E M));[exact(f_equal(@Yx F)Last)|exact(f_equal(@memaddrs _ _)Last)|exact(f_equal(@be _ _)Last)|exact Pz].
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Member:Ydz Yg7A f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YF;rewrite(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Last:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals z)(strlit "ev")).
rewrite(YA1 _ _(proj2 deposit_helpers_checked)f Member vs b ls rt L en z _(proj1 M)E);exact A.
Qed.
Theorem Yg7D(s t:state 64 F)ret:mapped s ->YF s child ->P s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists n c last,reached body s YEq c/\Ya c(strlit "n")n/\w2n n<=65536/\ FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\YF c child/\P c/\evaluate(YEq,c)=(Some(panSem.Return ret),last) /\ (P last ->P t).
Proof.
intros M A Ps Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0&z0&Read0&_).
destruct(YcQ7 s 120 v0 Read0)as(kid&Kid).
destruct(Yg6u s t kid ret Kid Run)as(n&x&u&_&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Move s x M Same Dx(Qbk.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcRm in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbTT(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:P a)by(exact(Move x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest a _ _(YnG q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest b _ _(YnG q eq_refl)Fees')as(c&Bank&Install)end.
pose proof(Yg7C a b(strlit "charge_gas")_ Ma Aa eq_refl Reg Pa)as(Pb&Ab).
pose proof(Yg7C b c(strlit "charge_state_gas")_(YI _ _ _ _ Reg Ma)Ab eq_refl Bank Pb)as(Pc&Ac).
assert(Visit:reached body s YEq c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Yl4(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Yl4(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj McSlot(conj Ac(conj Pc(conj Install _))))))).
intro Pl;destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Dl&_&Bl&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
apply(Move last t(YI _ _ _ _ Install Mc));[exact(eq_sym End)| | |exact Pl].
- rewrite Dt,Dl;exact(eq_sym(proj2 Mc)) || (rewrite(proj2 Mc),(proj2 M);reflexivity).
- rewrite Bt,Bl;exact(eq_sym(Qbk.reached_byte_order _ _ _ _ Visit)).
Qed.
End Return.
End QbRa.
Module QbRb.
Import QbI QHK QZ Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qaa Qap Qad Qby Qae QJ QQ QN QT QbI QHK Qw3.
Import QbRV QbRY QUz Qaj Qbf QbRZ Qac Qcf Qbo ProtectedGlobal QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qb9I Qdx.
Import extra.
Local Opaque evaluate Yi.
Definition Yg7E(child a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w.
Lemma Y1L child:YH child ->Yg7E child(child+n2w 112)%w.
Proof.
intros Fr off[<-|[<-|[<-|[<-|[]]]]];intro Eql;apply(f_equal w2n)in Eql;destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top;rewrite !Yq in Eql by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Let live(x:state 64 F):=P x/\YF x child.
Local Lemma lift x y:mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B(Px&Ev);split;[exact(Move x y M H D B Px)|unfold YF;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=Yfm(arithmetic_read_only(arithmetic_reader 5))YqE p.
Lemma Yg7F(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") -> (forall a,Yg7E child a ->memory y a=memory x a) ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaX r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(Y3E p x live _ _ p M lift _ _ Check x r z(reached_root _ _)L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(lift s t Ms(YdJ _(Yb3 5)q Test s t res(proj1 Ms)Run)D B Ps).
- intros q f args Fee Here s b ls rt res t At(Ps&Ev)Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg6v s t f args b ls rt res child h Ms Ev Fr Fee Enter Run Ptr Al Max)as(H&A&I).
assert(Cells:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory en a).
{ intros a Away;exact(Yh0 b en a(proj1 Ms) (YUW s _ _ _ _ _ child a(proj1 Ms)Ev Away Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 Ms)Enter)res t Run). }
split;[exact(TransferMessage en t h Ms H A I Cells(Move s en Ms eq_refl eq_refl eq_refl Ps))|].
destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
assert(Member:Ydz Yg7A f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YF;rewrite(YA1 _ _(proj2 deposit_helpers_checked)f Member vs b ls rt Look en t res(proj1 Ms)Run);exact Ev.
Qed.
Lemma Yg7G(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->Yl y child 112=Yl x child 112 ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaX r ->live z.
Proof.
refine(Yg7F _ p);intros x y hp M H A I Cells;apply(TransferMessage x y hp M H A I).
exact(Cells _(Y1L child Fr)).
Qed.
Lemma Yg7H p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaX r ->live z.
Proof. apply(Yg7G(fun x y hp M H A I _=>Transfer x y hp M H A I)). Qed.
Local Definition caught(p:prog 64):=forall(s t:state 64 F)err,mapped s ->live s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(YI _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M(lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(Yg7H p Check s _ u M L Run eq_refl)).
- exact(Next u t err(YI _ _ _ _ Run M)(Yg7H p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@Y58 F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look(set_locals ls(dec_clock s))z o(proj1 M)B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Bt&_).
assert(Keep:forall u:state 64 F,Yx u=Yx z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M(eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(YI _ _ _ _ B M).
eapply(Move u);[exact(YI _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me(Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep(empty_locals z)eq_refl eq_refl eq_refl)).
Qed.
Theorem Yg7I:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(Yb3 5(strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(Yf25 s t err(proj1 M)E).
Qed.
End Caught.
End QbRb.
Module QbRc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG QQr QbRT QbRa QbRb QU QcG QQ Qae QJ Qaj QY QaU Qby QaV QT Qap Qad Qb9J Qac.
Open Scope N_scope.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yg7J:=forall site x fin hp len v,reached(Yh guestFn_create_finish)entry YEq site ->reached YEq site(Yh guestFn_set_code)x ->Yn site hp ->Yf2A site x hp ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->lower<=clock fin ->reg x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->reg fin/\forall a,watch a ->memory fin a=memory x a.
Theorem Yg7K(last:state 64 F)child r:mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YF entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yg7J) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Owned Room Before Active ChildPlaced Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(P0:P entry)by(exact(conj Init(fun _ _=>eq_refl))).
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Yg7D P child ChildPlaced Move Heap Transfer entry last ret M Active P0 Run)as(len&site&done_&Path&Narg&Small&_&_&At&Exec&Close).
apply Close.
destruct(Yg6t site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M Path)Owned Room Before Narg Small ltac:(intros x fin hp v Step Code Len Range Ptr Addr Rx Ex;pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Path Step))as T;rewrite Run,Ex in T;cbn[snd]in T;exact(Publish ret eq_refl site x fin hp len v Path Step Ptr Addr Code Len Small Range ltac:(lia)Rx Ex))Exec I(proj1 At))as(R&W).
exact(conj R(fun a K=>eq_trans(W a K)(proj2 At a K))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg7I P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
End QbRc.
Module Q8i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QU QQ QT QN Qa4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbEB Qb4u QcG Q6P QaQ Qm5 Qat Qau QjU Qb2 QdO QeB Qae QJ Qao Qay Qap Qb5.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yg7L:=owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ exists child h account storage,Ya call(strlit "child")child/\YH child/\ YfF call h child account storage/\Ybi call child msg/\ let write:=fun a=>YE8 account a \/YE8 storage a in YiR watch write/\ (forall hp parts records zones,YcW call hp dir parts records zones ->forall b len,YeW call hp dir parts records zones b len ->forall a,YD b len a ->~write a) /\ (forall hp ix,Yn call hp ->FLOOKUP(globals call)(Yag false)=Some(ValWord(Yo ix)) ->YaB call hp ix ->forall b len,YV ix b len ->forall a,YD b len a ->~write a).
Theorem Yg7M z rv:mapped call ->Yg7L ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M(Bs&Tx&Msg&ch&h&ac&sk&Ch&Fr&Access&Links&Watch&Directory&Index)Run(Tables&Catalog).
destruct(Yaz YA(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfRA call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)as(_&Post&_&Write&hp&old&fresh&Layout&Cold).
split;[split;[exact Post|]|intros a W;apply Write;exact(Watch a W)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yerg call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp old fresh[ac;sk]M Catalog Layout Cold _ Dom Byte _ _).
- intro key;refine(YbU key _(YbM key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity.
- intros ps rs zs D b len Piece a C;apply Write;exact(Directory hp ps rs zs D b len Piece a C).
- intros ix Name Ready b len S a C;apply Write;exact(Index hp ix(proj1 Layout)Name Ready b len S a C).
Qed.
End Rollback.
End Q8i.
Module Qvs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qdx Qbf Qab QJ.
Import QpI SiteTracker.
Import Parameters.
Import QSu QRp QbQ QN QT ProtectedGlobal Qas Qbf Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT QN Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import QbQ.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import list.
Import alist.
Import QT QN QbQ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import extra.
Import Qhh Qvj QbQ SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
  Definition parent_watch(parent prev a:word 64):=YPS parent prev a \/exists i,List.In i[8;24;32;40;232;112] /\a=(parent+n2w i)%w.
Definition YOp {F}(fin z:state 64 F)parent prev:=(forall a,parent_watch parent prev a ->memory z a=memory fin a) /\empty_word z.
  End Qvs.
Module QbRd.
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
Import QaG QJ QN QT Qap Qaa Qcf QQ ProtectedGlobal Qag Qf2 QdF QcK Qbf QdG Qfc Qk2 QzW Qrv Qeh Qcu SiteTracker QcI QoD QaV.
Import panSem.
Import Qk2 QsK Qc0 Qdx QG QpI.
Import QSu QRp QyS QaV QaG QN QT QQ ProtectedGlobal Qas Qcf Qrv QoD Qbf Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qf2 Qag Qeh QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT QN Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qaa.
Import Qcf RunInvCont.
Import SiteEm QiZ Qeh PlacedSites Qs9 HandlerFam3 Qvw Qag CoreSites2 Qrv Qs1 Qf2 QaV Qc0 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI.
Import alignment.
Import alist.
Import QG QT QN QQ Qgk QaG QaH QJ Qa3 QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QaZ QeG Qag Qcs QaV Qjc QcG Qby Q2V QRp Qcf QcI Qrv QoD QcK.
Import QdF.
Import extra.
Import QoD QcI Qrv SiteTracker.
Import QRp Qvs Qeh Qvj Qs1.
Open Scope N_scope.
Definition Yg7N:list N:=[8;24;32;40;232;112].
Definition Yg7O(o c:N):bool:=forallb(fun w=>(w+8<=?o) ||(o+8*c<=?w))Yg7N.
  Fixpoint ev_stores_avoid(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid se a&&ev_stores_avoid se b|While _ b=>ev_stores_avoid se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid(srem key se)b|Store dst value=>match Ykr dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?280) &&Yg7O(w2n offset)count|None=>false end end|_=>true end.
Local Lemma Yg7P {F} p(s:state 64 F)q u se:ev_stores_avoid se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid]in Check.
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
Local Lemma Yg7Q {F} root(start s:state 64 F)se p:ev_stores_avoid se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg7P a u b t se' Ok Exact Edge).
Qed.
Theorem Yg7R {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid se root=true ->sok se start ->lreach root start(Store dst value)s ->Ykr dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=280/\forall i,List.In i Yg7N ->i+8<=w2n offset \/w2n offset+8*LENGTH(flatten v)<=i.
Proof.
intros Check Shape At Offset Value.
destruct(Yg7Q root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydhe se' s value v count Exact Value Size).
apply andb_true_iff in Test as(Fit&Av);split;[apply N.leb_le;exact Fit|].
intros i I;unfold Yg7O in Av;pose proof(proj1(forallb_forall _ _)Av i I)as Ai.
apply orb_true_iff in Ai as[A|A];apply N.leb_le in A;[left|right];exact A.
Qed.
Lemma Yg7S(ev:word 64)k i ws:YH ev ->k+8*N.of_nat(length ws)<=280 ->i<280 -> (i+8<=k \/k+8*N.of_nat(length ws)<=i) ->misses_words(ev+n2w i)%w(ev+n2w k)%w ws.
Proof.
intros R;destruct(Yuu ev R)as(Hi&Lo);revert k;induction ws as[|w ws IH];intros k Fit Small Out;[exact Logic.I|].
cbn[misses_words length]in*;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq;try(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.
Local Opaque evaluate Yi.
Example helpers_watch_checked:forallb(fun f=>YeU f&&YnL f&&ev_stores_avoid(params f)(Ypj f) &&checked_frame_control Yets(arithmetic_reader 5)(Ypj f) &&globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")3)(Ypj f))Yetr=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg7T(child prev parent a:word 64):YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n child+280<=w2n a.
Proof.
intros(Lp&Hp&_)Gc Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);lia.
Qed.
  Theorem Yg7U {F}(fin x z:state 64 F)f args body ls rt r cur child parent prev:Ydz Yetr f=true ->mapped x ->YF x cur ->(cur=child \/cur=parent) ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->YOp fin x parent prev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros Pick M Ev Which FrC FrP Gc Gp(W&Em)Enter Run Flow.
apply existsb_exists in Pick as(g&In&Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_watch_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet&Active) &Avoid) &Checked) &EmptyK).
pose proof(YF6 x f args body ls rt(proj1 M)Enter)as Name;rewrite<-Name in Avoid,Checked,EmptyK.
destruct(YcD x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(en:=set_locals ls(dec_clock x))in*.
split.
- intros a A;rewrite<-(W a A);change(memory z a=memory en a).
set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(Y2S body en P(proj1 M)Yets(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+intros q u name actual p locals sh At Here Read(vs&Args&Look&Tick)t v Body Word.
pose proof(Ydb body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(Yb3 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+intros q Good u t o At E End Word;destruct q;cbn[Yets]in Good;try discriminate Good.
destruct(Ykr e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[exact Word|].
refine(eq_trans _ Word);refine(YEB _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(YCw _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(Yaf _ _ Closed body en _ _(proj1 M)Keep(Y8 _ _ _ _ At)))as G.
rewrite(Yd9U u e k cur dst Off(eq_trans G Ev)Dst).
destruct(Yg7R body en u(params f)e e0 k val Avoid(QzW.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val)as(Fit&Av).
rewrite LENGTH_length in Fit,Av.
destruct Which as[-> | ->].
*apply(YcMo child a(w2n k)(flatten val)FrC Fit);right;exact(Yg7T child prev parent a FrP Gc Gp A).
*destruct A as[Obs|(i&I& ->)].
-- apply(YcMo parent a(w2n k)(flatten val)FrP Fit);exact(YdzQ parent prev a Gp(proj1 Obs)).
-- apply(Yg7S parent(w2n k)i(flatten val)FrP Fit);[destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia|exact(Av i I)].
- pose proof(globals_check_sound(strlit "evm_empty")_(Yuj(strlit "evm_empty")3)body EmptyK en z _(proj1 M)Run)as Ge.
destruct Em as(w&Ew);exists w;rewrite Ge;exact Ew.
Qed.
End QbRd.
Module QbRe.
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
Import Qbt QJ QN QT Qap Qcf QQ ProtectedGlobal Qf2 QdF QcK Qk2 SiteTracker QaV QBE.
Import panSem.
Import Qk2 Qdx QG QpI.
Import QSu QPs QRp QaV QN QT QQ ProtectedGlobal Qas Qcf Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qf2 QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT QN Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qcf RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qf2 QaV Qbt SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs QaV Qjc QcG Qby Q2V QRp Qcf QcK QPs.
Import QdF.
Import extra.
Import QPs SiteTracker.
Import Qvj.
Import Qvs QRp QBE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg7V {F}(fin x z:state 64 F)f args body ls rt r parent prev:Yetu f=true ->mapped x ->YOp fin x parent prev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros R M(W&Em)Enter Run Flow.
assert(Release:exists key,Yb5r f key/\key<>strlit "evm_empty" /\YeU f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]]. }
destruct Release as(key&Decl&Away&Quiet).
destruct(YcD x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Decl Look)as(mark& -> &Arg& ->).
destruct(Yb5p key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G&Mem).
split.
- intros a A;rewrite Mem;exact(W a A).
- destruct Em as(w&Ew);exists w;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=strlit "evm_empty"))as[E|_];[contradiction|exact Ew].
Qed.
  Definition finish_rest f:=finish_allow f=true/\Ydz Yetr f<>true/\Yetu f<>true/\f<>strlit "frame_exception".
End QbRe.
Module QbRf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 QbI Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import QZ.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qam Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe QwN Qq3 CoreSites3 Qa1 QaB Qvq QbI QeS QcI Qwu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qa4 QbI Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qvq Qbe.
Import QoD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Yg7W(ev a:word 64):=forall k,144<=k ->k+8<=232 ->a<>(ev+n2w k)%w.
Lemma Yg7X {F} k ve(s t:state 64 F)r(ev a:word 64):evaluate(panLang.Store(YfP(strlit "ev")k)ve,s)=(r,t) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->144<=k ->k+8<=232 ->YH ev ->Yg7W ev a -> (r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)]; [split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YdQ s _ ev k Ev)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
refine(YEB _ _ _ _ _ _ _ M);cbn;split;[exact(Ha k K1 K2)|exact Logic.I].
Qed.
  Theorem Yg7Y {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->Yl s ev 144=panSem.Word rd ->Yl s ev 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n rec) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->Yg7W ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Up Ha.
pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YNu _ _ _ _ _ E)as[E1|(m&E1&E2)].
-   apply YcJ2 in E1.
destruct(YNu _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(Yg7X 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg7X 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YNu _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(Yg7X 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg7X 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YNu _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(Yg7X 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg7X 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(YdhK _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(YdOK _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z1& ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(YdhK _ _ _ _ Ex3)as(_&N);exact(N eq_refl). }
assert(Nz:w2n nv<>0).
{ intro Z0;assert(Nv:nv=n2w 0)by(rewrite<-(n2w_w2n nv),Z0;reflexivity);subst nv.
cbn[eval]in G1;rewrite Ln in G1;cbn in G1;injection G1 as G1;subst g1;vm_compute in Z1;discriminate Z1. }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv&u1&Ecv&E3& ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv&u2&Edv&E4& ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !YuO by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite YuO by discriminate;exact(Ypo _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(Ypo _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaG in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yi/\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(YdOK _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1&Eac&Est).
destruct(YdhJ _ _ _ _ _ Eac)as(ba&lsa&rta&va&za&Ena&Eba& ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(YdNB x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp& -> &Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yo1 x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(Yd8 en za(nv+n2w 8)%w(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&_&_&_&_&Mza&Gza)end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite YuO by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(Ypo _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2&Es1&Es2).
destruct(Yg7X 144 _ _ _ _ _ a Es1 Evm(YdhL _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&L2&G2' &C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(Yg7X 216 _ _ _ _ _ a Es2 Evm2(YdhL _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&L3&G3&C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in*;lia].
- pose proof(YdOM asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw&Cw&Evw&Lnw&d&Ldw&Bdw).
eapply YaG in E6;[|vm_compute;reflexivity];destruct E6 as(w2&Em&E7).
destruct(call_none _ _ _ _ Em)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Av:YdN8 w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as<-;injection A3 as<-.
rewrite Dw in*;split;[lia|split;[lia|right;lia]]. }
pose proof(YdON w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm&_&Lkm&_);rewrite Cw in Lkm.
rewrite(YbM(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(YNu _ _ _ _ _ E7)as[Es|(m4&Es&Er)]; [destruct(Yg7X 152 _ _ _ _ _ a Es Evw2(YdhL _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg7X 152 _ _ _ _ _ a Es Evw2(YdhL _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_&M4&_).
destruct(YdhK _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
  Theorem Yg7Z {F}(x z:state 64 F)args p ls rt o(ev rec d src n:word 64):code x=Yi ->entry_call x(strlit "memcpy")args p ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n n+32<dimword 64 ->w2n d+w2n n<=dimword 64 ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->forall a,w2n d+w2n n<=w2n a ->memory z a=memory x a.
Proof.
intros C En A Nb Db Run a Up.
assert(Av:YdN8 x args a).
{ intros d' src' n' A';rewrite A in A';injection A' as<- <- <-;split;[exact Nb|split;[exact Db|right;lia]]. }
exact(Yh0 p(set_locals ls(dec_clock x))a C(YdN9 x args p ls rt a C En Av)(p,set_locals ls(dec_clock x))(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _ C En)o z Run).
Qed.
End QbRf.
Module QbRg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QbQ.
Import QaV Qnw QdT.
Import Qfa Qvw PlacedSites.
Import Qhi Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import Ql3 QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import Qnw QdT.
Import Qhi RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QbQ QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork Qfa.
Import QeG Qcs QaV Qjc QcG Qby Q2V QRp QcK.
Import QbQ SiteTracker.
Import Qvj QRp.
Import Qvs Qnw Qhi Qfa QdT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example push_empty_checked:globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")6)(Yh guestFn_stack_push)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7a {F}(fin x z:state 64 F)args body ls rt r cur base sp cap parent prev:mapped x ->YH cur ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->Yl x cur 8=panSem.Word base ->Yl x cur 16=panSem.Word sp ->Yl x cur 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n sp+32<dimword 64 -> (forall a,parent_watch parent prev a ->Ymy(w2n base+32*w2n sp)32 a/\a<>(cur+n2w 16)%w) ->YOp fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M Fr Ev Base Sp Cap Room Lim Fit Sep(W&Em)Enter Run Flow.
destruct(YFr x args body ls rt(proj1 M)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(globals_check_sound _ _(Yuj _ 6)_ push_empty_checked en z _(proj1 M)Run)as Ge.
assert(Ez:empty_word z)by(destruct Em as(w&Ew);exists w;rewrite Ge;exact Ew).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;destruct(Sep a A)as(O&N16);rewrite<-(W a A).
exact(Y2j en z cur base cap sp rv M Fr Ev Base Sp Cap Room Lim Fit Width Run a O N16).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YSB en z cur sp cap exn M Fr Ev Sp Cap ltac:(lia)Lim Run)as(_&_&Eq).
split;[|exact Ez];intros a A;rewrite<-(W a A);now rewrite(f_equal fst Eq:memory z=memory en).
Qed.
End QbRg.
Module Qwn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa QbQ.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa4 QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe QaV.
Import asm.
Import Qk2 Qlc.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa4 QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QbQ.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef Qa4.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM.
Import SiteTracker QtL QDq.
Import QG QT QN QQ QbQ QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QaZ QeG Qcs QaV Qjc QcG Qby Q2V QRp QcK.
Import QbQ SiteTracker.
Import Qvj QRp QT QN QZ Qap QaZ QQ Qbe Qa4 QbM Qum QF4.
Import QbRf Qvs QU4 QbF3 QrV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example retdata_empty_checked:preserves_key(strlit "evm_empty")12(strlit "set_retdata")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg7b(parent prev a:word 64):YH parent ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n prev<=w2n a/\Yg7W parent a.
Proof.
intros(Lp&Hp&_)Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Po,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- split;[lia|intros k K1 K2 E;subst a;rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);lia].
- assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[rewrite Pi;lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Pi,Yq in E by(change(dimword 64)with 18446744073709551616;lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
  Lemma Yg7c {F}(fin x z:state 64 F)args body ls rt r parent prev rd cp hp:mapped x ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->Yl x parent 144=panSem.Word rd ->Yl x parent 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n prev) ->FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->YOp fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M Fr Gp Low Ev R144 R216 Old Hp Hpl(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbM(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(YfVd x args body ls rt(proj1 M)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock x))in*.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- pose proof(YdfO en z nv rv M Ln Run)as Lb.
assert(He:heapEnd<=4611686018427387904)by(apply N.leb_le;vm_compute;reflexivity).
assert(Nfit:w2n nv+40<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[|exact Ez];intros a A;rewrite<-(W a A).
destruct(Yg7b parent prev a Fr Gp A)as(Up&Off).
exact(Yg7Y en z parent prev nv rd cp hp ew rv(proj1 M)Ev Ln Nfit R144 R216 Old Hp Hpl Low Emp Fr Gp Run a Up Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End Qwn.
Module Qit.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ Qa3 FrameIterationWork Qbp Qcs Qow Qkz Qab QT QaX QaH QZ QaP.
Import alignment.
Import Qap QgV QuE Qb1 Qc8.
Import lemmas.
Import Qes QCG QuB QDP Qa2 Qbu.
Import QT QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import QZ Qes Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QDP QCG QuB.
Import panSem.
Import QuB QCG Qbu QcS Qes Qap QZ Qa2 Qab QT QdH.
Import asm.
Import QoT.
Import QmZ.
Import QkO Qf0.
Import QtL QF7 Quj Qcs.
Import QPW Qes.
Import FrameIterationWork.
Import QAJ.
Import Qa2 Qpy QJ Qat Qa9 QMs QaM QKr QCO.
Import QDP QbD Qc8 QIY.
Import Q4G QT QZ Qa7 Qap.
Import QcS ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw Qww.
Import ProtectedGlobal.
Import Qc8 QP5 QnC QE1.
Import QEx QwK Qbu Qa2 Qkz Qa3 Qgp Qvj.
Import QT Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import QcS RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import list.
Import alist.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe.
Import Qk2 Qlc.
Import Base.
Import QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qes Qvw PlacedSites.
Import QcS Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK Qc8 QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI.
Import QSu QyS ProtectedGlobal Qas.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM.
Import SiteTracker QtL QDq.
Import QT QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import SiteTracker.
Import Qvj QRp QT QZ Qap Qbe QbM Qum QF4 Qvs Q1A QcE Qb1 Qwn QcS QuB QCG.
Open Scope N_scope.
  Lemma Yg7d {F}(s:state 64 F)root stack child rec tail:nested_frames root stack((child,rec)::tail) ->spill_chain s child rec((child,rec)::tail) ->parked_banks(memory s)tail=true ->Yl s rec 16<>Word(n2w 0) ->exists parent prev kind msg rest,tail=(parent,prev)::rest/\Yju s rec parent prev kind msg/\ kind<>n2w 0/\ YH child/\w2n rec+104<=w2n child/\ w2n child+280<=w2n prev/\YH parent/\w2n prev+104<=w2n parent/\YfEY(memory s)parent prev rest=true.
Proof.
intros N Chain Park K;inversion Chain as[ev0 rec0 Z|ev0 rec0 parent prev kind msg tail0 Nk Link Up];subst;[contradiction|].
destruct(spill_head s parent prev tail Up)as(rest& ->).
inversion N as[|root0 stack0 parent0 prev0 tail2 child0 rec1 Np Fc Gap Ord];subst.
destruct(YfSk root stack0 parent prev rest Np)as(Fp&Op).
apply andb_true_iff in Park as[P _];exists parent,prev,kind,msg,rest;auto 12.
Qed.
Theorem Yg7e {F}(x:state 64 F)child rec tail root stack fp:YaE x child rec ->nested_frames root stack((child,rec)::tail) ->spill_chain x child rec((child,rec)::tail) ->parked_banks(memory x)tail=true ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory x)fp((child,rec)::tail)=true ->Yl x rec 16<>Word(n2w 0) ->exists parent prev rest(base sp cap:word 64),tail=(parent,prev)::rest/\ (forall a,parent_watch parent prev a ->YeK(w2n a)(globals x)) /\ FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ memory x rec=Word parent/\Yl x rec 8=panSem.Word prev/\Yl x rec 0=panSem.Word parent/\ YH child/\YH parent/\w2n child+280<=w2n prev/\w2n prev+104<=w2n parent/\scratchStart<=w2n prev/\ Yhs x parent/\ Yl x parent 8=panSem.Word base/\Yl x parent 16=panSem.Word sp/\Yl x parent 232=panSem.Word cap/\ w2n sp<w2n cap/\w2n cap<=1024/\w2n base+32*w2n cap<=w2n parent/\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) /\ Yad x parent/\w2n fp<=w2n prev/\scratchStart<=w2n rec/\w2n rec+104<=scratchEnd.
Proof.
intros((Act&Cur&Emp&Pl) &Bank&Rec)N Chain Park Fm Buf K.
destruct(Yg7d x root stack child rec tail N Chain Park K)as(parent&prev&kind&msg&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Pk).
assert(Le:w2n child<=w2n parent)by lia.
pose proof(proj1(YfSl x x child parent prev rest Pl Le Pk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof Pk as Pk';unfold YfEY in Pk';apply Bool.andb_true_iff in Pk' as[PkS _].
destruct(proj1(YcOH x parent prev rest)PkS)as[(base&sp&cap&B&S&C&_&Stop&End)Fit].
unfold Yjb,Ybw in Fit;rewrite S,C in Fit.
pose proof(Yfzf x fp child rec parent prev rest Fm Buf)as PB.
destruct Pl as(b0&s0&c0&fp0&top&_&_&_&_&_&_&_&T&F0&Lo&Fo&Hi).
rewrite Fm in F0;injection F0 as<-.
destruct Rec as(ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&_).
assert(E1:rec1=rec)by(rewrite Cur in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
pose proof Fc as(FcL&FcH&_).
exists parent,prev,rest,base,sp,cap;split;[reflexivity|].
split.
{ intros a A;pose proof(proj1(Yg7b parent prev a Fp Gp A))as Up.
exists fp,top;split;[exact Fm|split;[exact T|lia]]. }
split;[exact Act|split;[exact Cur|]].
split;[exact(proj1 Link)|split;[exact(proj1(proj2 Link))|split;[unfold Yl;rewrite(proj1 WORD_ADD_0);exact(proj1 Link)|]]].
split;[exact Fc|].
split;[exact Fp|split;[exact Gap|split;[exact Gp|split;[lia|]]]].
split;[exact PlP|split;[exact B|split;[exact S|split;[exact C|]]]].
split;[lia|split;[lia|split;[exact Stop|split;[exact End|]]]].
split;[exact PB|split;[lia|split;[exact Rlo|lia]]].
Qed.
End Qit.
Module QbRh.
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
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QvD QAJ Qmt QDD QZ Qap QaG Qaq Qes QQ Qae QN QT QJ Qac Qab.
Import QSN Q4s Qtl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg7f {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yl u parent 16=Yl e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YfsY e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yhs ds parent)by(apply(YfsZ e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yl ds parent 144=panSem.Word rd)by(unfold Yl;rewrite Mem;exact R144).
assert(R216d:Yl ds parent 216=panSem.Word cp)by(unfold Yl;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfSW ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YKC _ _ _ K Evds)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfSX ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YKC _ _ _ K Evds)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
Qed.
Theorem Yg7g {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yl u parent 16=Yl e parent 16.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg6a e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yhs x parent)by(apply(YfsZ mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yss x parent prev)by exact(YfSg mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6h sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSc x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YKC _ _ _ K Evx)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydt _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6e a y parent ew(proj1 Ma)(YKC _ _ _ Ka Evx)Fr(YfSV _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6d y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfS9 x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfSF _ _ _ _(YfSD _ _ _ Pa)Wy a0 H0). }
assert(K:YPM x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfSU _ _ _ Ka Ky k I). }
split;[exact(YKC _ _ _ K Evx)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
Qed.
Theorem Yg7h {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yg7f e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(Yg7g e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QbRh.
Module QbRi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QaV QdT.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import QdT.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QaZ QeG Qcs QaV Qjc QcG Qby Q2V QRp QcK.
Import SiteTracker.
Import Qvj QRp.
Import QbRg Qvs QdT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7i {F}(fin x z:state 64 F)args body ls rt r parent prev base sp cap:mapped x ->YH parent ->w2n prev+104<=w2n parent ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->YF x parent ->Yl x parent 16=Yl fin parent 16 ->YOp fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M Fr Gp B0 S0 C0 Room Lim Below Side Act H16 Wk Enter Run Flow.
pose proof Fr as(Lp&Hp&_);change(w2n parent+280<=2965299200)in Hp.
assert(Cell:forall i,List.In i[8;24;32;40;232;112] ->Yl x parent i=Yl fin parent i).
{ intros i I;unfold Yl;exact(proj1 Wk _(or_intror(ex_intro _ i(conj I eq_refl)))). }
assert(Bx:Yl x parent 8=panSem.Word base)by(rewrite(Cell 8)by(cbn;tauto);exact B0).
assert(Cx:Yl x parent 232=panSem.Word cap)by(rewrite(Cell 232)by(cbn;tauto);exact C0).
assert(Sx:Yl x parent 16=panSem.Word sp)by(rewrite H16;exact S0).
refine(Yg7a fin x z args body ls rt r parent base sp cap parent prev M Fr Act Bx Sx Cx Room Lim _ _ Wk Enter Run Flow).
- change(dimword 64)with 18446744073709551616;lia.
- intros a A.
assert(P16:w2n(parent+n2w 16)%w=w2n parent+16)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct A as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
+assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[unfold Ymy;rewrite Po;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Po,P16 in E;lia].
+split;[unfold Ymy;right;lia|intro E;subst a;rewrite P16 in Hi;lia].
+assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[unfold Ymy;rewrite Pi;right;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Pi,P16 in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
End QbRi.
Module QbRj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa4 QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe QaV.
Import asm.
Import Qk2 Qlc.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa4 QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QzE QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qa4.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM.
Import SiteTracker QtL QDq.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs QaV Qjc QcG Qby Q2V QRp QcK.
Import Qvj QRp QT QN Qap QQ Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QzE QJ0 LinDom LinRel.
Import Qwn QbRf Qvs QFt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg7j {F}(x:state 64 F)args p ls rt:code x=Yi ->QJ.entry_call x(strlit "memcpy")args p ls rt ->exists d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n].
Proof.
intros C(vs&Args&Look&_);rewrite C in Look.
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool eqn:A in Look;[|discriminate Look].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|p1 v1 ps1 vs1 E1 T1];subst.
inversion T1 as[|p2 v2 ps2 vs2 E2 T2];subst.
inversion T2 as[|p3 v3 ps3 vs3 E3 T3];subst.
inversion T3;subst.
destruct(YeQn v1(eq_sym E1))as(d& ->);destruct(YeQn v2(eq_sym E2))as(src& ->);destruct(YeQn v3(eq_sym E3))as(n& ->).
exists d,src,n;exact Args.
Qed.
Example memcpy_empty_checked:preserves_key(strlit "evm_empty")12(strlit "memcpy")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7k {F}(fin x z:state 64 F)args body ls rt r parent prev:mapped x ->YH parent ->w2n prev+104<=w2n parent -> (forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n prev/\w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64) ->YOp fin x parent prev ->QJ.entry_call x(strlit "memcpy")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M Fr Gp Site(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbM(strlit "evm_empty")12(strlit "memcpy")memcpy_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(Yg7j x args body ls rt(proj1 M)Enter)as(d&src&n&Av).
destruct(Site d src n Av)as(B&Nb&Db).
split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
apply(Yg7Z x z args body ls rt r prev prev d src n(proj1 M)Enter Av Nb Db Run a).
pose proof(proj1(Yg7b parent prev a Fr Gp A))as Up;lia.
Qed.
End QbRj.
Module QbRk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QP2 QtL QzB Que QaG Qaa Qap Qbr QZ SiteTracker QbRO QJ QQ QT QN Qaq Qac Qbv Qco Qc9 QvD QAJ Qag ProtectedGlobal Qcu.
Import QaQ.
Import QKP QbD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg7l {F}(en u:state 64 F)q args(rec parent prev fp:word 64):mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->YH parent ->let base:=load_table(memory en)parent 24 in let off:=load_table(memory en)rec 72 in let size:=load_table(memory en)rec 80 in(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) ->holds(suspended_output parent rec)(memory en) ->Yad en parent ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->w2n prev+104<=w2n parent -> (forall ds arm s len,lreach(Yh guestFn_finish_child)en YeJ ds ->memory ds=memory en ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)en YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->Yl s parent 24=Yl ds parent 24) ->lreach(Yh guestFn_finish_child)en q u ->YJ q(strlit "memcpy")args ->forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n prev/\w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64.
Proof.
intros M Cur Parent Fr base off size Fits Sus Buf Fpe FpP Gp Keep Site Here d src n Av.
destruct(YfsT en u q args Site Here)as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yl en rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg6O en s rec off size Cur(Ybx _ _ _) (Ybx _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Scope))as Ms.
destruct(YfsN s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YF s parent).
{ assert(K:keeps_key(strlit "ev")YnL arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(arm,ds) (Ydb _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yl s parent 24=panSem.Word base).
{ rewrite Same;unfold Yl;rewrite Mem;apply(Ybx en parent 24). }
pose proof(Yfl s parent 24 base Es(Ycr s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
destruct Sus as(_&_& [Z|Win]);[exfalso;unfold size in Sz;rewrite Z in Sz;cbn in Sz;lia|].
unfold Yad in Buf;cbv zeta in Buf;destruct Buf as(fp' &Fp' &Lo&Lc&Bc).
rewrite Fpe in Fp';injection Fp' as<-.
assert(Dw:w2n(base+off)%w=w2n base+w2n off)by(rewrite<-(n2w_w2n off)at 1;rewrite(Yq base(w2n off)Fit);reflexivity).
change(w2n(load_table(memory en)rec 72)+w2n(load_table(memory en)rec 80)<=w2n(load_table(memory en)parent 32))in Win.
assert(Nl:w2n n<=w2n size)by(rewrite Min;apply N.le_min_l).
pose proof(w2n_lt fp)as Fl;pose proof(w2n_lt prev)as Pl.
rewrite Dw;change(dimword 64)with 18446744073709551616 in*.
unfold base,off,size in*.
pose proof Fr as(_&Hp&_);change(w2n parent+280<=2965299200)in Hp.
repeat split;lia.
Qed.
End QbRk.
Module QbRl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbv QtL QvD QAJ QDD Qat.
Import QT QN Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import list.
Import alist.
Import QT QN QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe QaV.
Import asm.
Import Qk2 Qlc.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ Qco.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X QaQ Qbv Q9y Qb5z Qb60 QaM.
Import SiteTracker QtL QDq.
Import QG QT QN QQ Qgk QaG QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs QaV Qjc QcG Qby Qae Q2V QRp QcK.
Import SiteTracker.
Import Qvj QRp QT QN Qap QaG QQ Qbe QbM Qum QF4.
Import Qtl Qwn Qvs Qco Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7m {F}(ds a c:state 64 F)(parent prev hp ew:word 64):mapped ds ->YF ds parent ->YH parent ->Yss ds parent prev ->Yn ds hp ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent ->evaluate(Yo9,a)=(None,c) ->mapped c/\YF c parent/\Yss c parent prev/\Yn c hp/\FLOOKUP(globals c)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros M Ev Fr Room Hp Emp Roll Pa Acc.
pose proof(YI _ _ _ _ Roll M)as Ma;pose proof(YI _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys YiJ _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys Yo9 _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YfSH a c parent None(proj1 Ma)(YKC _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(YfSE _ _ _ _ Pa Pc)as Pac.
split;[exact Mc|split;[exact(YKC _ _ _(YfSU _ _ _ Ka Kc)Ev)|split;[exact(YfSL _ _ _ _ Pac Room)|split]]].
- unfold Yn;rewrite(YfST Yo9 _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(YfST YiJ _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp.
- exact(YfSV _ _ _(YfSU _ _ _ Ka Kc)Emp).
Qed.
  Lemma Yg7n {F}(fin x z:state 64 F)args body ls rt r parent prev hp:mapped x ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->Yss x parent prev ->Yn x hp ->w2n hp<=scratchStart ->YOp fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M Fr Gp Low Ev Room Hp Hpl Wk Enter Run Flow.
destruct Room as[Z|(rd&cp&A&B&C)].
- exact(Yg7c fin x z args body ls rt r parent prev(load_table(memory x)parent 144)(n2w 0)hp M Fr Gp Low Ev(Ybx _ _ _)Z(or_introl eq_refl)Hp Hpl Wk Enter Run Flow).
- exact(Yg7c fin x z args body ls rt r parent prev rd cp hp M Fr Gp Low Ev A B(or_intror C)Hp Hpl Wk Enter Run Flow).
Qed.
End QbRl.
Module QbRm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaa QbQ.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS Qwu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa4 QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe QaV.
Import QoD.
Import asm.
Import Qk2 Qlc.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa4 QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QbQ.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QeS Qwu QoD Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker QeS Qke.
Import Qef Qa4.
Import Classical.
Import QbX Qkm Qe0 QeS Qqb.
Import Qwr Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM.
Import SiteTracker QtL QDq.
Import QG QT QN QQ QbQ Qgk QaH QJ Qa3 QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QeG Qcs QaV Qjc QcG Qby Q2V QRp QoD QcK.
Import QbQ SiteTracker.
Import Qvj QRp QT QN Qap QQ Qbe Qa4 QbM Qum QF4 QoD.
Import Qwn QbRf QbRd Qvs QbF3 QrV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg7o {F}(s t:state 64 F)(ev ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,Yg7W ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YNu _ _ _ _ _ E)as[E1|(m&E1&E2)].
- apply YcJ2 in E1.
destruct(YNu _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(Yg7X 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg7X 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YNu _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(Yg7X 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg7X 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YNu _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(Yg7X 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg7X 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(YdhK _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(YdOK _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z&_)]).
+destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(YdhK _ _ _ _ Ex3)as(_&N);exact(N eq_refl).
+cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as<-;vm_compute in Z;discriminate Z.
Qed.
  Lemma Yg7p {F}(fin x z:state 64 F)body ls rt r cur child parent prev:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->(cur=child \/cur=parent) ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->YOp fin x parent prev ->QJ.entry_call x(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M Ev Which FrC FrP Gc Gp(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbM(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(YfVd x _ body ls rt(proj1 M)Enter)as(p&nv&Am& -> &Ln).
assert(Nv:nv=n2w 0).
{ cbn in Am;destruct(FLOOKUP(locals x)(strlit "empty"))as[h|];cbn in Am;[injection Am as _ Nv;exact(eq_sym Nv)|discriminate Am]. }
subst nv;set(en:=set_locals ls(dec_clock x))in*.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;rewrite<-(W a A).
assert(Off:Yg7W cur a).
{ destruct Which as[-> | ->].
- pose proof(Yg7T child prev parent a FrP Gc Gp A)as Hi.
pose proof FrC as(Lc&Hc&_);change(w2n child+280<=2965299200)in Hc.
intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(Yg7b parent prev a FrP Gp A)). }
assert(Frc:YH cur)by(destruct Which as[-> | ->];assumption).
exact(Yg7o en z cur ew rv(proj1 M)Ev Ln Emp Frc Run a Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRm.
Module QbRn.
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
Import QP2 SiteTracker QF4 Qe0 QFr QeS QtL QjO QAJ QZ Qap Qaq QN QT QJ Qtb QU.
Import QUo QhD Qab.
Import QSN QvD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7q {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "rollback_child_access")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ u=ds/\q=YiJ.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Yl4(strlit "kind")YcH eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfsQ sn mid gwz Test Message Create)as Same end.
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
Lemma Yg7r {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "rollback_child_access")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ u=set_var(strlit "empty")v ds/\q=YiJ.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfsi e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
pose proof(Yl4(strlit "parent")YcH eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QbRn.
Module QbRo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qay Qao.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV Qbt SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qa4 QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe QaV.
Import asm.
Import Qk2 Qlc.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa4 QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qao Qay QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qbt SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qa4.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qbt Qk2 Qdx QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QCR QaM.
Import SiteTracker QtL QDq.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qao Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs QaV Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp Qbe Qum.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import QUo QG Qat Qa9 Qab QdH QaP Qao Qay Qf0 QpE QJ.
Import QbM Qa4 QT QN QU QkO QbX QtK QmZ Qap Qa7.
Import MessageFields.
Import QIY QQ.
Import QbRd Qvs QhD Q6o QazG QCR Qbt QrV QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example rollback_empty_checked:preserves_key(strlit "evm_empty")12(strlit "rollback_child_access")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7s {F}(fin x z:state 64 F)args body ls rt r child parent prev:mapped x ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->YqF x child ->YOp fin x parent prev ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Args Ready(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&A0&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbM(strlit "evm_empty")12(strlit "rollback_child_access")rollback_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in*.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof(Yfso x en child eq_refl eq_refl eq_refl Ready)as Ready'.
pose proof(proj1(proj2 FrC))as HiC;change(w2n child+280<=2965299200)in HiC.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
pose proof(Yg7T child prev parent a FrP Gc Gp A)as Hi.
destruct Ready' as[(A1&A2)|(hp&ac&st& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)].
+destruct(YeX4 en z child rv M Ch A1 A2 Run)as(_&Mem);exact(Mem a).
+destruct(Yaz YA(Yh guestFn_rollback_child_access)en)as(k&Wk).
destruct(YeWv en z child hp ac st rv k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)Ac St A20 S52 AR SR Away Run Wk)as(_&_&_&Wr).
apply Wr;intros[I|I].
*pose proof(YeX8 en hp ac AR a I);lia.
*pose proof(YeX8 en hp st SR a I);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 4)(Yh guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRo.
Module QbRp.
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
Import QP2 SiteTracker QF4 Qe0 QFr QeS QtL QjO QAJ QZ Qap Qaq QN QT QJ Qtb QU.
Import QUo QhD Qab.
Import Qmt QSN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7t {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ u=ds/\q=Ydt.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Yl4(strlit "kind")YcH eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfsQ sn mid gwz Test Message Create)as Same end.
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
Lemma Yg7u {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ u=set_var(strlit "empty")v ds/\q=Ydt.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfsi e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
pose proof(Yl4(strlit "parent")YcH eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e YeJ d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
End QbRp.
Module QbRq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qaa QZ QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qaf Qac QbX Qbe Qhl Qat Qa9 Qby QaG QaQ Qay Qap Qjf QPS QaMn Qmt Qad.
Import QCn Qny Qd0 Qag Qcu ProtectedGlobal QY.
Import Qam Qao Q8g Que QaMm Q4h Q9S QaB QaA QkZ QbAf QE1.
Import SourceSemantics Parameters.
Import QT QN QU QQ QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ Que.
Import Qjf QZ Qa2 QJ QY Qap Qaa QaQ QPS.
Import QkZ Qac Qbr QaMn ProtectedGlobal Qag Qcu QaG Qmt.
Import Qae Qad Q8g QCn.
Import QRk QbAq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition union_site:=match Yu2 with panLang.Seq _(panLang.Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
  Theorem Yg7v {F}(start s t:state 64 F)parent hp rv(P:footprint):mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w -> (forall a,P a ->a<>(parent+n2w 96)%w) ->Yws start P ->reached Ydt start YYl s ->YjJ s parent P ->evaluate(YYl,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(YbO9 _ _ _ _ _ _ _ _ _ At Run)as(v1&u1&_&A1&B1&Mt).
destruct(YbO9 _ _ _ _ _ _ _ _ _ A1 B1)as(v2&u2&_&A2&B2&M1).
destruct(YbO9 _ _ _ _ _ _ _ _ _ A2 B2)as(v3&u3&_&A3&B3&M2).
destruct(YbO9 _ _ _ _ _ _ _ _ _ A3 B3)as(v4&u4&_&A4&B4&M3).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq YoK Yu2,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydt start(Seq YoK Yu2)entry)in A4.
destruct(YdO YoK Yu2 _ _ _ ltac:(intros a b v E;exact(YfU YoK eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(Yf8c start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_&Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(Yc4 _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL1 _ _ _ _ _ _(YdQ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaG union_site(panLang.Return(panLang.Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Yqg in End;subst u4.
destruct(Yaz YA union_site b)as(j&W).
destruct(YCb _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with panLang.Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydt start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling&Record&Small&Region)|(okeys&onodes&oord&ocap&size&stride&Ready&Inside)]]].
- rewrite(YcNO en fin src val S Empty Body);auto.
- exact(YcNg en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yf7X en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High&Ap).
destruct(Yf6T en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_&_&Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
Theorem Yg7w {F}(s en z:state 64 F)parent child hp rv(P:footprint):mapped s ->reached Ydt s(Yh guestFn_incorporate_child_on_success)en ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->YF en parent ->Ya en(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YC9 parent a/\a<>(parent+n2w 96)%w) ->YjJ en parent P ->Yws s P ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLB parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbO5 en z parent child rv(proj1 Me)Evc Ch Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycr en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf7F en u parent P Fr Prefix Own)as Owned.
pose proof(Yg7v s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(reached_trans _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
End QbRq.
Module QbRr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qaa QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QbX Qbe Qhl Qat Qa9 Qby QaG QaQ Qap QPS Qmt Qad.
Import QCn QaV ProtectedGlobal.
Import QE1.
Import SourceSemantics Parameters.
Import QT QN QU QQ QaZ QdH.
Import asm.
Import QoT QmZ.
Import Qa2 QPS Qmt QCn QRk.
Import QT QN QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qaa.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV Qad Qbt SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import list.
Import alist.
Import QT QN QU Qa4 QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe QaV.
Import Qk2 Qlc.
Import panSem.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa4 QaQ Qap.
Import Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qbt SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef Qa4.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qbt Qk2 Qdx QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM.
Import SiteTracker QtL QDq.
Import QG QT QN QQ Qgk QaG QaH QJ Qa3 QaP Qab QU.
Import Qap Qaa FrameIterationWork.
Import QaZ QeG Qcs QaV Qjc QcG Qby Qae Qad Q2V QRp QcK.
Import Qvj.
Import QRp Qbe Qum.
Import QP2 SiteTracker QF4 Qe0 QAJ.
Import QUo QG Qae QaZ Qat Qa9 Qab QdH QaP QpE QJ.
Import QbM Qa4 QaG QT QN QU QbX QtK QmZ Qa7.
Import MessageFields.
Import QIY QQ Qad QhD QaQ Qaa QkO Qf0 Qap QtL.
Import QbRq Qwn Qvs QPS Qmt QCn QRk Qbt QrV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YBd(parent prev a:word 64):=parent_watch parent prev a \/a=(parent+n2w 88)%w.
Lemma Yg7x(parent prev a:word 64):YH parent ->w2n prev+104<=w2n parent ->YBd parent prev a ->YC9 parent a/\a<>(parent+n2w 96)%w.
Proof.
intros(Lp&Hp&_)Gp W;change(w2n parent+280<=2965299200)in Hp.
assert(Pj:forall j,j<=280 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct W as[[([(off&L& ->)|Hi] &_)|(i&I& ->)]| ->].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite Po in E; [rewrite Pj in E by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in E by lia;lia].
- split;[intros j J E|intro E];subst a;[rewrite Pj in Hi by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in Hi by lia;lia].
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia.
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia);try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia.
Qed.
Example incorp_empty_checked:preserves_key(strlit "evm_empty")12(strlit "incorporate_child_on_success")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7y {F}(fin x z:state 64 F)args body ls rt r child parent prev hp:mapped x ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->YF x parent ->Yn x hp ->w2n hp<=w2n Yy ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->reached Ydt x(Yh guestFn_incorporate_child_on_success)(set_locals ls(dec_clock x)) ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) ->Yws x(YBd parent prev) ->YOp fin x parent prev ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YOp fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Low Act Hp Hl Args Reach Own Union(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&A0&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbM(strlit "evm_empty")12(strlit "incorporate_child_on_success")incorp_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in*.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof FrP as(Lp&_&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
refine(Yg7w x en z parent child hp rv(YBd parent prev)M Reach FrP ltac:(lia)Act Act Ch Hp Hl _(or_intror eq_refl) (fun b B=>Yg7x parent prev b FrP Gp B)Own Union Run a(or_introl A)).
intros b[B| ->];right;[pose proof(proj1(Yg7b parent prev b FrP Gp B));lia|].
rewrite Yq by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 8)(Yh guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRr.
Module QbRs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaq QN QT Qgu Qdx Qbf Qaj Qab QG QQ QJ QpI Qac.
Import Qyx Q9h QPs QhD QCJ Qfz SiteTracker.
Open Scope N_scope.
  Definition Yg7z f:=finish_allow f&&negb(bool_decide(f=strlit "state_restore")) &&negb(bool_decide(f=strlit "create_finish")).
Definition Yg80 p:=Yec8 YecA p&&negb(YNX(strlit "create_finish")p).
Example suffix_checked:Yfm Yg80(YFY Yg7z)YOG=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section SuffixEffects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yj y=Yj x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->Yhc root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->ProofBatch0063.Qfz.Yyn root start P h ->ProofBatch0063.Qfz.Yyn root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
Qed.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.Qfz.Yyn root start P(Assign Global k e).
Hypothesis store:forall de dv,Yec9(panLang.Store de dv)=true ->ProofBatch0063.Qfz.Yyn root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,Yg7z f=true ->YJ site f args ->Yhc root start P site f args.
Local Lemma checked_finish_phrase leaf q: (forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p) ->Yfm leaf(YFY Yg7z)q=true ->ProofBatch0063.Qfz.Yyn root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Ms.
refine(YEx q s P leaf(YFY Yg7z)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqu _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqu _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(Yb3 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdJ _(Yb3 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)))E).
Qed.
Theorem Yg81:ProofBatch0063.Qfz.Yyn root start P YOG.
Proof.
refine(checked_finish_phrase Yg80 _ _ suffix_checked).
intros p Pass;unfold Yg80 in Pass;apply andb_true_iff in Pass as(Test&NC).
destruct(YecB YecA p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- exfalso;cbn[YNX]in NC;rewrite bd_true in NC by reflexivity;discriminate NC.
Qed.
End SuffixEffects.
End QbRs.
Module Q7l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal.
Section Deposit.
Context {F:Type}(start:state 64 F)(child:word 64)(out:result 64).
Let root:=Yh guestFn_create_finish.
Hypothesis M:mapped start.
Hypothesis Fr:YH child.
End Deposit.
End Q7l.
Module QbRt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT Qap Qbe Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiN Qa9 QJ Qab QbM9 Qaxr.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[YeKB off;key;value]).
End QbRt.
Module Qnu.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QeO QaD Qbm Qas QZ QT QU Qrz Qaa QaL QQ Qhl QgY Qab QaJ Qau Qat QaT Qae Qa0 QcU.
Import QYv Q8c.
Open Scope N_scope.
Definition Yfp {F}(s:state 64 F)base off bytes key:=exists hp row,Yn s hp/\Yan s base off(Yo row) /\ YaT s hp row/\Yaw row=bytes/\YLv hp row key.
Lemma YoZ {F}(s t:state 64 F)base off bytes key:Yj t=Yj s ->Yfp s base off bytes key ->Yfp t base off bytes key.
Proof.
intros Frame(hp&row&Ptr& (Domain&Slot) &Ready&Size&Query).
exists hp,row;split.
- change(Yn(Yj t)hp);rewrite Frame;exact Ptr.
- split.
+split.
*change(memaddrs(Yj t)(base+n2w off)%w);rewrite Frame;exact Domain.
*change(Yl(Yj t)base off=Word(Yo row));rewrite Frame;exact Slot.
+exact(conj(YiZ s t hp row Frame Ready) (conj Size Query)).
Qed.
Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region) (msg fence first:word 64)(owner:message_table_owner)(spec:record_table) (record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>Yfp st base(record_offset spec)bytes key).
Lemma Yg82:List.In spec(owner_rows owner) ->YS bs pl rows n bo arr tx log builder fence first base record_bytes ->record_offset spec+8<=record_bytes ->mapped s ->R s ->Query s ->Yj en=Yj s ->Yj t=Yj fin -> (forall tab,Yan s base(record_offset spec)tab ->Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->R t/\Query t.
Proof.
intros Member Own FieldFit Map Tables Key Entry Exit T K V Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
assert(EnMap:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(YoZ s en base(record_offset spec)bytes key Entry Key)as(h&item&Heap&Slot&Ready&Width&Pos).
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
unfold Yn in PtrE,Heap;rewrite PtrE in Heap;injection Heap as<-.
assert(Tab:Ya en(strlit "t")(Yo item)).
{ apply T;change(Yan(Yj s)base(record_offset spec)(Yo item)).
rewrite<-Entry;exact Slot. }
destruct(Yf1N en fin bs pl rows n bo arr tx log builder msg fence first owner spec item hp key(n2w 1)ret(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member(proj2 Slot)Ready PtrE Al Limit Pos EnMap Tab K V Run)as(stop&target&Next&Span&Repeat&Address&Size&Done&TablesF&Keep).
split;[exact(Ycu fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit TablesF)|].
apply(YoZ fin t base(record_offset spec)bytes key Exit).
exists stop,target;split;[exact Next|split;[split|exact(conj Done(conj(eq_trans Size Width)Repeat))]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- rewrite Address;unfold Yl;rewrite(Keep base record_bytes _ Own);[exact(proj2 Slot)|].
unfold YD.
destruct(Bounds base record_bytes Own)as(_&_&End).
rewrite Yq by(pose proof(w2n_lt hp);lia).
lia.
Qed.
End RuntimeMark.
Theorem Yg83 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name bytes key:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in List.In spec tx_rows ->record_offset spec+8<=72 ->mapped s ->R s ->Yfp s tx(record_offset spec)bytes key ->Ya s(strlit name)key ->evaluate(Yep(record_offset spec)name,s)=(None,t) ->R t/\Yfp t tx(record_offset spec)bytes key.
Proof.
intros R Member FieldFit Map Tables Key Addr Run.
destruct(Key)as(hp&row&Ptr&Slot&Ready&Size&Query).
pose proof Tables as(h&old&fresh&warm&H&Al&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&Rest).
destruct(Ymj s t(record_offset spec)name tx(Yo row)key(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yg82 s t en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields spec 72 bytes key ret Member _ FieldFit Map Tables _ Entry Exit _ K V Body).
- left;right;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Query)))).
- intros tab Other;change(Yan s tx(record_offset spec)tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-;exact T.
Qed.
Theorem Yg84 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\Yfp t bs 72 20 key.
Proof.
intros R Map Tables Query Addr Run.
destruct(Query)as(hp&row&Ptr&Slot&Ready&Size&Key).
pose proof Tables as(h&old&fresh&warm&H&Al&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Rest).
destruct(Yp7 s t bs(Yo row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&target&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
refine(Yg82 s t en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaL 80 20 key value Member _ ltac:(vm_compute;discriminate)Map Tables _ Entry Exit _ K V Body).
- left;left;left;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Key)))).
- intros tab Other;change(Yan s bs 72 tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-;exact T.
Qed.
Lemma Yg85 {F}(s:state 64 F)base off bytes key hp item:Yn s hp ->Yan s base off(Yo item) ->YaT s hp item ->Yaw item=bytes ->alignment.aligned 3 key ->bytes<=24 ->w2n key+24<=w2n hp ->Yau(fun b len=>b=key/\len=24)item ->Yfp s base off bytes key.
Proof.
intros Ptr Slot Row Size Align Width Room Apart.
exists hp,item;refine(conj Ptr(conj Slot(conj Row(conj Size _)))).
exact(Yecq hp item key 3 Align ltac:(rewrite Size;exact Width)Room Apart).
Qed.
End Qnu.
Module QbRu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QeO QaB Qc7 QT QU QQ Qnz QO5 QgY QJ Qab QaJ QN QaT QaD Qnu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Import Q66 QjI Qb2 Qajr QBp QgY Qap.
Section OptionalRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation RT:=(fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first).
Definition Yg86(s:state 64 F):=RT s/\Ybi s child msg/\YBh s child.
Lemma Yg87(s t:state 64 F):Yj t=Yj s ->Yg86 s ->Yg86 t.
Proof.
intros Frame(R&Links&Rows);split;[exact(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split].
- exact(YoC s t _ _(f_equal(@memory _ _)Frame)Links).
- exact(YV1 s t child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Rows).
Qed.
Lemma Yg88(s:state 64 F):Yg86 s ->Yf29 s child/\YBh s child.
Proof.
intros(R&Links&Warm);split;[|exact Warm]. unfold Yf29;exists bs,tx,msg,fence,first,(YS bs pl rows n bo arr tx log builder fence first).
exact(conj R Links).
Qed.
Definition Yg89(s:state 64 F)key:=account_key_phase true s tx key \/Yfp s tx 8 20 key.
Lemma Yg8A phase(s t:state 64 F)key:YH child ->mapped s ->Yg86 s ->(account_key_phase phase s tx key \/Yfp s tx 8 20 key) ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->Yg86 t/\(phase=true ->account_key_phase false t tx key \/Yfp t tx 8 20 key).
Proof.
intros Fr M(R&Links&floor&a&b&Room&Warm)Phase Key Mark.
assert(Step:RT t/\(phase=true ->account_key_phase false t tx key \/Yfp t tx 8 20 key)).
{ destruct Phase as[Old|Resident].
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Old M Key Mark)as(Rt&Next);split;[exact Rt|intro E;left;exact(Next E)].
- destruct(Yg83 s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(vm_compute;discriminate)M R Resident Key Mark)as(Rt&Post).
split;[exact Rt|intro;right;exact Post]. }
destruct Step as(Rt&Next).
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first child floor a b R Warm(proj1 Links)(proj2 Links))as(h&H&Al&Fit&At).
set(row:=Build_record_table 8 20 24 32).
pose proof(YdBk s t bs pl rows n bo arr tx log builder msg fence first h child a b row key "addr" M R H Fr At(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as W.
pose proof(Ydci s t bs pl rows n bo arr tx log builder msg fence first row "addr" key child R(or_introl eq_refl)M Key Mark Fr Links)as L.
split;[split;[exact Rt|split;[exact L|exists h,a,b;auto]]|exact Next].
Qed.
Theorem Yg8B(Q:state 64 F->Prop)(s t:state 64 F)key rv: (forall u v,Yj v=Yj u ->Q u ->Q v) -> (forall u v,mapped u ->Yg86 u ->Ya u(strlit "addr")key ->evaluate(Yep 8 "addr",u)=(None,v) ->Q u ->Q v) ->Q s ->YH child ->mapped s ->Yg86 s ->Yg89 s key ->Ya s(strlit "addr")key -> (forall en last v,reached(Yh guestFn_get_account_optional)s block_lookup_tail en ->Q en ->Ya en(strlit "addr")key ->Yg86 en ->evaluate(block_lookup_tail,en)=(Some(panSem.Return v),last) ->Yg86 last) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->Yg86 t.
Proof.
intros FrameQ MarkQ Qs Fr M Tables Phase Key Block Run.
pose proof(reached_root(Yh guestFn_get_account_optional)s)as At.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Yg8A true s u key Fr M Tables Phase Key Mark)as(Ru&Next).
pose proof(YFZ s u key Key Mark)as Ku.
assert(Visit:reached(Yh guestFn_get_account_optional)s optional_tail u).
{ eapply reached_child;[exact At|apply(seq_right_run(Yep 8 "addr")optional_tail s u Mark)]. }
destruct(YzX _ _ u t key rv Visit(proj1(YI _ _ _ _ Mark M))Ku Tail)as[Same|(m&z&last&v&Km&Frame&Again&Site&Ev&End)].
- exact(Yg87 u t Same Ru).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact(YI _ _ _ _ Mark M)).
assert(Pm:account_key_phase false m tx key \/Yfp m tx 8 20 key).
{ destruct(Next eq_refl)as[Old|Resident];[left;exact(account_key_phase_frame false u m tx key Frame Old)|right;exact(YoZ u m tx 8 20 key Frame Resident)]. }
destruct(Yg8A false m z key Fr Mm(Yg87 u m Frame Ru)Pm Km Again)as(Rz&_).
pose proof(MarkQ m z Mm(Yg87 u m Frame Ru)Km Again(FrameQ u m Frame(MarkQ s u M Tables Key Mark Qs)))as Qz.
exact(Yg87 last t End(Block z last v Site Qz(YFZ m z key Km Again)Rz Ev)).
Qed.
End OptionalRows.
End QbRu.
Module QbRv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QO5 Qc7 Qkt QeO QJ Qab QaT QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=Yoe(Yh guestFn_get_account_optional).
Import Qnz QbRu.
End QbRv.
Module QbRw.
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
Import Qbt QaG QJ QN QT Qap Qcf QQ ProtectedGlobal QcK Qk2 SiteTracker Qaq QZ.
Import panSem.
Import Qk2 Qdx QG Qfz QpI Qbk.
Import QSu QPs QRp QaG QN QT Qac QQ QZ ProtectedGlobal Qaq Qas Qcf Qae Qad Qab Qap.
Import Qb5y Q9X QaQ Qbv Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT QN Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qaq Qbk Qac Qes.
Import Qcf RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad Qbt SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Qad Q2V QRp Qcf QcK QPs Qac Qaq Qbk.
Import extra.
Import QPs Qfz Qvj.
Import QbRd QSA Qvs QRp Qzp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QvD QAJ Qmt QDD QZ Que Qap QaG Qaq Qes QQ Qae QN QT QJ Qac Qbv Qab.
Import Q4s Qtl Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qcf QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qaq Qbk Qac.
Import Qes Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qbt SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT QAz Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby Qae.
Import Qcf QeG QaH FrameIterationWork Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qad Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QtL QzB Que QaG Qap QZ SiteTracker QbRO QJ QQ QT QN Qaq Qac Qbv QAJ ProtectedGlobal.
Import QaQ QKP QbD QbRh QbRi QbRj QbRk QbRR QbRl QbRm Qzp Qtl Q4s QbRn QbRo QJn QvD Qbt QbRp QbRr Qmt QCn QRk.
Import QbRs Qvs QbRe QhD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg8C f:=Yg7z f=true/\Ydz Yetr f<>true/\Yetu f<>true/\f<>strlit "frame_exception".
Theorem Yg8D {F}(fin:state 64 F)child rec parent prev:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent -> (forall site f args,Yg7z f=true ->YJ site f args ->Yhc(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)site f args) ->ProofBatch0063.Qfz.Yyn(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)YOG.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Calls.
apply(Yg81(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)M).
- intros x y E _ _(W&Em);split.
+intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A).
+destruct Em as(w&Ew);exists w;rewrite(f_equal snd E:globals y=globals x);exact Ew.
- intros x y E(W&Em);split.
+intros a A;change(memory(Yj y)a=memory fin a);rewrite E;exact(W a A).
+destruct Em as(w&Ew);exists w;change(FLOOKUP(globals(Yj y))(strlit "evm_empty")=Some(ValWord w));rewrite E;exact Ew.
- intros k e K x r z At(W&Em)E Flow.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[exact W|].
destruct Em as(w&Ew);exists w;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=strlit "evm_empty"))as[E1|_];[|exact Ew].
destruct K as[-> | ->];injection E1 as E1;discriminate E1.
- exact Calls.
Qed.
Theorem Yg8E {F}(fin:state 64 F)child rec parent prev:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent -> (forall site f args,Yg8C f ->YJ site f args ->Yhc(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)site f args) ->ProofBatch0063.Qfz.Yyn(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)YOG.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Rest.
apply(Yg8D fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args Pick Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct(classic(Ydz Yetr f=true))as[H|NH].
{ destruct(YfQn fin x _ child rec parent(proj1 M)Ev Cur Mp At)as[Ex|Ex].
- exact(Yg7U fin x z f args body ls rt r child child parent prev H Mx Ex(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- exact(Yg7U fin x z f args body ls rt r parent child parent prev H Mx Ex(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow). }
destruct(classic(Yetu f=true))as[Rl|NR].
{ exact(Yg7V fin x z f args body ls rt r parent prev Rl Mx Px Enter Run Flow). }
destruct(classic(f=strlit "frame_exception"))as[->|NE].
{ exfalso;exact(Yfsf fin x site args At Here). }
exact(Rest site f args(conj Pick(conj NH(conj NR NE)))Here x body ls rt r z At Px Enter Run Flow).
Qed.
Theorem Yg8F {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yhs fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\ w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall site f args,Yg8C f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->YJ site f args ->Yhc(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)site f args) ->ProofBatch0063.Qfz.Yyn(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)YOG.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge Rest.
apply(Yg8E fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args(Allow&NH&NR&NE)Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct(classic(f=strlit "stack_push"))as[->|NP].
{ destruct(Yg7h fin x site args rec parent prev rd cp hp ew M Cur Word FrP Placed R144 R216 Old Low Gp Hp Hpl Emp Roll Merge Creation CRoll CMerge At Here)as(Act&H16).
exact(Yg7i fin x z args body ls rt r parent prev base sp cap Mx FrP Gp B0 S0 C0 Room Lim Below Side Act H16 Px Enter Run Flow). }
destruct(classic(f=strlit "memcpy"))as[->|NM].
{ exact(Yg7k fin x z args body ls rt r parent prev Mx FrP Gp(Yg7l fin x site args rec parent prev fp M Cur Mp FrP Fits Sus Buf Fpe FpP Gp Keep At Here)Px Enter Run Flow). }
exact(Rest site f args(conj Allow(conj NH(conj NR NE)))NP NM Here x body ls rt r z At Px Enter Run Flow).
Qed.
Theorem Yg8G {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yhs fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\ w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall site f args,Yg8C f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->YJ site f args ->Yhc(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)site f args) ->ProofBatch0063.Qfz.Yyn(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)YOG.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge Rest.
assert(Rf:Yss fin parent prev)by(destruct Old as[->|L];[left;exact R216|right;exists rd,cp;auto]).
apply(Yg8F fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "set_retdata"))as[->|NR];[|exact(Rest site f args Fr0 NP NM NR Here x body ls rt r z At Px Enter Run Flow)].
destruct(Yg6l fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys&Pre)].
- destruct(Yg6n fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Pre).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Roommid& (hpm&Hpm&Hplm) &_).
set(xs:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ F5))as Ms.
assert(Mxs:mapped xs)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF xs parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals xs)k=FLOOKUP(globals mid)k)by exact F8.
assert(Roomx:Yss xs parent prev)by exact(YfSg mid xs parent prev F6 Roommid).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals xs)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6h sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn xs hpm)by(unfold Yn;rewrite Kx;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea& -> &Hq)].
+assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(Yg7m xs a c parent prev hpm ew Mxs Evx FrP Roomx Hpx Empx Ea(CRoll ds v a F5 Ea)Acc)as(Mc&Evc&Rc&Hc&_).
exact(Yg7n fin c z args body ls rt r parent prev hpm Mc FrP Gp Low Evc Rc Hc Hplm Px Enter Run Flow).
+rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Ma.
destruct(YfQn fin a site child rec parent(proj1 M)Ev Cur Mp At)as[Ea'|Ea'].
*exact(Yg7p fin a z body ls rt r child child parent prev Ma Ea'(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
*exact(Yg7p fin a z body ls rt r parent child parent prev Ma Ea'(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Mds.
assert(Evds:YF ds parent)by exact(EvF rec parent Cur Word).
assert(Rds:Yss ds parent prev)by exact(YfSg fin ds parent prev Mem Rf).
assert(Hds:Yn ds hp)by(unfold Yn;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Eds:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Keys;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea&Pa& -> &Hq)].
+assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(Yg7m ds a c parent prev hp ew Mds Evds FrP Rds Hds Eds Ea(Roll ds a Pds Mem Ea)Acc)as(Mc&Evc&Rc&Hc&_).
exact(Yg7n fin c z args body ls rt r parent prev hp Mc FrP Gp Low Evc Rc Hc Hpl Px Enter Run Flow).
+destruct(Merge ds a Pds Mem Ea)as(Pa' &hp' &Hp' &Hpl').
pose proof(pre_keys Ydt _ _ _(proj1 Mds)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mds)as Ma.
exact(Yg7n fin a z args body ls rt r parent prev hp' Ma FrP Gp Low(YKC _ _ _ Ka Evds)(YfSL _ _ _ _ Pa' Rds)Hp' Hpl' Px Enter Run Flow).
Qed.
Theorem Yg8H {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yhs fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\ w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqF fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid child) -> (forall site f args,Yg8C f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->YJ site f args ->Yhc(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)site f args) ->ProofBatch0063.Qfz.Yyn(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)YOG.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC Rest.
apply(Yg8G fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM NRd Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "rollback_child_access"))as[->|NRb];[|exact(Rest site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow)].
destruct(Yg7q fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg7r fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
rewrite Hq in Here;unfold YiJ,Y85 in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YW2 fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Rx:YqF(set_var(strlit "empty")v ds)child).
{ apply(Yfso mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yj sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YI _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Y8 _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(Yj sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
exact(Yg7s fin _ z _ body ls rt r child parent prev Mx FrC FrP Gc Gp Args Rx Px Enter Run Flow).
- rewrite Hq in Here;unfold YiJ,Y85 in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YW2 fin ds Pds),Ev;reflexivity).
assert(Rd:YqF ds child)by(apply(Yfso fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Y8 _ _ _ _ Pds))|exact ReadyFin]).
exact(Yg7s fin ds z _ body ls rt r child parent prev Md FrC FrP Gc Gp Args Rd Px Enter Run Flow).
Qed.
Theorem Yg8I {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yhs fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\ w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqF fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev)) -> (forall site f args,Yg8C f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->f<>strlit "incorporate_child_on_success" ->YJ site f args ->Yhc(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)site f args) ->ProofBatch0063.Qfz.Yyn(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)YOG.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB Rest.
apply(Yg8H fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC).
intros site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "incorporate_child_on_success"))as[->|NI];[|exact(Rest site f args Fr0 NP NM NRd NRb NI Here x body ls rt r z At Px Enter Run Flow)].
assert(HlL:w2n Yy=scratchStart)by reflexivity.
destruct(Yg7t fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg7u fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
destruct(Creation sn mid F1 F2 F3 F4)as(_&_& (hpm&Hpm&Hplm) &_).
rewrite Hq in At,Here;unfold Ydt in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YW2 fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Hpx:Yn(set_var(strlit "empty")v ds)hpm)by(unfold Yn;rewrite F8;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0&_&Lk0&_);rewrite(proj1 Mx)in Lk0;destruct(Yed _ _ _ _ _ _ _ _ Fn Lk0)as(m0&_&_&Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own&Union).
exact(Yg7y fin _ z _ _ ls rt r child parent prev hpm Mx FrC FrP Gc Gp Low(F7 rec parent Cur Word)Hpx ltac:(rewrite HlL;exact Hplm)Args(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
- rewrite Hq in At,Here;unfold Ydt in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YW2 fin ds Pds),Ev;reflexivity).
assert(Hds:Yn ds hp)by(unfold Yn;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0&_&Lk0&_);rewrite(proj1 Md)in Lk0;destruct(Yed _ _ _ _ _ _ _ _ Fn Lk0)as(m0&_&_&Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own&Union).
exact(Yg7y fin ds z _ _ ls rt r child parent prev hp Md FrC FrP Gc Gp Low(EvF rec parent Cur Word)Hds ltac:(rewrite HlL;exact Hpl)Args(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
Qed.
  Theorem Yg8J {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yhs fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\ w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqF fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev)) ->ProofBatch0063.Qfz.Yyn(Yh guestFn_finish_child)fin(fun z=>YOp fin z parent prev)YOG.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
apply(Yg8I fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB).
intros site f args(Allow&NH&NR&NE)NP NM NRd NRb NI Here.
exfalso;unfold Yg7z,finish_allow in Allow.
apply andb_true_iff in Allow as(Allow&Nc);apply andb_true_iff in Allow as(Allow&Ns).
apply existsb_exists in Allow as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn in In;repeat destruct In as[<-|In];try contradiction;first[apply NH;vm_compute;reflexivity|apply NR;vm_compute;reflexivity|vm_compute in Ns;discriminate Ns|vm_compute in Nc;discriminate Nc].
Qed.
End QbRw.
Module QbRx.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QtL QF7 QjO Qtb Quj QJ QaA Qcs Q9S Qaj.
Lemma Yg8K {F} root(start:state 64 F)key sh e q(s t:state 64 F)ret:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intros At Run;destruct(YbO9 _ _ _ _ _ _ _ _ _ At Run)as(x&u&X&Visit&B&M).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(y&v&Y&Body& ->);rewrite X in Y;injection Y as<-;rewrite B in Body;injection Body as<-;exists x,u;auto.
Qed.
Theorem Yg8L {F} (s t:state 64 F)child rec parent previous msg ret:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yju s rec parent previous(n2w 2)msg -> (forall en mid,reached finish_body s YcH en ->memory en=memory s ->globals en=globals s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->evaluate(YcH,en)=(None,mid) ->Yl mid rec 8=panSem.Word previous) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->exists en mid u last,reached finish_body s YcH en/\ memory en=memory s/\globals en=globals s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\ evaluate(YcH,en)=(None,mid) /\reached finish_body s YeJ u/\ FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\memory u=memory mid/\ evaluate(YeJ,u)=(Some(panSem.Return ret),last) /\ Yx last=Yx t/\code u=code s/\memaddrs u=memaddrs s/\ FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals mid)(strlit "evm_empty").
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)Space E.
pose proof(reached_root finish_body s)as Path.
destruct(Yg8K _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(Yg8K _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(Yg8K _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(Yg8K _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YGJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(Yg8K _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcH in Body';destruct(YdO YcH rest entry _ _(YbMk _ creation_prefix_returns)Body')as(mid&Pre&After);pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Pre))as Visit end.
assert(Site:reached finish_body s YcH entry)by(exact(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))).
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Yl4(strlit "rec")YcH eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Yl4(strlit "parent")YcH eq_refl _ _ _ Pre I);exact P).
assert(Cm:Ya mid(strlit "child")child)by(unfold Ya;rewrite(Yl4(strlit "child")YcH eq_refl _ _ _ Pre I);exact Ch).
assert(Km:Ya mid(strlit "kind")(n2w 2))by(unfold Ya;rewrite(Yl4(strlit "kind")YcH eq_refl _ _ _ Pre I);exact K).
assert(Mid:Yl mid rec 8=panSem.Word previous).
{ exact(Space entry mid Site eq_refl eq_refl K Ch Pre). }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cod;change(code mid=code s)in Cod.
pose proof(proj1(evaluate_invariants _ _ _ _ Pre))as Dom;change(memaddrs mid=memaddrs s)in Dom.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest mid _ _(YbMk q eq_refl)After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YdO q rest ps _ _(YbMk q eq_refl)Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YGJ _ rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists entry,mid,ds,z end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
Qed.
End QbRx.
Module QbRy.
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
Import QJ QN QT Qap ProtectedGlobal QcK Qk2 SiteTracker.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QyS QN QT ProtectedGlobal Qas Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT QN Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QN Qgk QaH QJ Qa3 QaP Qab QaA.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QAJ Qap QN QT QJ Qab QaA.
Import Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QaA QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel QIS LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QeG QaH FrameIterationWork Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qk2.
Import QJ0 LinDom LinRel QIS.
Import QFt QP2 QbRO QAJ QaQ QRk QtK QEM.
Import Qx4 QpM Qs9 QEg QIQ ProtectedGlobal.
Import QPP QQh Qow QbX QCu.
Import QT QN QdH QoT Qa7 QmZ.
Import QkO Qf0 Qap QtL QF7 Quj QJ QaA Qcs.
Import QBf QjO QbRx QhD SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg8M {F} name sh e p(s t last:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->memory last=memory t/\clock last=clock t/\globals last=globals t ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ (memory last=memory u/\clock last=clock u/\globals last=globals u).
Proof.
intros E H;destruct(YdGU _ _ _ _ _ _ _ E)as(v&u&Ev&Sh&Run& ->).
exists v,u;exact(conj Ev(conj Sh(conj Run H))).
Qed.
Ltac peel_decl P E Out:=let v:=fresh "v" in let u:=fresh "u" in let Ev:=fresh "Ev" in let Sh:=fresh "Sh" in let E2:=fresh "E" in let Out2:=fresh "Out" in destruct(Yg8M _ _ _ _ _ _ _ _ E Out)as(v&u&Ev&Sh&E2&Out2);clear Out;rename Out2 into Out;let P2:=fresh "P" in pose proof(lrs _ _ _ _ _ _ P(l_dec _ _ _ _ _ _ Ev Sh))as P2;clear P E;rename P2 into P;rename E2 into E.
  Lemma Yg8N {F}(fin t:state 64 F)rv:evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sn mid u,lreach(Yh guestFn_finish_child)fin YcH sn/\memory sn=memory fin/\globals sn=globals fin/\ Yj sn=Yj fin/\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\ evaluate(YcH,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YOG mid/\ evaluate(YOG,mid)=(Some(panSem.Return rv),u) /\memory t=memory u/\clock t=clock u/\globals t=globals u.
Proof.
intros E.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t/\clock t=clock t/\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit&CExit&GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_=>change q with YcH in E,P;change r with YOG in E,P end.
destruct(YdO YcH YOG _ _ _(YbMk _ creation_prefix_returns)E)as(mid&Pre&After).
lazymatch type of Pre with evaluate(_,?st)=_=>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|exact GExit]]]]]]]]]].
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
End QbRy.
Module QbRz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE QBF Qaf QaMp QAJ.
Definition Yg8O {F} root(start:state 64 F)(p:prog 64):=forall s,reached root start p s ->forall t exn,evaluate(p,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Lemma Yg8P {F} root(start:state 64 F)p:code start=Yi ->@YEX F p ->Yg8O root start p.
Proof. intros Code Safe s At t x;exact(Safe s t x(YN _ _ Code _ _ At)). Qed.
Lemma Yg8Q {F} root(start:state 64 F)p q:Yg8O root start p ->Yg8O root start q ->Yg8O root start(Seq p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:Run.
- injection E as -> ->;exact(A s(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))_ _ Run).
- exact(B u(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))_ _ E).
Qed.
Lemma Yg8R {F} root(start:state 64 F)g p q:Yg8O root start p ->Yg8O root start q ->Yg8O root start(If g p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Site.
destruct(negb _)eqn:T in E;rewrite T in Site;[exact(A _ Site _ _ E)|exact(B _ Site _ _ E)].
Qed.
Lemma Yg8S {F} root(start:state 64 F)key sh exp p:Yg8O root start p ->Yg8O root start(Dec key sh exp p).
Proof. intros H s At t x E;destruct(YcNp _ _ _ _ _ _ _ _ _ At E)as(v&u&_&Site&B);exact(H _ Site _ _ B). Qed.
Lemma Yg8T {F} root(start:state 64 F)name key sh args q:code start=Yi ->@YbOI F name ->Yg8O root start q ->Yg8O root start(DecCall key sh name args q).
Proof.
intros Code Fn H s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s name args b ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool eqn:Sh in E;[|discriminate E];apply andb_true_iff in Sh as[S R];apply bool_decide_spec in S,R.
destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as ->_.
exact(H _(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S R))_ _ Q).
- injection E as -> ->_;pose proof(YN _ _ Code _ _ At)as C;rewrite C in L;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
End QbRz.
Module QzL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qmx Qaf QaMp QAJ QbRz QPO QXw Qcs QQ Qap QBt Qbb QaY Qa2.
Definition Yg8U:list(exp 64):=[Y1K 0;Y1K 1;Var Local(strlit "av")].
Definition Yg8V {F}(s:state 64 F):=forall arg u,List.In arg Yg8U ->reached finish_body s(discard "stack_push"[arg])u ->exists ev,FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YH ev/\YcNC u ev/\Ybw u ev 16<1024.
Theorem Yg8W {F}(s t:state 64 F)exn:mapped s ->Yg8V s ->evaluate(finish_body,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros M Room;assert(C:code s=Yi)by exact(proj1 M).
assert(Push:forall arg,List.In arg Yg8U ->Yg8O finish_body s(discard "stack_push"[arg])).
{ intros arg I u At last err E;destruct(Room arg u I At)as(ev&Ev&Geo&Bound&Free).
assert(Mu:mapped u)by(split;[exact(YN _ _ C _ _ At)|rewrite(YbH _ _ _ _ At);exact(proj2 M)]).
destruct(YcND u last _ ev err Mu Geo Ev Bound E)as(Full&_);lia. }
enough(All:Yg8O finish_body s finish_body)by exact(All s(reached_root _ _)t exn).
unfold finish_body at 2;cbn[Yh guestFn_finish_child body].
Ltac finish_safe F C Push:=first[solve[apply Yg8P;[exact C|apply Yf28]] |solve[apply Push;cbv[Yg8U List.In Y1K];tauto] |apply Yg8S;finish_safe F C Push|apply Yg8Q;[finish_safe F C Push|finish_safe F C Push] |apply Yg8R;[finish_safe F C Push|finish_safe F C Push] |apply Yg8T;[exact C|apply(@Yn9 F 16);vm_compute;reflexivity|finish_safe F C Push] |apply Yg8P;[exact C|apply(YBJ _(@Yn9 F 16));vm_compute;reflexivity]].
finish_safe F C Push.
Qed.
End QzL.
Module Qgx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj QbX QaC Qap Qak QCu.
Import list.
Import QtL Qkz QVW QF7 Qadj.
Import FrameIterationWork Qa3 QcO Qab Qcs QaC Qdz Qcm Qiu QeG QJ QN QG QbS Qao Qay QT.
Import QsM QM9 QaZ QaX QfH QRm Qlx QfD Qgl QKF.
  Lemma Yg8X {F}(s mid ep last:state 64 F):evaluate(Yex,YaZ s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,last) ->~Ya last(strlit "go")(n2w 0) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR s YmH(set_var(strlit "err2")(ValWord(n2w 0))ep).
Proof.
intros Sel Dn E Again Epi.
assert(On:eval mid YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Dn;reflexivity).
pose proof(branch_run YzP YIp panLang.Skip mid _ On)as Arm1.
change(evaluate(If YzP YIp panLang.Skip,mid)=(None,last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YIp,mid)=(None,last))in E.
rewrite choose_child_shape in E;destruct(Ya5 _ _ _ _ E)as(z&Sk&Work);pose proof Sk as S0;rewrite evaluate_eqn in S0;injection S0 as<-.
destruct(Ya5 _ _ _ _ Work)as(ep' &Epi' &Do).
assert(Eq:ep'=ep)by(change(evaluate(Qdz.epilogue_call,mid)=(None,ep'))in Epi';congruence);subst ep'.
assert(K:exists w,eval ep Yl5=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=false).
{ change(evaluate(If Yl5 YoO Ygx,ep)=(None,last))in Do.
rewrite evaluate_eqn in Do;cbn[evaluate_body]in Do.
destruct(eval ep Yl5)as[[[w]| | ]|]eqn:G;try discriminate Do.
exists w;split;[reflexivity|].
destruct(negb(bool_decide(w=n2w 0)))eqn:B;[exfalso;apply Again;exact(YbMy _ _ Do)|reflexivity]. }
destruct K as(w&G&B).
pose proof(branch_run Yl5 YoO Ygx ep w G)as Arm;rewrite B in Arm.
cbn[follows_route YwE].
exists(Seq Yex Ybo),(YaZ s);split;[reflexivity|split;[apply dec_run with(val:=ValWord(n2w 0));reflexivity|]].
exists Ybo,mid;split;[reflexivity|split;[apply seq_right_run;exact Sel|]].
exists YIp,mid;split;[reflexivity|split;[exact Arm1|]].
exists(Seq Qdz.epilogue_call YWR),mid;split;[reflexivity|split;[apply seq_right_run;rewrite evaluate_eqn;reflexivity|]].
exists YWR,ep;split;[reflexivity|split;[apply seq_right_run;exact Epi|]].
exists Ygx,ep;split;[reflexivity|split;[exact Arm|]].
exists YI4,(set_var(strlit "err2")(ValWord(n2w 0))ep);split;[reflexivity|split;[apply dec_run;reflexivity|]].
split;reflexivity.
Qed.
  Lemma Yg8Y {F} root(start s t:state 64 F):code s=Yi ->reached root start YI4 s ->evaluate(YI4,s)=(None,t) ->exists en,reached root start finish_body en/\child_run YI4 s finish_body en/\Yj en=Yj s/\ ((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yj t=Yj z/\clock t=clock z) \/ (exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdCk root start z t exn/\clock t<=clock z)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YI4 evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(Yal _ _ _ _ _ _ _ _ _ C finish_decl L)as ->.
assert(Enter:QJ.entry_call s(strlit "finish_child")[]finish_body ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[eapply called_run;exact Enter|split;[reflexivity|]]].
destruct(evaluate(finish_body,en))as[[res|]u]eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|injection E as<-];left;exists v,u;split;[exact R|split;reflexivity].
- destruct(bool_decide _)eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr"))as[sh|]eqn:Sh in E;[|discriminate E].
destruct(_&&_)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u))in*.
split;[exists h,t|exact(evaluate_clock _ _ _ _ E)].
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Theorem Yg8Z {F}(s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->Ym1 t ->YbS s t k ->exists mid ep en,reached YR s Ybo mid/\Yj mid=Yj s/\evaluate(Yex,YaZ s)=(None,mid) /\ evaluate(Qdz.epilogue_call,mid)=(None,ep) /\ follows_route YwE YR s YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) /\ child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en/\ reached YR s finish_body en/\Yj en=Yj ep/\ ((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yj t=Yj z/\clock t=clock z) \/ (exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdCk YR s z t exn/\clock t<=clock z)).
Proof.
intros C Run On(mid&fin&j&Sel&Done&Frame&Finish&_&_).
destruct(Yaz YA YR s)as(w&W).
destruct(Yahs _ _ _ _ _ _ _ Run W)as(v&last&b& [= <-] &Body&BW&End&_).
destruct(YMn _ _ _ _ _ Body BW)as(actual&jj&hh&Select&J&Fin&_).
change(evaluate(Yex,YaZ s)=(None,actual))in Select;rewrite Sel in Select;injection Select as<-.
change(evaluate(Ybo,mid)=(None,last))in Fin;rewrite Finish in Fin;injection Fin as<-.
assert(At:reached YR s Ybo mid)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord(n2w 0));reflexivity]|apply seq_right_run;exact Sel]).
assert(Again:~Ya fin(strlit "go")(n2w 0)).
{ intro G;destruct On as(a&Test&Nonzero);rewrite End in Test;pose proof(YcJ s fin(strlit "done") (strlit "go")_ ltac:(discriminate)G)as Bad;cbn[Yap eval]in Test;rewrite Bad in Test;injection Test as<-;contradiction. }
destruct(YbN5 _ _ _ _ At Done Finish Again)as(ep&u&Epi&Hit&Call&Z).
assert(Cm:code mid=Yi)by(change(code(Yj mid)=Yi);rewrite Frame;exact C).
assert(Ce:code ep=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Epi)Cm)).
destruct(Yg8Y _ _(set_var(strlit "err2")(ValWord(n2w 0))ep)u Ce Hit Call)as(en&Visit&Edge&Before&Result).
exists mid,ep,en;split;[exact At|split;[exact Frame|split;[exact Sel|split;[exact Epi|split;[exact(Yg8X s mid ep fin Sel Done Finish Again Epi)|split;[exact Edge|split;[exact Visit|split;[exact Before|]]]]]]]].
destruct Result as[(rv&z&Eval&Eq&Ck)|(exn&z&Raised& (h&last&CatchSite&He&Hlocal&Catch&Et) &Ck)].
- left;exists rv,z;split;[exact Eval|split;[rewrite End,Z;exact Eq|rewrite End,Z;exact Ck]].
- right;exists exn,z;split;[exact Raised|split;[exists h,last;split;[exact CatchSite|split;[exact He|split;[exact Hlocal|split;[exact Catch|rewrite End,Z;exact Et]]]]|rewrite End,Z;exact Ck]].
Qed.
End Qgx.
Module QZN.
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
Import QaG QJ QN QT Qap QQ ProtectedGlobal QcK Qk2 Qeh SiteTracker Qaq QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QaG QN QT QQ QZ ProtectedGlobal Qaq Qas Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qeh Qca QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT QN Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QZ Qaq.
Import RunInvCont.
Import SiteEm QiZ Qeh PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaY QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK Qaq.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QAJ QZ Qap QaG Qaq QQ QN QT QJ Qab Qeh.
Import Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qaq.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ Qeh.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC QaY Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR Qyx QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef Qeh.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qyx Qby.
Import QeG QaH FrameIterationWork Qab.
Import QbM Qum QF4.
Import SiteEm QiZ Qeh PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaY Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QtL QaG Qap QZ SiteTracker QbRO QJ QQ QT QN QAJ ProtectedGlobal.
Import QaQ QRk QhD Qbp Qaq QaX Qef.
Import Q7l QbRy Qcs.
Import ffi.
Import QT QN QJ Qqb QaMp QAJ QQ Qap Qa2 QZ.
Import Qca QCJ Qcs QzL QBt Qyx QaY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Fixpoint close(n:nat)(acc:list funname):list funname:=match n with O=>acc|S m=>close m(fold_left(fun a g=>fold_left(fun b f=>if existsb(fun h=>bool_decide(h=f))b then b else f::b)(callees(bodyof g))a)acc acc)end.
Definition finC:=close 12(callees finish_body).
Example finC_root_check:forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees finish_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_closed_check:forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_nopush_check:forallb(fun g=>forallb(fun q=>negb(YNX(strlit "stack_push")q))(subs(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma in_finC f:existsb(fun h=>bool_decide(h=f))finC=true ->In f finC.
Proof. intros E;apply existsb_exists in E as(h&I&B);apply bool_decide_spec in B;subst h;exact I. Qed.
Lemma finC_root f:In f(callees finish_body) ->In f finC.
Proof. intros I;apply in_finC;exact(proj1(forallb_forall _ _)finC_root_check f I). Qed.
Lemma finC_closed g f:In g finC ->In f(callees(bodyof g)) ->In f finC.
Proof. intros Ig If;apply in_finC;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_closed_check g Ig)f If). Qed.
Lemma Yg8a(q:prog 64)f args:YJ q f args ->YNX f q=true.
Proof. destruct q;cbn[YJ YNX];try contradiction;intros[->_];apply bd_true;reflexivity. Qed.
  Lemma Yg8b {F}(s u:state 64 F)q args:code s=Yi ->reached finish_body s q u ->YJ q(strlit "stack_push")args ->lreach finish_body s q u.
Proof.
intros Cs R Here;destruct(YdiV finish_body s finC Cs finC_root finC_closed q u R)as[L|(g&Ig&Iq)];[exact L|exfalso].
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_nopush_check g Ig)q Iq)as N.
cbv beta in N;rewrite(Yg8a q _ _ Here)in N;discriminate N.
Qed.
Theorem Yg8c {F}(fin:state 64 F)parent sp cap:mapped fin ->YH parent ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 -> (forall q u args,lreach finish_body fin q u ->YJ q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl fin parent 16/\Yl u parent 232=Yl fin parent 232) ->Yg8V fin.
Proof.
intros M Fr S0 C0 Room Lim Sites arg u I R.
assert(Here:YJ(discard "stack_push"[arg])(strlit "stack_push")[arg])by(split;reflexivity).
destruct(Sites _ u[arg](Yg8b fin u _[arg](proj1 M)R Here)Here)as(Act&H16&H232).
exists parent;split;[exact Act|split;[exact Fr|split]].
- unfold YcNC,Ybw;rewrite H16,H232,S0,C0;lia.
- unfold Ybw;rewrite H16,S0;lia.
Qed.
End QZN.
Module QA5.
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
Import QJ QN QT Qap ProtectedGlobal QcK Qk2 Qcu SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QyS QU QN QT QZ ProtectedGlobal Qas Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT QN QU Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import QZ.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QN QZ Qgk QaH QJ Qa3 QaP Qab QaA QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QAJ QZ Qap QN QT QJ QU Qab QaA.
Import Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QaA QLE QbX QtK Qc8 Qcu QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel QIS LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QeG QaH FrameIterationWork Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qk2.
Import QJ0 LinDom LinRel QIS.
Import QFt QP2 QbRO QAJ QaQ QRk QtK QEM.
Import Qx4 QpM Qs9 QEg QIQ ProtectedGlobal.
Import QPP QQh Qow QbX QCu.
Import QT QN QU QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Qap Qc8.
Import QF7 Quj QJ QaA.
Import QBf QbRx QhD SiteTracker.
Import Qbp QaX Qcs Qef Qcu QjO.
Import Q7l QbRy QVW QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg8d {F}(fin t:state 64 F)rv rec parent:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sn mid u,lreach(Yh guestFn_finish_child)fin YcH sn/\memory sn=memory fin/\globals sn=globals fin/\ Yj sn=Yj fin/\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\ evaluate(YcH,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YOG mid/\ evaluate(YOG,mid)=(Some(panSem.Return rv),u) /\memory t=memory u/\clock t=clock u/\globals t=globals u/\ Ya sn(strlit "rec")rec/\Ya sn(strlit "parent")parent.
Proof.
intros Cur P0 E.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t/\clock t=clock t/\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit&CExit&GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_=>change q with YcH in E,P;change r with YOG in E,P end.
destruct(YdO YcH YOG _ _ _(YbMk _ creation_prefix_returns)E)as(mid&Pre&After).
cbn[eval]in Ev;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev1 with eval ?st _=Some _=>assert(Hst:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec 0 parent v1 Hst P0 Ev1)as ->;clear Hst end.
lazymatch type of Pre with evaluate(_,?st)=_=>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|split;[exact GExit|split]]]]]]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
  Theorem Yg8e {F}(mid u:state 64 F)rec parent previous ret:code mid=Yi ->Ya mid(strlit "rec")rec ->Ya mid(strlit "parent")parent ->Yl mid rec 8=panSem.Word previous ->evaluate(YOG,mid)=(Some(panSem.Return ret),u) ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Cm Rm Pm Mid Body'.
apply(YaXQ _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YGJ pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6j st last _ Cm Body')as(Gev&Gcur);rewrite Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
  End QA5.
Module QA4.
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
Import QT QN QU QkO QbX QtK QJ QEM QCU.
Import Qap Qx4 QpM Qs9 QEg QIQ Qco QdS Qc0 ProtectedGlobal QaA.
Import Parameters.
Import alignment.
Import QBf Qco Qbv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque Yvx Yyz YJL YdGZ strip_decs ld Y7B YZ2.
  Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdGU _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem Yg8f {F}(s t:state 64 F)rec ret:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory s)rec 56)) /\ FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord(load_table(memory s)rec 48)).
Proof.
intros C Cc E.
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
pose proof(Ybx s rec 48)as M48;pose proof(Ybx s rec 56)as M56.
set(m48:=load_table(memory s)rec 48)in*;set(m56:=load_table(memory s)rec 56)in*.
rewrite finish_body_shape in E.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YdGa st rec 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YdGa st rec 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
rewrite Gend.
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Cw:code w=Yi)by exact C.
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
clearbody w.
assert(NRpre:forall(a b:state 64 F)x,evaluate(Yvx,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Yvx,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y7B,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y7B,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YZ2,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YZ2,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(Yyz,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Yyz,a)Nq _ _ Bad x eq_refl)).
pose proof(YdO Yvx _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1&A1&E12).
assert(Lk:forall key,keeps_local key Yvx=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeO key(Yvx,w)K None y1 A1(or_introl eq_refl))).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
pose proof(YdO Y7B _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2&A2&E13).
pose proof(YdO YZ2 _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3&A3&E14).
pose proof(YcMU _ _ _ _ A2)as Hd17;destruct Hd17 as(e2&_&Y2);pose proof(YcMU _ _ _ _ A3)as Hd18;destruct Hd18 as(e3&_&Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
pose proof(YdO Yyz _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4&A4&E15).
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeO _(Yyz,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeO _(Yyz,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Cy4:code y4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A4)(eq_trans(evaluate_code_invariant _ _ _ _ A3)(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cw)))).
pose proof E15 as E15'.
pose proof(YrT _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1&pc1&ls1&sh1&val1&z1&Ar1&Lr1&Cr1&E16).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as<-.
rewrite Cy4 in Lr1;pose proof(YaCq pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1&Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Cy5:code y5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N1)Cy4).
pose proof E16 as E16'.
pose proof(YrT _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2&pc2&ls2&sh2&val2&z2&Ar2&Lr2&Cr2&E17).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as<-.
rewrite Cy5 in Lr2;pose proof(YdGY pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2&Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Cy6:code y6=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N2)Cy5).
rewrite Tail in E17.
pose proof(YrT _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3&pc3&ls3&sh3&val3&z3&Ar3&Lr3&Cr3&E18).
rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as<-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(Yuj _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _<-|discriminate E18].
cbn[globals set_locals empty_locals];split.
- rewrite(Keeps(strlit "frame_mem_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
- rewrite(Keeps(strlit "scratch_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Y5;cbn[set_locals globals];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
End QA4.
Module Qtd.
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
Import QaG QJ QT Qap QQ ProtectedGlobal QcK Qk2 SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QG QpI.
Import QSu QRp QaG QT QQ QZ ProtectedGlobal Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Qbv Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qes.
Import QcS RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QG QT QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK.
Import extra.
Import Qvj.
Import Qvs QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QvD QAJ Qmt QZ Que Qap QaG Qes QQ Qae QT QJ Qbv Qab.
Import Qtl Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qes Qvw PlacedSites.
Import QcS Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QzB Que SiteTracker QbRO Qbv QAJ ProtectedGlobal.
Import QaQ QKP QbD Qtl QvD QbRr Qmt QCn QRk Qvs QhD.
Import Qef.
Import Q7l Qae QcS QbRy Qbp QaP QaH Qbu Qa2 QaG QPP QQh Qow Quj QbX Qap QCu QQ.
Import QtL Qkz QVW QjO QF7 Qadj.
Import FrameIterationWork Qa3 QZ Qab Qcs QeG QJ QG QT.
Import QaX.
Import ffi.
Import QT QJ Qqb QaMp QAJ QQ Qap Qa2 QZ QjO QCJ Qcs QzL QcS Qbv.
Open Scope N_scope.
Local Opaque evaluate.
Definition YGz(fin:state 64 HostMemory.HostMemory)child rec parent prev:=exists(rd cp hp:word 64)(ew:word 64)(base sp cap fp:word 64), ((forall a,parent_watch parent prev a ->YeK(w2n a)(globals fin))) /\ (mapped fin) /\ (FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) /\ (FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) /\ (memory fin rec=Word parent) /\ (Yl fin rec 0=panSem.Word parent) /\ (YH child) /\ (YH parent) /\ (w2n child+280<=w2n prev) /\ (w2n prev+104<=w2n parent) /\ (scratchStart<=w2n prev) /\ (Yhs fin parent) /\ (Yl fin parent 144=panSem.Word rd) /\ (Yl fin parent 216=panSem.Word cp) /\ ((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) /\ (Yn fin hp) /\ (w2n hp<=scratchStart) /\ (FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew)) /\ (Yl fin parent 8=panSem.Word base) /\ (Yl fin parent 16=panSem.Word sp) /\ (Yl fin parent 232=panSem.Word cap) /\ (w2n sp<w2n cap) /\ (w2n cap<=1024) /\ (w2n base+32*w2n cap<=w2n parent) /\ ((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) /\ ((0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\ w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64)) /\ (holds(suspended_output parent rec)(memory fin)) /\ (Yad fin parent) /\ (FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) /\ (w2n fp<=w2n prev) /\ ((forall ds arm s len,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24)) /\ ((forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent)) /\ ((forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart)) /\ ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16)) /\ ((forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\ ((forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\ (YqF fin child) /\ ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid child)) /\ ((forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev))).
  End Qtd.
Module Qw9.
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
Import QJ QT Qap Qaa ProtectedGlobal QcK Qk2 SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QT QZ ProtectedGlobal Qas Qad Qab Qap.
Import Qb5y Q9X QaQ Qbv Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import QZ Qaa Qes.
Import QcS RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QaZ QeG Qcs Qjc QcG Qby Qad Q2V QRp QcK.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QAJ QZ Qap Qes QT QJ Qbv Qab.
Import Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qad.
Import Qes Qvw PlacedSites.
Import QcS Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO Qbv QAJ ProtectedGlobal.
Import QaQ QKP QbD QRk QhD.
Import Qef.
Import Q7l QcS QbRy Qad Qaa Qbp QaP QaH Qbu Qa2 QPP QQh Qow Quj QbX Qap QCu.
Import QtL Qkz QVW QF7 Qadj.
Import FrameIterationWork Qa3 QZ Qab Qcs QeG QJ QT.
Import QaZ QaX.
Import ffi.
Import Qqb QaMp QAJ QCJ QzL QgV Qdx QcK.
Import Qar1 Qx4 Qcs FrameIterationWork.
Import QaX QtL QeG Qa3.
Import QT QZ Qap Qa2 Qpy Qa7 QaZ Qbv QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qaa QKP QbD Qes QcS QaQ.
Open Scope N_scope.
Section Cells.
Context {F:Type}(s t:state 64 F)(parent rec:word 64).
Hypothesis Hi:forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Hypothesis Keys:forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Hypothesis Fp:YH parent.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Rhi:w2n rec+104<=scratchEnd.
Lemma Yg8g off:off<280 ->memory t(parent+n2w off)%w=memory s(parent+n2w off)%w.
Proof.
intros O;apply Hi;destruct Fp as(L&H&_).
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma Yg8h off:off<=104 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w.
Proof.
intros O;apply Hi.
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma Yg8i:Yhs s parent ->Yhs t parent.
Proof.
intros(base&sp&cap&fp&top&R);exists base,sp,cap,fp,top;unfold Yl in*.
rewrite(Yg8g 8),(Yg8g 16),(Yg8g 232)by lia.
rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma Yg8j:Yad s parent ->Yad t parent.
Proof.
unfold Yad,load_table;intros R.
rewrite(Yg8g 24),(Yg8g 32),(Yg8g 40)by lia.
rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma Yg8k:holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
apply holds_local;intros a C;destruct C as[(i&I& ->)|(i&I& ->)].
- apply Yg8g;destruct I as[<-|[<-|[]]];lia.
- apply Yg8h;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma Yg8l c:YeK c(globals s) ->YeK c(globals t).
Proof.
unfold YeK;rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact(fun R=>R).
Qed.
End Cells.
End Qw9.
Module QbS0.
Import QbRM QbRN QbRL QzU Qmj Qb9S QaR Qae Qb55 Qb91 Qmi Qgb Q6B.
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
Import QN Qap QaQ Qb2 QoL QbD QBa Qas QbOt Qc8 QL9 Qey QfB QY5 Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qup Qab Qam QfD QaG QZ QI8 Qit Q1A QcE Qw9 Qad QbJ Qaa Qbv QbRJ QaJ QnJ.
Lemma Yg8m {F}(x s:state 64 F)child msg:YH child ->Yk4 x s -> (forall i,i=152 \/i=160 ->Yl s msg i=Yl x msg i) ->Ybi x child msg ->Ybi s child msg.
Proof.
intros Fr(Hi&_)Cells.
assert(E:forall i,i<=176 ->Yl s child i=Yl x child i).
{ intros i L;unfold Yl;apply Hi;change(w2n Yy)with scratchStart.
destruct Fr as(Lo&Top&_);assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
unfold Ybi,load_table;unfold Yl in E,Cells;rewrite !E by lia;rewrite !Cells by auto;exact(fun H=>H).
Qed.
Import QbZ QwM.
Lemma Yg8n {F}(x s:state 64 F)bs tx msg fence first p r:Yk4 x s ->Ycb x s bs tx msg fence first ->Ycx x bs tx msg fence first[(p,r)] ->YcG x p r ->Ykl x bs tx msg fence first p -> (forall a,YeP x p a ->w2n a<scratchStart ->memory s a=memory x a) ->Ycx s bs tx msg fence first[(p,r)] /\YcG s p r/\Ykl s bs tx msg fence first p.
Proof.
intros(High&_&D&Mono)Pres(owns&R&Seg)Full Log Low.
assert(K:forall a,YeP x p a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(Low a A L)|exact(High a H)]. }
split.
- exists owns;split;[exact(Pres owns R)|].
intros q u[Eq|[]]b len T;injection Eq as<- <-.
exact(Seg p r(or_introl eq_refl)b len(YfHP x s p r b len Full K T)).
- split;[exact(YoF x s p r Full D Mono K)|].
intros l data cap Slot Data Cap Small Heap.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl x p 88=panSem.Word l).
{ rewrite<-Slot;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl s l i=Yl x l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B&X&T&O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
Qed.
Section Parked.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition Yg8o(s:state 64 F):Prop:=YfD bs pl rows n bo arr tx log builder msg fence first s/\ exists child rec parent previous kind message,Ya9 s child rec/\Yju s rec parent previous kind message/\kind<>n2w 2/\ w2n child+280<=w2n parent/\YX7 s parent/\YH parent/\ scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\ Ybi s parent msg/\Yad s parent/\holds(suspended_output parent rec)(memory s) /\ Ycx s bs tx msg fence first[(parent,previous)] /\YcG s parent previous/\ YLj s parent bs pl rows n bo arr tx log builder msg fence first/\Ywe s parent fence/\ Ykl s bs tx msg fence first parent.
  Definition Yg8p(x:state 64 F):=forall owns,Y7 x bs tx msg fence first owns ->forall b len,owns b len ->YGC x tx log b len ->YesC x log b len.
Definition Yg8q(x:state 64 F):=YfD bs pl rows n bo arr tx log builder msg fence first x/\ forall child rec parent previous kind message rest,YaC x child rec((parent,previous)::rest) ->Yju x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykl x bs tx msg fence first parent/\ (forall b len,YeY x parent b len ->YGC x tx log b len \/Yf1F x tx log b len).
Definition Yg8r(x:state 64 F)address lo:=YfD bs pl rows n bo arr tx log builder msg fence first x/\ forall child rec parent previous kind message rest,YaC x child rec((parent,previous)::rest) ->Yju x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykl x bs tx msg fence first parent/\ (~packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yg6L x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->forall b len,YeY x parent b len ->YGC x tx log b len \/Yf1F x tx log b len).
Lemma Yg8s x address lo:Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yg8r x address lo ->Yg8q x.
Proof.
intros Live(J&Fields);split;[exact J|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R&Keep).
refine(conj L(conj O(conj R _))).
destruct(classic(packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo))as[Clear|Bad].
- intros b len Seg;left;exact(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len Clear(or_introl Seg)).
- apply(Keep Bad);destruct(Yg6M x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live);tauto.
Qed.
Lemma Yg8t(start x s:state 64 F)child rec parent previous rest:Yw9 start x bs tx msg fence first ->Yf1G x s bs tx msg fence first log ->YLa x s log ->Yg8p x ->YaC x child rec((parent,previous)::rest) ->YH parent ->scratchStart<=w2n previous -> (forall b len,YeY x parent b len ->YGC x tx log b len \/Yf1F x tx log b len) ->Ycx x bs tx msg fence first[(parent,previous)] /\YcG x parent previous/\ (forall a,YeP x parent a ->w2n a<scratchStart ->memory s a=memory x a).
Proof.
intros((_&X) &CR)Words Pass Seed Ch Fr Low Keep.
destruct(X child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
pose proof(Tl parent previous(or_introl eq_refl))as P.
pose proof(CR child rec _ Ch)as C.
split.
- apply(YfHW x bs tx msg fence first _ _ C).
intros q[Eq|[]];right;now left.
- split;[exact P|intros a A Small].
destruct C as(owns&Rt&Res).
pose proof Rt as(hp&os&fs&ws&H&_).
pose proof(YfC x parent previous P)as Pair.
destruct(Yf8p x parent previous hp Pair H Fr a A)as[Bound|Bad];[|lia].
destruct(YLi x parent previous hp a Pair Fr H A Bound)as(b&len&R&Cont).
destruct(Res parent previous(or_intror(or_introl eq_refl))b len R)as(Own&_).
destruct(Keep b len R)as[Sep|Clear];[|exact(Words owns Rt b len Own Clear a Cont)].
pose proof(Seed owns Rt b len Own Sep)as Gr.
destruct Rt as(h&old&fresh&warm&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len Own)as(Lo&Size&Fit).
refine(proj2(Pass b len(fun _=>False)Lo Size _ Gr)a Cont).
intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit.
Qed.
Lemma Yg8u(start x ep s:state 64 F):Yb4 start x ->Yw9 start x bs tx msg fence first ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj s=Yj ep ->Yk4 x s ->Ycb x s bs tx msg fence first ->Yr0 x s bs tx msg ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YbF s msg ->Yf1G x s bs tx msg fence first log ->YLa x s log ->Yg8p x ->Yg8q x -> (Yg8o s/\ forall rc p,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rc) ->memory s rc=panSem.Word p -> (exists child prev rest,YaC x child rc((p,prev)::rest)) /\ forall b len,YcF s p b len ->YcF x p b len/\ exists owns,Y7 x bs tx msg fence first owns/\owns b len) \/exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yl s rec 16=panSem.Word(n2w 2).
Proof.
intros(child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf)Head Test Same Protection Pres Replay Tables Order Words Pass Seed(Jx&Fields).
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YF in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(change(FLOOKUP(globals(Yj ep))(strlit "cur_cont")=Some(ValWord rec));rewrite<-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yl s rec i=Yl x rec i).
{ intros i L;unfold Yl;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia. }
assert(Nz:Yl x rec 16<>panSem.Word(n2w 0)).
{ unfold Yl5 in Test;cbn[eval]in Test.
destruct(eval ep(Ybc(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(YlY _ _ _ _(YdQ ep _ rec 16 Ce)L)as E.
change(Yl(Yj ep)rec 16=panSem.Word tag)in E;rewrite<-Same in E.
change(Yl s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg7d x root stack child rec tail N Ch Pk Nz)as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
destruct(classic(kind=n2w 2))as[Eq|Kind].
{ right;exists rec;split;[exact Cs|rewrite R by lia;rewrite<-Eq;exact(proj1(proj2(proj2 Link)))]. }
left.
destruct(Fields child rec parent prev kind message rest(conj Act(conj Cur Ch))Link Kind)as(ParentLinks&Out&Logx&Keep).
assert(Low:scratchStart<=w2n prev)by(destruct Fc as(L&_);lia).
destruct(Yg8t start x s child rec parent prev rest Head Words Pass Seed(conj Act(conj Cur Ch))Fp Low Keep)as(Cx&Fullx&LowKeep).
destruct(Yg8n x s bs tx msg fence first parent prev Protection Pres Cx Fullx Logx LowKeep)as(C&Full&Logs).
pose proof C as(owns& (hp&os&fs&ws&_&_&Limit&_&_&FM&MF&FH&_) &_).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
destruct(YfzT s bs pl rows n bo arr tx log builder msg fence first parent prev Fp Full FM FS Logs)as(Own&Floor).
pose proof(proj1(YfSl x x child parent prev rest Pl ltac:(lia)Bank(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(Yfzf x fp child rec parent prev rest Fm Buf)as PB.
assert(St:Ya9 s child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Yg8i x s child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Lk:Yju s rec parent prev kind message).
{ unfold Yju;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link. }
destruct(Replay(YRL x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads&Cells).
pose proof(Yg8m x s parent msg Fp Protection Cells ParentLinks)as Links.
assert(Active:Ybi x child msg).
{ destruct Jx as(_& (ev0&r0&a&b&_&_&_& (Ev&_) &_&_&ChildLinks) &_).
unfold YF in Ev;rewrite Act in Ev;now injection Ev as<-. }
pose proof(Yg6H s child rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fc Rlo Ord St(Yg8j x s child rec Hi Keys4 Fc Rlo Top ActiveBuf) (Yg8m x s child msg Fc Protection Cells Active))as Joint.
split.
2:{ intros rc p C0 P0;rewrite Cs in C0;injection C0 as<-.
rewrite(proj1 Lk)in P0;injection P0 as<-.
split;[exists child,prev,rest;exact(conj Act(conj Cur Ch))|intros b len Alloc].
assert(K:forall a,YeP x parent a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
- pose proof(YfHP x s parent prev b len Fullx K T)as Old.
destruct Cx as(O&Rt&Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl x parent 88=panSem.Word l).
{ rewrite<-Slot;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl s l i=Yl x l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))]. }
split;[exact Joint|exists child,rec,parent,prev,kind,message].
assert(Above:w2n child+280<=w2n parent)by lia.
refine(conj St(conj Lk(conj Kind(conj Above(conj _(conj Fp(conj Low(conj Gp(conj Links(conj _(conj _(conj C(conj Full(conj Own(conj Floor Logs))))))))))))))).
- apply YdfE;exact(Yg8i x s parent rec Hi Keys4 Fp Rlo Top PlP).
- exact(Yg8j x s parent rec Hi Keys4 Fp Rlo Top PB).
- exact(Yg8k x s parent rec Hi Fp Rlo Top Out).
Qed.
End Parked.
End QbS0.
Module QbS1.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QzB QrX QCd QAJ QvD Qac Qmt QZ QbAP QSt QbAN QV7 QDD QUf QbAO QCR.
Theorem Yg8v {F} root(start s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YjW \/p=YlG) ->mapped s ->YH ev ->reached root start p s -> (forall f u,(f=YiJ \/f=Ydt) ->reached root start f s ->evaluate(f,s)=(None,u) ->(YeN u ev rec bs pl rows n bo arr tx log builder msg fence first/\ YAa u ev bs pl rows n bo arr tx log builder msg fence first)) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists q u,(q=YAM \/q=YuE) /\reached root start q u/\ (YeN u ev rec bs pl rows n bo arr tx log builder msg fence first/\ YAa u ev bs pl rows n bo arr tx log builder msg fence first) /\evaluate(q,u)=(r,t).
Proof.
intros Which M Fr Site Keep Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run,Site.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as AtRoll.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Roll))as AfterRoll.
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
pose proof(reached_child _ _ _ _ _ _ AfterRoll(seq_right_run _ _ _ _ Merge))as AfterMerge.
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
exists YAM,c;split;[now left|split;[eapply reached_child;[exact AfterMerge|exact(seq_right_run _ _ _ _ Refund)]|split;[|exact End]]].
destruct(Keep _ a(or_introl eq_refl)AtRoll Roll)as(Ia&Va);split.
+exact(YdfL a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account).
+exact(Yf6c a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account).
- destruct(Yqn Ydt _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Merge&End).
exists YuE,a;split;[now right|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Merge)]|split;[|exact End]]].
apply(Keep Ydt a(or_intror eq_refl));[eapply reached_child;[exact Site|apply seq_left_run]|exact Merge].
Qed.
Theorem Yg8w {F} root(start s t:state 64 F)p child ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YjW \/p=YlG) ->mapped start ->mapped s ->YH ev ->Ya s(strlit "child")child ->reached root start p s ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first -> (forall f u,((f=YiJ/\ ~Yf6e s child) \/ (f=Ydt/\ ~Yf6f s child ev)) ->reached root start f s ->evaluate(f,s)=(None,u) ->YeN u ev rec bs pl rows n bo arr tx log builder msg fence first/\ YAa u ev bs pl rows n bo arr tx log builder msg fence first) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first/\ YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Which M0 M Fr Ch At I V Changed Run Flow.
destruct(Yg8v root start s t p ev rec r bs pl rows n bo arr tx log builder msg fence first Which M Fr At)as(q&u&Q&Visit& [Iu Vu] &Result);try assumption.
{ intros f u[->| ->]Site E.
- destruct(classic(Yf6e s child))as[[A B]|No].
+split;[exact(YeX6 s u child ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Ch A B I E)|exact(Yf6g s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Ch(conj A B)V E)].
+apply(Changed YiJ u);auto.
- destruct(classic(Yf6f s child ev))as[Empty|No].
+split;[destruct Empty as(Gap&logs&tab&L&T&LC&TC);exact(Yf6d s u child ev rec logs tab _ _ _ _ _ _ _ _ _ _ _ _ M Ch Fr Gap L T LC TC I E)|exact(Yf6h s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1(proj1 I))Ch Empty V E)].
+apply(Changed Ydt u);auto. }
exact(Yf6Z u t q ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q(path_mapped _ _ _ _ M0 Visit)Fr Iu Vu Result Flow).
Qed.
End QbS1.
Module QbS2.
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
Import QT.
Open Scope N_scope.
Import QU QQ Qc9 Qap Qa2 Qpy Qa7 QaZ QJ QaM Qbr.
Import alignment.
Import Qbv Qco Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QaG Que Qaa QU QbD QSh Qco Qes Qbr Qc9.
Lemma Yg8x {F}(s:state 64 F)parent size:mapped s ->YH parent ->YF s parent ->Yhs s parent ->Ya s(strlit "out_size")size -> (size=n2w 0 \/eval s(YlN 128)=Some(ValWord(n2w 0)) \/ (Yad s parent/\exists off,Ya s(strlit "out_start")off/\ w2n off+w2n size<=w2n(load_table(memory s)parent 32))) ->Yyr s scratchStart(w2n parent).
Proof.
intros M Fr Active Stack Size Cases;exists size;split;[exact Size|intros len Len].
destruct Cases as[->|[Zero|((fp&Fp&Low&Length&Capacity) &off&Off&Fit)]].
- left;apply N.min_0_l.
- rewrite Zero in Len;injection Len as<-;left;apply N.min_0_r.
- destruct Stack as(b&sp&cap&saved&top&_&_&_&_&_&_&_&_&Saved&_&Order&Roof).
rewrite Fp in Saved;injection Saved as<-.
set(base:=load_table(memory s)parent 24)in*.
right;exists base,off;split.
+exact(Yfl s parent 24 base Active(Ycr s parent 24 M Fr ltac:(lia)eq_refl)(Ybx s parent 24)).
+split;[exact Off|].
assert(Add:w2n(base+off)%w=w2n base+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;pose proof(w2n_lt parent);lia. }
rewrite Add;lia.
Qed.
End QbS2.
Module QbS3.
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
Import QN QU Qap QQ QJ Qaa QaG QaQ QvD Qb2 QoL QrX QbD QSh QA1 QBa Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbOs QbS1 QbAU QbS2 Qtl QdU QSt QAJ Qbv Qtb QZ QVK Qao Qay QUO QCn QRk Qmt Q74.
Theorem Yg8y {F}(head s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YZ9 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfzO bs tx msg((old++fresh)++warm)parent fence in YjJ u parent P/\Yws u P) ->Ya u(strlit "out_start")(load_table(memory s)rec 72) ->Ya u(strlit "out_size")(load_table(memory s)rec 80) -> (p=YjW \/p=YlG) ->evaluate(p,u)=(None,v) ->Yyr v scratchStart(w2n parent).
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Above Sites Hoff Hsize Which Arm.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:YAa u parent bs pl rows n bo arr tx log builder msg fence first)by(left;unfold Yl;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=YiJ \/f=Ydt) ->evaluate(f,u)=(None,z) ->YeN z parent previous bs pl rows n bo arr tx log builder msg fence first/\ YAa z parent bs pl rows n bo arr tx log builder msg fence first/\Yf6v u z parent).
{ intros f z Case Run.
assert(Post:YeN z parent previous bs pl rows n bo arr tx log builder msg fence first/\ YAa z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall i,Yn8 i ->Yl z parent i=Yl u parent i)).
{ destruct Case as[->| ->].
- destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Run W)as(_&_&Iz&Vz&High&_).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yl;rewrite Mem;apply High;destruct Off as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YfzP head u z child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Run)as(_&Iz&Fields).
split;[exact Iz|split].
+left;rewrite Fields by(unfold YB3;cbn;tauto);unfold Yl;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold YB3;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(YjP u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf6y u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:YeN v parent previous bs pl rows n bo arr tx log builder msg fence first/\YAa v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yg8w p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Yl4 key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(Yg8x v parent(load_table(memory s)rec 80) (YI _ _ _ _ Arm M)Fr Ev StackP).
- unfold Ya;rewrite Words by auto;exact Hsize.
- destruct Win as[Z|Fit];[now left|right;right;split;[exact(Transfer Buf)|]].
exists(load_table(memory s)rec 72);split;[unfold Ya;rewrite Words by auto;exact Hoff|].
unfold load_table;unfold Yl in Fields;rewrite Fields by(unfold Yn8;auto);rewrite Mem;exact Fit.
Qed.
End QbS3.
Module QbS4.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QtL QF7 QjO Quj QJ Qcs Qab QPW Qco Qbv.
Theorem Yg8z {F} (s t:state 64 F)child rec parent previous kind msg result:result<>Error ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yju s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->exists(u last:state 64 F),reached finish_body s YeJ u/\FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")kind/\ Ya u(strlit "msg")msg/\ Yj u=Yj(YfY s parent previous) /\ evaluate(YeJ,u)=(Some result,last) /\ Yj last=Yj t/\ code u=code s/\ memaddrs u=memaddrs s/\ Ya u(strlit "child_mark")(load_table(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\ Ya u(strlit "out_start")(load_table(memory s)rec 72) /\ Ya u(strlit "out_size")(load_table(memory s)rec 80) /\ (forall flag,Yl s rec 64=panSem.Word flag ->Ya u(strlit "new_account_charged")flag).
Proof.
intros OK Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
pose proof(reached_root finish_body s)as Path.
destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbO6 _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YGJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybx s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybx s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybx s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybx s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
assert(Pre:evaluate(YcH,entry)=(None,entry)).
{ unfold YcH;cbn[drop_declarations Yh guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcH in Body';pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run YcH rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbO7 _ _ _ rest entry _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbO7 _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YGJ _ rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:try solve[unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QbS4.
Module QbS5.
Import Qb8r Qb8q.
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
Import QN Qap QQ QaQ Qb2 QoL QrX QbD QA1 QBa Qas QbOs QdU QZ QT QbS3 QbOt QbS4 QPW Qc8 QL9 Qcs Qey QfB QY5 Qct Qb8k Q1J QtD Qdu Qb5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yg90 {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ya9 s child rec ->Yju s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YX7 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->G t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Gl:G last).
{ refine(YfzQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop finish_body s s u last kind child parent previous rec result(w2n parent)Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Ev Iu Bu SO View Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia)_ Above Sites Flow Dispatch).
intros p v Which _ Arm.
exact(Yg8y head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
split.
- eapply Yf0N;[exact(eq_sym End)|exact(proj1 Gl)].
- exact(Yf0n bs pl bo msg tx head last t(f_equal(@memory _ _) (eq_sym End))(proj2 Gl)).
Qed.
End QbS5.
Module QbS6.
Import QaE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QZ.
Import asm.
Import QQ Qae Qat Qau QZ.
Import alignment.
Import Qpl Qb8w QbE Qdq Qko QeR Qat Qau Qbi QaD Qbm Qa0 QZ QaT Qap.
Import Parameters.
Import Qvo QzU Qb8x QQy.
Theorem Yg91 {F}(s t:state 64 F)child ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped s ->Ya s(strlit "child")child ->YH child ->w2n log+YP<=w2n tx ->Yks s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YjZ s msg 152 ->YjZ s msg 160 ->Yl s child 168=Yl s msg 152 ->Yl s child 176=Yl s msg 160 ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->Yks t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Ch Fr After Live L152 L160 C168 C176 Run.
pose proof Live as(_& (_&_&_&_&_&_&RT&_) &_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len)by auto.
pose proof RT as(hp&old&fresh&warm&Hp&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&Bo&Bf&Bw&G&U&OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in*.
assert(Layout:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(Yf12 s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:Yo wA<>Yo wK)by exact(Yf15 _ _ _ U).
pose proof RepA as((_&SA0) &_&_);pose proof RepK as((_&SK0) &_&_);cbn[record_offset]in SA0,SK0.
destruct(L152 hp Hp)as(r1&S1&T1).
assert(E1:r1=wA).
{ apply(Yf14 members);[exact U| |exact IA|].
- exact(YecQ s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2&S2&T2).
assert(E2:r2=wK).
{ apply(Yf14 members);[exact U| |exact IK|].
- exact(YecQ s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:Yl s child 168=Word(Yo wA))by(rewrite C168;exact S1).
assert(SK:Yl s child 176=Word(Yo wK))by(rewrite C176;exact S2).
pose proof(Yf17 s hp wA child Fr(proj1 T1)Lim)as K176.
destruct(Yf0y s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt&TAt&TKt&Dt&Bt&Keep&Keys).
pose proof(Yf0z s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:Yn t hp)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,Yn t hp0 ->hp0=hp)by(intros hp0 H0;unfold Yn in*;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(Fbs:Ypp s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:Ypp s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:Ypp s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold YD in*;lia]. }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Bwt:List.Forall2(YaU t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(New:Yhe t bs pl rows n bo arr tx log builder msg fence first hp old fresh[wA;wK]).
{ exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
destruct Live as(prior& (rn&L&Live) &Floor).
refine(Yf2v s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh[wA;wK]L(ex_intro _ prior(conj(ex_intro _ rn Live)Floor))Layout New(N.le_refl _)After Dt Bt(fun k I=>Keys k ltac:(cbn in I|-*;tauto)) (fun a=>Keep tx 72 a OwnTx) (fun a=>Keep log YP a ltac:(apply Cover;left;left;right;right;right;left;right;split;reflexivity))_).
intro Ext.
destruct(Ext hp old fresh[wA;wK]Layout)as(Gr&Sep).
assert(Cold:forall q,List.In q(L++fresh) ->forall b len cell,YV q b len ->YD b len cell ->memory t cell=memory s cell).
{ intros q I.
assert(Q:List.In q(L++members)).
{ apply in_or_app;apply in_app_or in I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Diff:forall z,List.In z[wA;wK] ->Yo q<>Yo z).
{ intros z Z;apply in_app_or in I as[I|I].
- apply(Sep q z I);apply in_or_app;now right.
- apply(Yf16(old++fresh)[wA;wK]q z U);[apply in_or_app;now right|exact Z]. }
exact(Yf13 _ _ wA wK q W(proj2 Gr q wA Q(in_or_app _ _ _(or_intror IA))(Diff wA ltac:(now left))) (proj2 Gr q wK Q(in_or_app _ _ _(or_intror IK))(Diff wK ltac:(right;now left)))). }
split;[|exact Cold].
intros h o f w Lay.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G2&_).
rewrite(Ht0 h H)in*.
assert(O:o=old).
{ apply(Yz4 t bs _ hp hp o old Bl Bot);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now left. }
assert(Ff:f=fresh).
{ apply(Yz4 t tx _ hp hp f fresh Tr Bft);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now right. }
assert(Ww:w=[wA;wK]).
{ apply(Yz4 t msg _ hp hp w[wA;wK]Wa Bwt);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;now right. }
subst o f w;split;[split;[|exact(proj2 Gr)]|exact Sep].
intros q I;apply in_app_or in I as[I|I];[|exact(proj1 Gt q I)].
destruct(proj1 Gr q(in_or_app _ _ _(or_introl I)))as((Base&Width&Wide&Rep) &Apart).
split;[|exact Apart];split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dt Bt).
exact(Cold q(in_or_app _ _ _(or_introl I))).
Qed.
End QbS6.
Module QbS7.
Import QcI.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QTB QKg QPs Q2V QbK QaV QaG QbQ QN QT QJ Qac QQ QaE QnT ProtectedGlobal QcK Qaq QaD Qas Qka Qrv QoD QbP Qae Qad Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QzU Qb51 QjJ Qf2 QUD Qaj Qyx Q9y.
Theorem Yg92 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->memory y=memory x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yks y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(pr0& (rn0&L0&N0&C0&D0&T0&R&O0) &_).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
apply(Yes2 x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yn in*;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
Lemma Yg93 {F} root(start:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x dst v,reached root start(panLang.Store de dv)x ->Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,w2n y+8<=w2n Yy ->misses_words y dst(flatten v)) ->Yez root start(fun x=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)(panLang.Store de dv).
Proof.
intros Before After Placed x r z At L E Flow.
destruct r as[res|];[destruct res;cbn in Flow;try contradiction;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E|].
destruct(YeTd x z de dv E)as(Lc&G&C&Keep).
pose proof L as(pr0& (rn0&L0&N0&C0&D0&T0&R&O0) &_).
pose proof R as(hp&old&fresh&warm&Hp&Al&Lim&_).
apply(Yes2 x z hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);[|rewrite G;reflexivity..|exact Before|exact After].
constructor;try assumption.
- unfold Yn;rewrite G;exact Hp.
- split;[lia|exact Lim].
- rewrite G;reflexivity.
- rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ E)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))).
- intros a Ba;apply Keep;intros dst v De Dv;exact(Placed x dst v At L De Dv a ltac:(change(w2n hp<=w2n Yy)in Lim;lia)).
Qed.
Theorem Yg94 {F} root(start:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args:mapped start ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcR root start(fun x=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)site(strlit "state_restore")args.
Proof.
intros Ms Tx Ord Low Regs Before After s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(Yec5 s args p ls rt(proj1 M)En)as ->.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- destruct(Y6t _ _ _ Run)as(w&W&_& ->).
apply(YYT w(empty_locals w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[reflexivity|].
match type of W with witer _ _ ?st _=>set(e:=st)in W end.
destruct(YYT s e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as(prior& (rn&L&N&Cap&D&T&R&O&E&Cv) &Floor).
exists prior;split;[|exact Floor].
assert(Me:mapped e)by exact M.
exact(Yes5 e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- subst tag;exfalso.
refine(YjH(Yh guestFn_state_restore,set_locals ls(dec_clock s))(proj1 M)_ _ _ Run exn eq_refl).
exact(YsZ s _ args _ ls rt(proj1 M)En restore_quiet).
Qed.
Import Q9h Qfz SiteTracker Qbs.
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(Ypj f))Yeu7.
Local Example nonjournal_finish:forallb(fun f=>match YB9 f with|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Lemma Yg95(x y:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros Before After E D B L;apply(Yg92 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Definition Yg96:= (forall site f args x body ls rt r z,finish_allow f=true ->lreach root start site x ->YJ site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YB9 f with|finish_free=>True|finish_other=>f<>strlit "state_restore" ->P z|_=>YRC x f args end) /\ (forall de dv x,Yec9(panLang.Store de dv)=true ->lreach root start(panLang.Store de dv)x ->P x ->exists ev,YF x ev/\YH ev).
Theorem Yg97:mapped start ->empty_word start ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yg96 ->ProofBatch0063.Qfz.Yyn root start P(Yh guestFn_finish_child).
Proof.
intros M Empty Tx Ord Low Regs Before After(Calls&Stores).
refine(Yeu6 root start P M(fun x y=>Yg95 x y Before After) (fun s t E=>YYT s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)_ _ _).
- intros k e K x r z Visit L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
apply(Yg92 x(set_global k v x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl);[|exact Before|exact After].
intros key I;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity];destruct K as[->| ->];cbn in I;repeat destruct I as[I|I];try contradiction;injection I as I;discriminate I.
- intros de dv H x r z Visit Live E Flow.
refine(Yg93(panLang.Store de dv)x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv Before After _ x r z(reached_root _ _)Live E Flow).
intros u dst val At L Dst Val a Below.
destruct(Ya3 _ _ _ _ At)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
destruct(Stores _ _ _ H Visit L)as(ev&Ev&Fr);destruct(Yse _ _ _ _ _(Y8 _ _ _ _ Visit)Empty)as(empty&Name).
cbn[Yec9]in H;destruct(Ykr de)as[k|]eqn:Off in H;[|discriminate H].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YZD _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YdhM _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);rewrite(Yd9U x de k ev dst Off Ev Dst).
cbn;split;[apply(Yrv ev(w2n k)a Fr Offset);change(w2n a+8<=scratchStart)in Below;lia|exact Logic.I].
- intros site f args Pick Here x body ls rt r z At L En Run Flow.
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
pose proof(Calls site f args x body ls rt r z Pick At Here L En Run Flow)as Site.
destruct(decide(f=strlit "state_restore"))as[->|Other].
{ exact(Yg94 root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args M Tx Ord Low Regs Before After x body ls rt r z Path L En Run Flow). }
destruct(classic(YB9 f=finish_other))as[Special|Standard].
{ rewrite Special in Site;exact(Site Other). }
assert(Layout:YRC x f args).
{ destruct(YB9 f)eqn:Kind;try contradiction;try exact Site.
unfold YRC;rewrite Kind;exact Logic.I. }
pose proof(Yeu1 x z f args body ls rt r Mx(Yse _ _ _ _ _ Path Empty)En Layout Run Flow)as S.
destruct S as(Keys&Words);pose proof Pick as Choice;unfold finish_allow,QPs.finish_allow in Choice;apply existsb_exists in Choice as(g&In&Same);apply bool_decide_spec in Same;subst g;pose proof(proj1(forallb_forall _ _)nonjournal_finish f In)as Static;change(match YB9 f with finish_other=>true|_=>binding_check f end=true)in Static;assert(Bind:binding_check f=true)by(destruct(YB9 f);try exact Static;contradiction);apply(Yes3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After(set_locals ls(dec_clock x))z body r(YYT x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Run); [intros key I;apply Keys;cbn in I|-*;tauto|intros key I;pose proof(proj1(forallb_forall _ _)Bind key I)as Checked;rewrite<-(YF6 x f args body ls rt(proj1 Mx)En)in Checked;exact(globals_check_sound key _(Yuj key 6)body Checked(set_locals ls(dec_clock x))z r(proj1 Mx)Run)|exact Words].
Qed.
End Finish.
End QbS7.
Module QbS8.
Import QZ QbS6 Qko QaV Qaq QJ Qac.
Import QbS7 Qb51 QzU Qb61 QR9 Q2V QPs SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaE Qas Qap QaG QQ Qa4 QCR Q7V QQW Q89 QpT QbQ Qka QT QN QaV QU QbP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qam Qakt Qaks QU4 Qby Qae Qad.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yg98(s t:state 64 F)child rv:mapped s ->Ya s(strlit "child")child ->YKQ(memory s)child 168 264 ->YKQ(memory s)child 176 272 ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Child A B Run L.
destruct(Yeu8 s t child rv M Child A B Run)as(Keys&Words).
apply(Yes3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros k In;refine(YbU k _(YbM k 12)(Yh guestFn_rollback_child_access)_ s t _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- exact Words.
Qed.
Lemma Yg99(s t:state 64 F)ev rv:mapped s ->YF s ev ->YH ev ->YeuH s ev ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Ev Fr Input Run L.
destruct(YeuI s t ev rv M Ev Fr Input Run)as((_&Words) &_).
destruct Input as(child&Ch&Gap&logs&tab&LogFit&TabFit&Logs&Table).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YeuG s t ev child logs tab rv(proj1 M)Ev Ch ltac:(change(dimword 64)with 18446744073709551616;lia)Gap LogFit TabFit Logs Table Run)as(G&_).
apply(Yes3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run); [intros;now rewrite G|intros;now rewrite G|exact Words].
Qed.
Lemma Yg9A(s t:state 64 F)ev rv:YF s ev ->YH ev ->empty_word s ->Ya s(strlit "n")(n2w 0) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros Ev Fr(empty&Empty)Arg Run L.
destruct(Y9C s t ev empty rv Arg Ev Empty Run)as(G&Words).
apply(Yes3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run); [intros;now rewrite G|intros;now rewrite G|].
intros a Low;apply Words;intros i In;apply(Yrv ev i a Fr); [destruct In as[<-|[<-|[<-|[]]]]|];lia.
Qed.
Theorem Yg9B(call z:state 64 F)ev len cap rv:mapped call ->YF call ev ->YH ev ->Ya call(strlit "n")len ->eval call(Ybc(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->P call ->P z.
Proof.
intros M Ev Fr Arg Cap Grow Run L.
pose proof L as(prior& (rn&rows0&_&_&_&_& (hp&old&fresh&warm&Ptr&Al&Max&_) &_) &_).
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yrv ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(YdfO call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydef call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydeb hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity|unfold top,Ydeb,Yac;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
apply(Yes2 call z hp top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Frame); [now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Before|exact After].
Qed.
End Footprints.
Import QbOv Qvo Qmt QeR QCn QRk QbRL Qmj QrX Qey QfB QI8 Qab.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Definition Yg9C(s:state 64 F)body(result:option(panSem.result 64)):=exists child rv,body=Yh guestFn_rollback_child_access/\result=Some(panSem.Return rv) /\ Ya s(strlit "child")child/\YH child/\YjZ s msg 152/\YjZ s msg 160/\ Yl s child 168=Yl s msg 152/\Yl s child 176=Yl s msg 160.
  Definition Yg9D(x s:state 64 F)body(result:option(panSem.result 64)):=exists child parent rv hp old fresh warm L,body=Yh guestFn_incorporate_child_on_success/\result=Some(panSem.Return rv) /\ reached Ydt x(Yh guestFn_incorporate_child_on_success)s/\ YH parent/\w2n child+280<=w2n parent/\YF s parent/\Ya s(strlit "child")child/\ YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in YjJ s parent R/\Yws x R.
Definition Yg9E(x s:state 64 F)body(result:option(panSem.result 64)):=exists child parent previous rv,body=Yh guestFn_incorporate_child_on_success/\result=Some(panSem.Return rv) /\ reached Ydt x(Yh guestFn_incorporate_child_on_success)s/\ YH parent/\w2n child+280<=w2n parent/\Ya x(strlit "child")child/\Ya s(strlit "child")child/\ YeN x parent previous bs pl rows n bo arr tx log builder msg fence first/\ Ycx x bs tx msg fence first[(parent,previous)] /\YcG x parent previous/\ Ykl x bs tx msg fence first parent/\ packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Lemma Yg9F x s body result:mapped x ->Yj s=Yj x ->Yg9E x s body result ->Yg9D x s body result.
Proof.
intros M Same(child&parent&prev&rv& -> & -> &Visit&Fr&Gap&Cx&Cs&Stack&Chain&Full&Logs&Live).
destruct(YN6 x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Apart).
destruct(YfzW x s child parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M Same Fr Gap Cx Stack Chain Full Logs Rows Apart)as(hp&old&fresh&warm&Lay&Both).
exists child,parent,rv,hp,old,fresh,warm,L.
assert(Ev:YF s parent)by(unfold YF;rewrite(f_equal(@globals 64 F)Same:globals s=globals x);exact(proj1(proj1 Stack))).
exact(conj eq_refl(conj eq_refl(conj Visit(conj Fr(conj Gap(conj Ev(conj Cs(conj Rows(conj Lay Both))))))))).
Qed.
Definition Yg9G:= (forall site f args x body ls rt r z,finish_allow f=true ->SiteTracker.lreach root start site x ->YJ site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YB9 f with|finish_free=>True|finish_copy=>Yeu2 x args|finish_other=>f<>strlit "state_restore" ->~handled_child_return(set_locals ls(dec_clock x))body r ->~Yg9C(set_locals ls(dec_clock x))body r ->~Yg9D x(set_locals ls(dec_clock x))body r ->~Yg9E x(set_locals ls(dec_clock x))body r ->P z|_=>YRC x f args end) /\ (forall de dv x,Yec9(panLang.Store de dv)=true ->SiteTracker.lreach root start(panLang.Store de dv)x ->P x ->exists ev,YF x ev/\YH ev).
Theorem Yg9H:mapped start ->empty_word start ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yg9G ->Yg96 root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Empty Before After(Calls&Stores);split;[|exact Stores].
intros site f args x body ls rt r z Pick Path Here L En Run Flow.
pose proof(Calls site f args x body ls rt r z Pick Path Here L En Run Flow)as H.
apply SiteTracker.Y8 in Path.
destruct(YB9 f)eqn:Kind;try exact H.
{ pose proof(Yeu4 f Kind)as ->;change(Yety x args).
exact(Yeu3 x z args body ls rt r(path_mapped _ _ _ _ M Path)En Run Flow H). }
intro Other;set(call:=set_locals ls(dec_clock x))in*.
assert(Mc:mapped call)by exact(path_mapped _ _ _ _ M Path).
assert(Ec:empty_word call)by exact(Yse _ _ _ _ _ Path Empty).
assert(Lc:P call)by exact(YYT x call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
destruct(classic(Yg9C call body r))as[(child&rv& -> & -> &Ch&Fr&A&B&C&D)|Cold].
{ exact(Yg91 call z child rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Mc Ch Fr After Lc A B C D Run). }
destruct(classic(Yg9D x call body r))as[(ch&p&rv&hp&old&fresh&warm&rows0& -> & -> &Visit&Fr&Gap&Ev&Ch&Live&Lay&Own&Union)|NoMerge].
{ exact(YfzV x call z ch p rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm rows0 Mc eq_refl Visit Fr Gap Ev Ch After Live Lay Own Union Run). }
destruct(classic(handled_child_return call body r))as[Done|No];[|exact(H Other No Cold NoMerge(fun R=>NoMerge(Yg9F x call body r Mc eq_refl R)))].
destruct Done as[child rv Ch A B|ev rv Ev Fr Input|ev rv Ev Fr Arg|ev len cap rv Ev Fr Arg Cap Grow].
- exact(Yg98 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z child rv Mc Ch A B Run Lc).
- exact(Yg99 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Mc Ev Fr Input Run Lc).
- exact(Yg9A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Ev Fr Ec Arg Run Lc).
- exact(Yg9B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev len cap rv Mc Ev Fr Arg Cap Grow Run Lc).
Qed.
End Finish.
End QbS8.
Module QbS9.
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
Import QF4 Qe0.
Import SiteTracker QFr QeS QtL QZ Qaq QN QT QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg9I {F}(e u:state 64 F)q args rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->kind<>n2w 2 ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "create_finish")args ->False.
Proof.
intros Cur Tag Other R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YGJ sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
cbn[eval set_var set_locals locals]in Test;rewrite !FLOOKUP_UPDATE in Test.
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord gwz))in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Z in Test;injection Test as<-.
pose proof(Ygi _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I.
Qed.
End QbS9.
Module QbSA.
Import QJn Q6g.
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
Import SiteTracker QvD QZ Qap QaG Qaq QQ Qae QN QT QJ Qac.
Open Scope N_scope.
Import QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhD QbRQ QbRn QbS8 Qbt Qko Qco Qb2 QrV QaV.
Import extra.
Lemma Yg9J {F}(e x z:state 64 F)q args rec kind child msg body ls rt r:mapped e ->YF e child ->YH child ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->kind<>n2w 2 ->Ybi e child msg ->YjZ e msg 152 ->YjZ e msg 160 ->lreach(Yh guestFn_finish_child)e q x ->YJ q(strlit "rollback_child_access")args ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yg9C msg(set_locals ls(dec_clock x))body r.
Proof.
intros M Ev Fr Cur Tag Kind(A&B)AA AK At Here Enter Run Flow.
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yg7q e x q args At Here)as[Bad|(ds&Ds&Mem&_&Keys& -> & ->)].
{ exact(False_rect _(Yg6V e rec kind Cur Tag Kind Bad)). }
cbn[YJ YiJ Y85]in Here;destruct Here as(_& <-).
destruct Enter as(vs&Args&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YF in Ev;rewrite(YW2 e ds Ds),Ev in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock ds))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 4)(Yh guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 Mx)Run). }
assert(Link:forall off,YjZ e msg off ->YjZ en msg off).
{ intros off L hp H.
change(Yn ds hp)in H;unfold Yn in H;rewrite Keys in H by discriminate.
destruct(L hp H)as(row&Slot&R);exists row;split.
- unfold Yl;rewrite(Mem:memory en=memory e);exact Slot.
- exact(Yh6 e en hp row Mem(eq_trans(proj2 Mx)(eq_sym(proj2 M)))(YID _ _ _ _ Path)R). }
exists child,rv;refine(conj eq_refl(conj eq_refl(conj Lm(conj Fr(conj(Link 152 AA)(conj(Link 160 AK)_)))))).
split;rewrite !Ybx,(Mem:memory en=memory e);[now rewrite A|now rewrite B].
Qed.
End QbSA.
Module QbSB.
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
Import QN QZ QPW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbRL Qmj QzU QaE Qab Qae Qpl Qat Qmi.
Lemma switch_packet_live {F}(e x s:state 64 F)parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj x=Yj(YfY e parent prev) ->Yj s=Yj x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live e e parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Frame Same Before After(prior&R&Fl&Apart).
pose proof R as(rn&L&_&_&_&_& (hp&old&fresh&warm&Ptr&Al&Lim&_) &_).
assert(Mx:memory x=memory e)by exact(f_equal(@memory 64 F)Frame).
assert(M:memory s=memory e)by exact(f_equal(@memory 64 F)(eq_trans Same Frame)).
assert(D:memaddrs s=memaddrs e)by exact(f_equal(@memaddrs 64 F)(eq_trans Same Frame)).
assert(B:be s=be e)by exact(f_equal(@be 64 F)(eq_trans Same Frame)).
assert(Gl:globals s=globals(YfY e parent prev))by exact(f_equal(@globals 64 F)(eq_trans Same Frame)).
assert(H:Yn s hp)by(unfold Yn;rewrite Gl;unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr).
exists prior;split.
- refine(Yes1 e s hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R _ _ _ _ Before After).
+constructor;try assumption;try solve[split;[lia|exact Lim]|intros;now rewrite M];rewrite Gl;unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- split;[exact Fl|].
intros h r P(Base&Width&Wide&Content)Reg.
unfold Yn in H,P;rewrite H in P;injection P as<-.
unfold YcF,YeY,Yl;unfold Yau;cbn beta.
unfold YcF,YeY,Yl;rewrite Mx.
specialize(Apart hp r Ptr);unfold Yau,YcF,YeY,Yl in Apart.
apply Apart;[|exact Reg].
refine(conj Base(conj Width(conj Wide _))).
apply(Ymt s e hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros;now rewrite M.
Qed.
End QbSB.
Module QbSC.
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
Import Parameters.
Import QU QN Qap QQ QoL QrX QZ QT Qc8 QL9 Qey QfB Qct QbRL QaE Qnc QI8 SiteTracker QaG Qaq QJ Qac QhD QbRQ QbS8 Qbt QrV QaV QbSB QbRP QbRp Qmt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg9K {F}(e x z:state 64 F)q args rec kind child parent prev message body ls rt r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped e ->Ya9 e child rec ->Yju e rec parent prev kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YH parent ->YX7 e parent ->YfD bs pl rows n bo arr tx log builder msg fence first e ->Ycx e bs tx msg fence first[(parent,prev)] ->YcG e parent prev ->Ykl e bs tx msg fence first parent ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live e e parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->lreach(Yh guestFn_finish_child)e q x ->YJ q(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yg9E bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r.
Proof.
intros M Stack Link Kind Gap Fr Saved Joint C Full Logs Before After Live At Here Enter Run Flow.
pose proof Stack as(Ev&Cur&_).
pose proof Link as(_&_&Tag&_).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yg7t e x q args At Here)as[Bad|(ds&Ds&Mem&_&Keys& -> & ->)].
{ exact(False_rect _(Yg6V e rec kind Cur Tag Kind Bad)). }
cbn[YJ Ydt]in Here;destruct Here as(_& <-).
pose proof Enter as(vs&Args&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YF in Ev;rewrite(YW2 e ds Ds),Ev in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock ds))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 8)(Yh guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 Mx)Run). }
pose proof(Yg6T e ds rec parent prev kind message Cur Link Kind Ds)as Frame.
assert(Index:YeN ds parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf e child rec parent prev bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Dom:memaddrs ds=memaddrs e)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byte:be ds=be e)by exact(f_equal(@be 64 F)Frame).
assert(ChainD:Ycx ds bs tx msg fence first[(parent,prev)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Full.
- intros k InK;apply Keys;destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
assert(Pd:YcG ds parent prev).
{ apply(YoF e ds parent prev Full Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by discriminate;auto. }
assert(Ld:Ykl ds bs tx msg fence first parent).
{ intros l data cap Slot Data Cap Small Low;unfold Yl in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Logs l data cap Slot Data Cap Small Low)as(High&owns&Rt&O).
split;[exact High|exists owns;split;[|exact O]].
apply(Yji e ds bs tx msg fence first owns Rt Dom Byte).
- intros k InK;apply Keys;destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;now rewrite Mem. }
assert(Visit:reached Ydt ds(Yh guestFn_incorporate_child_on_success)en).
{ eapply reached_child;[apply reached_root|eapply called_run;exact Enter]. }
exists child,parent,prev,rv.
refine(conj eq_refl(conj eq_refl(conj Visit(conj Fr(conj Gap(conj _(conj Lm(conj Index(conj ChainD(conj Pd(conj Ld _))))))))))).
- unfold Ya;now rewrite(YW2 e ds Ds).
- exact(switch_packet_live e ds en parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Frame eq_refl Before After Live).
Qed.
End QbSC.
Module QbSD.
Import QaV Qaq QJ.
Import QzU Qb61 QR9 Q2V QPs SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas Qap QaG QQ QT QN QaV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbS8 QbS9 QSA Qzp Qc8 QbSA QoL QbRJ QbRM QbSC QbRL Qey QfB QI8 QL9 Qct QaE.
Definition message_writers:=map strlit["incorporate_child_on_success"].
Lemma Yg9L f:finish_allow f=true ->List.In f message_writers \/YB9 f=finish_free \/YB9 f=finish_local \/f=strlit "create_finish" \/f=strlit "state_restore" \/f=strlit "frame_exception" \/f=strlit "rollback_child_access" \/f=strlit "stack_push" \/f=strlit "set_retdata" \/f=strlit "memcpy".
Proof.
unfold finish_allow;rewrite existsb_exists;intros(g&I&E);apply bool_decide_spec in E;subst f.
unfold finish_names in I;cbn[map List.In]in I.
repeat destruct I as[<-|I];try contradiction;first[solve[right;left;reflexivity]|solve[right;right;left;reflexivity]|solve[left;unfold message_writers;cbn[map List.In];auto 6]|right;right;right;auto 8].
Qed.
Section Message.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Local Abbreviation root:=(Yh guestFn_finish_child).
Definition Yg9M:=forall site f args x body ls rt r z,List.In f message_writers ->SiteTracker.lreach root start site x ->YJ site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YB9 f with|finish_free=>True|finish_copy=>Yeu2 x args|finish_other=>~handled_child_return(set_locals ls(dec_clock x))body r ->~Yg9C msg(set_locals ls(dec_clock x))body r ->~Yg9D bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r ->~Yg9E bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r -> (f=strlit "incorporate_child_on_success" ->exists rec parent,FLOOKUP(globals start)(strlit "cur_cont")=Some(ValWord rec) /\memory start rec=panSem.Word parent/\ ~packet_live start start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo/\ Yg6L start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo) ->P z|_=>YRC x f args end.
Theorem Yg9N child rec parent previous kind message:mapped start ->P start ->Ya9 start child rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n child+280<=w2n parent ->YX7 start parent ->Ycx start bs tx msg fence first[(parent,previous)] ->YcG start parent previous ->Ykl start bs tx msg fence first parent ->Yju start rec parent previous kind message ->kind<>n2w 2 ->YH child ->YH parent ->YfD bs pl rows n bo arr tx log builder msg fence first start -> (forall q t args,lreach root start q t ->YJ q(strlit "memcpy")args ->Yeu2 t args) -> (forall q t args,lreach root start q t ->YJ q(strlit "stack_push")args ->YRC t(strlit "stack_push")args) -> (forall q t args body ls rt r z,lreach root start q t ->YJ q(strlit "set_retdata")args ->QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->Yah r ->handled_child_return(set_locals ls(dec_clock t))body r) ->Yg9M ->Yg9G root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Stack Before After Gap Saved Chain Full Logs Link Kind Fc Fp Joint Copy Push Ret Sites.
pose proof Link as(Par&_&Tag&_);pose proof Stack as(A&C&_).
assert(Local:forall q u,SiteTracker.lreach root start q u ->exists ev,YF u ev/\YH ev).
{ intros q u;exact(YfQo start u q child rec parent(proj1 M)A C Par Fc Fp). }
split;[|intros d v x _ R _;exact(Local _ x R)].
intros q f args x body ls rt r z Pick R Here Px En Run Flow.
destruct(Yg9L f Pick)as[I|[Free|[Loc|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
- pose proof(Sites q f args x body ls rt r z I R Here Px En Run Flow)as H.
destruct(YB9 f);try exact H.
intros _ Done Cold Merge Packet;apply(H Done Cold Merge Packet).
intros Eq;subst f;exists rec,parent;split;[exact C|split;[exact Par|]].
assert(No:~packet_live start start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
{ intro Rsv;apply Packet.
exact(Yg9K start x z q args rec kind child parent previous message body ls rt r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Stack Link Kind Gap Fp Saved Joint Chain Full Logs Before After Rsv R Here En Run Flow). }
split;[exact No|].
destruct(Yg6M start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);tauto.
- rewrite Free;exact Logic.I.
- rewrite Loc;unfold YRC;rewrite Loc;exact(Local q x R).
- exfalso;exact(Yg9I start x q args rec kind C Tag Kind R Here).
- change(YB9(strlit "state_restore"))with finish_other;intro Ne;contradiction.
- exfalso;exact(Yfsf start x q args R Here).
- change(YB9(strlit "rollback_child_access"))with finish_other.
intros _ _ NoWarm;exfalso;apply NoWarm.
pose proof(YRL start bs pl rows n bo arr tx log builder msg fence first Joint)as(_&_&AA&AK).
destruct Joint as(_& (ev&rc&a&b&_&_&_& (Ev&_) &_&_&Links) &_).
unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
exact(Yg9J start x z q args rec kind child msg body ls rt r M A Fc C Tag Kind Links AA AK R Here En Run Flow).
- change(YB9(strlit "stack_push"))with finish_stack;exact(Push q x args R Here).
- change(YB9(strlit "set_retdata"))with finish_other.
intros _ Bad;exfalso;exact(Bad(Ret q x args body ls rt r z R Here En Run Flow)).
- change(YB9(strlit "memcpy"))with finish_copy;exact(Copy q x args R Here).
Qed.
End Message.
End QbSD.
Module QbSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgl QaA QgH Qh6 QbQ Qb4 QN QQ QtD Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA1 Qb5 QaG Qb51 QzU Qno Qas QaE.
  Theorem Yg9O {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Live s ->Ycs t ->evaluate(Yyh,s)=(None,t) ->G t/\Live t.
Proof.
intros G Live Before After Ms Gs Ls Stack Run.
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yvn en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
{ eapply YwU;[exact Ms|exact D|exact B|exact Keys|exact(K _ ltac:(do 3 right;now left))|intros;apply Words;lia|exact Gs]. }
apply(YYT u(set_locals(locals s)u)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
apply(Yes3 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)Before After en u YnY _(YYT s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ls)Body).
- intros key I;apply Keys;apply in_or_app;now left.
- intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Bound;apply Words;lia.
Qed.
End QbSE.
Module QbSF.
Import QbJ QbRM QbRN QbRL QbRS Q2V Qb9S Qb55 Qb91 Q6B QbZ.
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
Import QN QQ QA1 Qas QT Qcs QtD Qdu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaR QbS0 QcE QZ Qup Qno QaE QbS5 Qab QJ QzL QcK Qgl FrameIterationWork Qdz QsB Qm2 Qag Qb4 QU QfD Qlx.
Local Example YfE:Ypj(strlit "finish_child")=Yh guestFn_finish_child.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg9P {F}(ep y:state 64 F):mapped ep ->evaluate(Ygx,ep)=(None,y) ->exists en z,Yj en=Yj ep/\reached Ygx ep Qcs.finish_body en/\ ((exists rv,evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) /\Yj y=Yj z) \/ (exists exn,evaluate(Qcs.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\ exists h u,Yj h=Yj z/\evaluate(Yyh,h)=(None,u) /\Yj y=Yj u)).
Proof.
intros M Run.
set(x:=set_var(strlit "err2")(ValWord(n2w 0))ep).
assert(At:reached Ygx ep YI4 x)by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
unfold Ygx in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
match type of Run with context[if ?c then _ else _]=>destruct c end;[|discriminate Run].
destruct(evaluate(YI4,_))as[o u]eqn:Ci in Run;injection Run as Eo Ef;subst o y.
change(evaluate(YI4,x)=(None,u))in Ci.
unfold YI4 in Ci;rewrite evaluate_eqn in Ci;cbn[evaluate_body]in Ci.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Ci;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Ci;[|discriminate].
destruct(clock x=?0)eqn:Tick in Ci;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Ci.
assert(Enter:QJ.entry_call x(strlit "finish_child")[]b ls rt)by(exists vs;auto).
pose proof(YF6 x _[]b ls rt(proj1 M)Enter)as Eb;rewrite YfE in Eb;subst b.
set(en:=set_locals ls(dec_clock x)).
assert(Site:reached Ygx ep Qcs.finish_body en).
{ eapply reached_child;[exact At|eapply called_run;exact Enter]. }
destruct(evaluate(_,_))as[[res|]z]eqn:B in Ci;[destruct res as[| | | |v|tag exn|evt]|];try discriminate.
- destruct(negb _)in Ci;[discriminate|];injection Ci as<-.
exists en,z;split;[reflexivity|split;[exact Site|left;exists v;split;[exact B|reflexivity]]].
- destruct(bool_decide _)eqn:T in Ci;[|discriminate].
apply bool_decide_spec in T;subst tag.
exists en,z;split;[reflexivity|split;[exact Site|right;exists exn;split;[exact B|];idtac]].
destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))as[sh|]in Ci;[|discriminate].
destruct(_&&_)%bool in Ci;[|discriminate].
exists(set_var(strlit "err2")exn(set_locals(locals x)z)),u;split;[reflexivity|split;[exact Ci|reflexivity]].
Qed.
Import QbSD QaG QbSE Qct Qaj.
Import QbS8 QbS7 Qb51 QbP QbQ QaD SiteTracker.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Abbreviation Move:=(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Let Live:=Yh2(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Local Abbreviation Shift:=(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yg9Q(en z:state 64 F):=Live z \/Yg9G Qcs.finish_body en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Definition Yg9R(x en z:state 64 F):= ((exists start,Yb4 start x/\Yw9 start x bs tx msg fence first) /\ Yg8r bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96) /\ (forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 16=panSem.Word(n2w 2) ->G z/\Yg9Q en z) /\ (Yg8o bs pl rows n bo arr tx log buf msg fence first en ->Yg9Q en z \/ (forall rec parent,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent -> (exists child prev rest,YaC x child rec((parent,prev)::rest)) -> ~packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->Yg6L x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->Yg9M en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)))) \/G z/\Yg9Q en z.
Definition Yg9S(x en z y:state 64 F):=(G y/\Live y) \/Yg9R x en z.
Definition Yg9T(x y:state 64 F):Prop:=forall ep,evaluate(Qdz.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->Yk4 x ep ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo x Ygx ep ->evaluate(Ygx,ep)=(None,y) ->Ycs y/\ forall en,Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->G en ->Live en ->Yk4 x en -> (forall z rv,evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z ->Yg9S x en z y) /\ (forall z exn,evaluate(Qcs.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg8V en \/Yg9S x en z y)).
Theorem Yg9U(x y:state 64 F):mapped x ->Ycs x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->Yg9T x y ->(G y/\Yeuf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\ (Ya y(strlit "go")(n2w 0) \/Ycs y/\Live y).
Proof.
intros M(ev0&r0&Fr0&RecLow&_&Act0&Cur0&Empty&_)Lx Fit Before After LowLog Addr Pl Bo Gx Done Run Sites.
destruct(YeuV x y Done Run)as(ep&_&Epi&Branch).
pose proof(Sites ep Epi)as Child.
pose proof(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After LowLog Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YI _ _ _ _ Epi M)as Me.
assert(Tx:88<=w2n tx)by lia.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Yes6 x ep bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)M Lx Tx Addr LowLog Reg Before After Epi)as Le.
destruct Branch as[(Stop&Root)|(Test&At&Arm)].
- split;[|now left]. split.
2:{ right;exists ep,y;exact(conj Me(conj Le(conj Root eq_refl))). }
destruct(evaluate_invariants _ _ _ _ Root)as(D&_&B&_).
assert(K:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals y)k=FLOOKUP(globals ep)k).
{ intros k Key;refine(Yao k(fun _=>false)_(YoO,ep)(proj1 Me)Key _ _ Root).
apply forallb_forall;intros item _;reflexivity. }
eapply YwU;[exact Me|exact D|exact B| |apply K;reflexivity|intros;now rewrite(YO6 _ _ Root)|exact Ge].
intros k InK;unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;apply K;reflexivity.
- destruct(Child Ge Le High Test At Arm)as(Stack&Body).
enough(Both:G y/\Live y)by exact(conj(conj(proj1 Both)(or_introl(proj2 Both)))(or_intror(conj Stack(proj2 Both)))).
destruct(Yg9P ep y Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Move ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact Me).
pose proof(YpL x ep en High(Ynq ep en Same))as Hentry.
pose proof(Shift ep en Same Le)as Len.
assert(Een:empty_word en)by exact(Yse _ _ _ _ _ Visit(Yse _ _ _ _ _ At Empty)).
destruct(Body en Same Visit Gen Len Hentry)as(Normal&Raised).
assert(Post:forall result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->Yg9R x en z ->G z/\Yg9Q en z).
{ intros result Flow Eval[((start&Bank&Head) &Fields&Create&Msg)|Gz];[|exact Gz].
pose proof(YBX x ep en bs tx msg Replay(YAX ep en bs tx msg Same))as Ext.
pose proof(YpV en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfr x ep en bs tx msg fence first Pres(Ya0 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf1H x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8p bs tx log msg fence first x).
{ intros owns RT b len O Sep.
exact(Yf2c x bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)owns b len Lx RT O Sep). }
destruct(Yg8u bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(YesH x ep en log Same Pass)Seed(Yg8s bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Fields))as[(Entry&Back)|(ptr&Cur&Tag)];[|exact(Create ptr Cur Tag)].
specialize(Msg Entry).
destruct Entry as(J&child&rec&parent&prev&kind&message&St&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Rlog).
split.
2:{ destruct Msg as[Direct|Sites0];[exact Direct|right].
pose proof St as(Ac&Cur&_).
assert(Fc:child=ev0).
{ unfold YF in Ac,Act0.
rewrite(proj1(proj2 Hentry)_(or_introl eq_refl))in Ac;rewrite Act0 in Ac;now injection Ac. }
assert(CurX:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(proj1(proj2 Hentry)_(or_intror(or_introl eq_refl)));exact Cur. }
assert(WordX:memory x rec=panSem.Word parent).
{ rewrite CurX in Cur0;injection Cur0 as<-.
rewrite<-(proj1 Hentry rec RecLow);exact(proj1 Link). }
assert(Sites1:Yg9M en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)).
{ destruct(classic(packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)))as[Clear|Bad].
- pose proof(Yg6N x ep en parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)M Tx Addr LowLog Reg Before After Epi Same(YesH x ep en log Same Pass) (proj2(Back rec parent Cur(proj1 Link)))Clear)as Safe.
intros site f args u body ls rt r end0[<-|[]]Reach Here Pu Entry Run0 Flow0.
change(YB9(strlit "incorporate_child_on_success"))with finish_other.
intros _ _ _ _ Conflict;destruct(Conflict eq_refl)as(rc&p&C0&P0&Fail&_).
rewrite Cur in C0;injection C0 as<-;rewrite(proj1 Link)in P0;injection P0 as<-;contradiction.
- apply(Sites0 rec parent CurX WordX(proj1(Back rec parent Cur(proj1 Link)))Bad).
destruct(Yg6M x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx);tauto. }
destruct(Yg6o head en child rec parent prev kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Men Gen J St Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor)as(Copy&Push&Ret).
refine(Yg9N en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)child rec parent prev kind message Men Len St Before After Above Saved C Pk Rlog Link Kind ltac:(now rewrite Fc)Fr J Copy _ Ret Sites1).
intros site u args Reach Here.
destruct(Push site u args Reach Here)as(Act&_&Write).
exists parent;exact(conj Act(conj Fr Write)). }
exact(Yg90 head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Men Gen J St Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval). }
assert(Keep:forall result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->Yg9S x en z y ->(G y/\Live y) \/G z/\Live z).
{ intros result Flow Eval[End|P];[now left|right].
destruct(Post result Flow Eval P)as(Gz&L);split;[exact Gz|].
destruct L as[L|Lex];[exact L|].
pose proof(Yg97 _ en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Men Een Tx Addr LowLog Reg Before After(Yg9H _ en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Men Een Before After Lex))as Pb.
refine(Pb _ _ _(SiteTracker.lr0 _ _)Len Eval _);destruct Flow as[(v& ->)|(v& ->)];[exact Logic.I|reflexivity]. }
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&H&Catch&U)].
+destruct(Keep _(or_introl(ex_intro _ rv eq_refl))Return(Normal z rv Return Frame))as[End|(Gz&Lz)];[exact End|].
exact(conj(Move z y Frame Gz)(Shift z y Frame Lz)).
+destruct(Raised z exn Throw)as[Room|P];[exfalso;exact(Yg8W en z exn Men Room Throw)|].
destruct(Keep _(or_intror(ex_intro _ exn eq_refl))Throw P)as[End|(Gz&Lz)];[exact End|].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Throw Men)).
enough(Both:G u/\Live u)by exact(conj(Move u y U(proj1 Both))(Shift u y U(proj2 Both))).
refine(Yg9O head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Before After Mh(Move z h H Gz)(Shift z h H Lz)_ Catch).
destruct Stack as(ev&rec&Fr&Lo&Gap&St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YiU y u ev rec);[|exact St].
change(Yx(Yj u)=Yx(Yj y));now rewrite U.
Qed.
End Finish.
End QbSF.
Module QbSG.
Import Qaz Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import QbEY QaR Qnc Qb4 QaF Qb1 QeY Qap Qae.
Definition Yg9V {F}(s:state 64 F)bs tx msg fence first:=exists P,Y7 s bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88) /\P(YE bs)64.
Lemma owned_packet_frame {F}(s t:state 64 F)bs tx msg fence first:Yj t=Yj s ->Yg9V s bs tx msg fence first ->Yg9V t bs tx msg fence first.
Proof.
intros Frame(P&R&W);exists P;split;[|exact W].
apply(Yji s t bs tx msg fence first P R(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
- intros k _;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);now rewrite Frame.
- intros a _;change(memory(Yj t)a=memory s a);now rewrite Frame.
Qed.
Lemma Yg9W {F}(s t:state 64 F)bs tx msg fence first ev rec(op:word 8):YerW op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yg9V s bs tx msg fence first ->Yg9V t bs tx msg fence first.
Proof.
intros Price Fetch M Fr Gap Ex Call(P&R&W).
pose proof R as(h&_&_&_&H&A&Max&_).
destruct(YH0 s t ev rec h op(or_introl Price)Fetch M Fr(YcS s ev rec Ex)Gap(proj1 Ex)H Max Call)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
exists P;split;[|exact W].
apply(YfSu s t bs tx msg fence first P P(w2n bs)R R(proj1 W) (N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros hp Hp a _ Bound;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep a Bound).
Qed.
End QbSG.
Module QbSH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD.
Import Parameters.
Import QzU Q80 QaE Qb50 Qb68 Qdw Q6W Qas Qwr QnT QbRL Qmj Qby QaJ QDW Qat Qbh Qpl QcF.
Section Packet.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(fun x:state 64 F=>fun parent=>packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
  Lemma Yg9X(head:state 64 F)owns:YaV head bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->sourceBase<=w2n bs ->YHc head tx log address ->forall parent,Live head parent.
Proof.
intros T Cover Low Seed.
pose proof(YC8 head bs tx msg fence first owns _ Cover T)as Tables.
destruct(Yeud head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low(N.le_refl _)Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
intro parent;exists nil;split.
2:{ split;[apply Yerx|intros hp0 r H R(q& [] &_)]. }
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
  Lemma Yg9Y(s t:state 64 F)parent hp stop:Live s parent ->table_heap_frame s t hp stop ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall b len,YcF t parent b len ->YcF s parent b len \/w2n hp<=w2n b) ->Live t parent.
Proof.
intros(prior&R&Fl&Apart)Frame J L C Before After Step.
exists prior;split;[exact(Yes1 s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior R Frame J L C Before After)|].
split;[exact Fl|].
intros h r H Rt Registered b len c k Alloc Seg.
destruct Frame as[Ptr Top Al(Mono&Max)Bs Ts Dom Byte Words].
destruct R as(rn&rows0&_&_&_&_& (p&old&fresh&warm&Lay) &_&Ext&Cover).
pose proof(Ydo s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YE6 s bs pl rows n bo arr tx log builder msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq&_).
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcE s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:Ybl t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t hp stop _ _ _(table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A(_&End);apply Words;destruct(Bounds d m A)as(_&_&Bound);lia. }
assert(q=r)by exact(Yba t stop h q r Ready Rt Eq);subst q.
destruct(Step b len Alloc)as[Old|New];[exact(Apart hp r Ptr Rq Registered b len c k Old Seg)|].
right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
Qed.
End Packet.
End QbSH.
Module QbSI.
Import QaJ Qat Qpl QzU QaV Qbc Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaF Qap QQ Qae QZ Qab QaJ.
Open Scope N_scope.
Import Qfx Qfa Qaa Qao Qay QgH QaF.
Import Ast.
Import QN Qh6.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas Qa4 QZ QfB Qey Qmi QbRL Qmj Qoa Qb5m Qb56.
Lemma Y54 {F}(s t:state 64 F)ev parent previous:Yp3 s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcG s parent previous ->forall b len,YcF t parent b len ->YcF s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &c&P&Data&Cap&Small&Heap& ->)].
- left;apply(YDb s t parent tab b len Tab);[apply(High parent 136);lia| |exact T].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite(High parent 88 ltac:(lia)ltac:(lia)),L in P;injection P as<-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Data;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
right;exists l,c;auto 8.
Qed.
Lemma Yg9Z {F}(s t:state 64 F)op fuel:mapped s ->eval s Yar=Some(ValWord op) ->Yyl YcN fuel op=true ->evaluate(Yz,s)=(None,t) ->forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
assert(Keep:forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Run Ok;exact(Yetj(Ya2 s op)z op fuel r M eq_refl Check Run Ok key In). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run Logic.I).
- pose proof(YI _(Ya2 s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yj t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run eq_refl)).
exact(YbU key _(YbM key 6)YnY ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
Import Qbu.
Definition Y4E {F}(s:state 64 F)tail bs pl rows n bo arr tx log buf address msg fence first lo:=forall parent previous:word 64,List.In(parent,previous)tail ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Lemma Yg9a {F}(s t:state 64 F)tail bs pl rows n bo arr tx log buf address msg fence first lo:Yj t=Yj s ->Y4E s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y4E t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Frame Sep p r I.
destruct(Sep p r I)as(prior&R&Fl&Clear).
exists prior;split;[exact(YLw s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split;[exact Fl|]].
intros h q H Ready Reg b len c k Alloc Seg.
assert(Mem:memory t=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Hs:Yn s h)by(unfold Yn;rewrite<-(f_equal(@globals _ _)Frame:globals t=globals s);exact H).
assert(Rs:Ybl s h q).
{ destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt t s h h _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl); [symmetry;exact(f_equal(@memaddrs _ _)Frame)|symmetry;exact(f_equal(@be _ _)Frame)|intros;now rewrite Mem]. }
apply(Clear h q Hs Rs Reg b len c k);[|exact Seg].
unfold YcF,YeY,Yl in Alloc|-*;now rewrite Mem in Alloc.
Qed.
End QbSI.
Module QbSJ.
Import Qbc Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaF QQ Qae.
Open Scope N_scope.
Import Qaa QaF.
Import Ast.
Import QN.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qa4 QfB QbSH Qoa Qb56 Qx8 QeY QbSI QDv QmM Qb1 Qs7 Qbu Qb4 Qb5n Q1t QFI.
Lemma Yg9b b:95<=b<=127 ->YVs(n2w b)=true.
Proof.
intros Range;pose proof(YbuF b Range)as Leaf.
unfold routed_leaf in Leaf;unfold YVs.
destruct(Ygr _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
apply forallb_forall;intros key In.
pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
cbn[Q1t.push_leaf call_global_check];rewrite Q;reflexivity.
Qed.
Lemma Yg9c {F}(s t:state 64 F)(op:word 8):YrB(w2n op)=true ->mapped s ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C M Fetch Run.
destruct(YfLF op C)as[Static|[Push|[Swap|[Data|[([|] &E)|([|] &E)]]]]].
{ exact(Yg9Z s t _ 3 M Fetch Static Run). }
{ exact(YVB s t _ M Fetch(Yg9b _ Push)Run). }
all:apply(YVB s t _ M Fetch);[apply YesI;unfold YHN,YNP in*;lia|exact Run].
Qed.
Theorem Yg9d {F}(s t:state 64 F)ev rec tail root stack(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YrB(w2n op)=true ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaE s ev rec ->YzI s tail ->evaluate(Yz,s)=(None,t) ->Y4E s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y4E t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After Check Fetch M N Exec Tl Run Sep p r I.
pose proof(Sep p r I)as Live.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(YH0 s t ev rec hp op(or_introl(YfLF op Check))Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(Ye2F s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(_&Obs).
destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fp).
assert(Hi:Yp3 s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yq in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Yg9c s t op Check M Fetch Run)as J.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yg9Y bs pl rows n bo arr tx log buf address msg fence first lo s t p hp hp Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- intros b len U;left;exact(Y54 s t ev p r Hi Fp Above(Tl p r I)b len U).
Qed.
End QbSJ.
Module QmB.
Import QcE QbRK QDh QbSG Qw2 QaD QDv QaE Qbu QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbS FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbSJ QbSI QbRL Qas QbJ Q6B QCW Qhb Qhh QmM QKN Qa2 Qar Qai Qcc Qaw Qah Qcj Qbp.
Section Prefix.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Sep:=(fun x:state 64 F=>fun tail=>Y4E x tail bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygn(s:state 64 F):=Yw9 start s bs tx msg fence first/\Yg9V s bs tx msg fence first/\ forall ev rec tail,YaC s ev rec tail ->Sep s tail.
Lemma YZs(s:state 64 F):Ygn s ->Ygn(dec_clock s).
Proof.
intros(H&W&A);split;[exact(YfX3 start s bs tx msg fence first H)|].
split;[exact(owned_packet_frame s(dec_clock s)_ _ _ _ _ eq_refl W)|].
intros ev rec tail(E&R&C).
apply(Yg9a s(dec_clock s)tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl).
exact(A ev rec tail(conj E(conj R(Yhj(dec_clock s)s ev rec _ eq_refl C)))).
Qed.
Lemma Yg9e(s t:state 64 F)k:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->Ygn s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k -> (YfEW s t k ->Ygn t) ->Ygn t.
Proof.
intros Before After M(P&Witness&Sep0)Arena Run Work Rest.
split;[exact(YfX4 start s t k bs tx msg fence first M P Arena Run Work(fun O=>proj1(Rest O)))|].
destruct P as((B&X) &_).
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
pose proof(Sep0 ev rec tail(conj Ev(conj Cur Spill)))as SepS.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfEX s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(proj2(Rest Other))|].
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(Ym9 s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)]; [exact(proj2(Rest(or_introl Finish)))|].
destruct(YrB(w2n b))eqn:Cb;[|exact(proj2(Rest(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch Cb)))))))].
set(en:=Ybp(YaZ s)pc)in*.
split.
{ exact(owned_packet_frame u t _ _ _ _ _ End(Yg9W en u bs tx msg fence first ev rec b(YfLF b Cb)Fetch M Fr Gap Live Call(owned_packet_frame s en _ _ _ _ _ eq_refl Witness))). }
intros ev' rec' tail'(E&R&C).
pose proof(proj1 Next)as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ C)as Eq;injection Eq as<-.
apply(Yg9a u t tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply(Yg9d en u ev rec tail root stack b bs pl rows n bo arr tx log buf address msg fence first lo Before After Cb Fetch M Nest Live Full Call).
exact(Yg9a s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl SepS).
Qed.
End Prefix.
Definition Yg9f {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y).
Theorem Yg9g input ctxt s0 k lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower) ->YB QG.entry_call start(lower) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in forall head,reached QG.entry_call start driver head ->Yw9 start(Ydf head)bs tx msg fence first -> (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->Yb4 start(Ydf head) ->Yg9f start head lower bs pl rows n bo arr tx log buf address msg fence first lo -> (forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YfEW(dec_clock x)y j ->Head y) ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Head x/\Yb4 start x.
Proof.
intros D start U P Before After Head head At Seed Packets SeedB Short Next x Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- split;[|exact SeedB];split;[exact Seed|];split.
{ destruct(Packets tx)as(prior& (rn&L&_&_&_&_&Rt&_) &_).
apply(owned_packet_frame head(Ydf head)_ _ _ _ _ eq_refl).
exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact Rt|split;[apply Ylb|left;left;right;right;right;left;left;left;split;reflexivity]]. }
intros ev rec tail C;apply(Yg9a head(Ydf head)tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl).
intros p r _;exact(Packets p).
- pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
destruct(IH On ltac:(lia))as(Hx&Bx).
pose proof(YZs start bs pl rows n bo arr tx log buf address msg fence first lo x Hx)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yme start x Yce(lower)M(Qaw.Yaa guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(Yaz YA YR(dec_clock x))as(j&W).
split;[|exact(Yg6I input ctxt s0 k lower head x y j D U P At Past On Step Active Time Bx W(Short x y j Past On Step Active Time Live Bx W))].
exact(Yg9e start bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y j Before After(path_mapped _ _ _ _ M Visit)Live Arena Step W(Next x y j Past On Step Active Time Live Bx W)).
Qed.
Import QcE QoY QdM.
  Lemma YB0 {F}(start start' s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Yj t=Yj s ->Yb4 start' t ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->Ygn start' bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Frame Bank(((_&X) &R) &Witness&Sep).
pose proof(Yfze start' t Bank)as B.
assert(M:memory t=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(D:memaddrs t=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(C:forall e r tail,YaC t e r tail ->YaC s e r tail).
{ intros e r tail(E&K&Ch);rewrite G in E,K;exact(conj E(conj K(Yhj t s _ _ _(eq_sym M)Ch))). }
split;[split;[split;[exact B|]|]|split;[exact(owned_packet_frame s t _ _ _ _ _ Frame Witness)|]].
- intros e r tail Ct.
destruct(X e r tail(C e r tail Ct))as((l&Xl) &Pk).
destruct B as(ev&rec&tail' &root&stack&Live&Nest&Spill&_).
pose proof(proj1 Live)as(Et&Crt&_).
destruct Ct as(E&K&Ch).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in K;injection K as<-.
pose proof(YmQ t ev rec _ Spill _ Ch)as Eq;injection Eq as<-.
split;[exists l;exact(YfR s t root stack ev rec tail' l Nest(f_equal(@Yx F)Frame)D Xl)|].
exact(YfRc s t root stack ev rec tail' Nest(proj1(proj2(proj1(proj2 Xl))))M Pk).
- intros e r tail Ct;exact(Yib s t _ _ _ _ _ _ M G D(f_equal(@be 64 F)Frame)(R e r tail(C e r tail Ct))).
- intros e r tail Ct;exact(Yg9a s t tail bs pl rows n bo arr tx log buf address msg fence first lo Frame(Sep e r tail(C e r tail Ct))).
Qed.
End QmB.
Module QbSK.
Import QbRJ Qb9E QaG QnJ QcE QKN QaH QbSF QmB Qb2 QoL QBa Qc8 QaQ QI8 QbJ.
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
Import QN QA1 Qas Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcE QZ Qup Qno Qab QJ QzL Qgl FrameIterationWork Qdz Qb4 QfD.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=Yh2(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition parent_fields(x:state 64 F):=YMT x bs tx msg/\ (forall ev,YF x ev ->Ybi x ev msg) /\ forall child rec parent previous kind message rest,YaC x child rec((parent,previous)::rest) ->Yju x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykl x bs tx msg fence first parent.
Let LP:=Yg9Q(F:=F)bs pl rows n bo arr tx log buf msg fence first packet address.
Let Post:=Yg9S head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Definition Yg9h(x en z y:state 64 F):Prop:= (G y/\Live y) \/ (G z/\LP en z) \/ (parent_fields x/\ forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 16=panSem.Word(n2w 2) ->G z/\LP en z).
Lemma Yg9i start x:Yb4 start x ->Ycs x ->YbF x msg ->Live x ->YMT x bs tx msg -> (forall ev,YF x ev ->Ybi x ev msg) ->YfD bs pl rows n bo arr tx log builder msg fence first x.
Proof.
intros(ev&r&tail&root&stack& ((E&_) &_) &_&_&_&_&Buf&_) (child&rec&Fr&Low&Gap&St)Order(prior& (rn&L&_&_&_&_&Tables&_) &_)Reads Links.
pose proof(proj1 St)as Act;unfold YF in E,Act;rewrite E in Act;injection Act as<-.
exact(Yg6H x ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap St Buf(Links ev E)).
Qed.
Lemma Yg9j start s x en z y:Yj x=Yj s ->Yb4 start x ->Ycs x ->YbF x msg ->Live x ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->Yg9h x en z y ->Post x en z y.
Proof.
intros Frame Bank Stack Order Lx Sep[Direct|[End|((Reads&Links&Fields) &Create)]].
- now left.
- right;right;exact End.
- destruct(YB0 start start s x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Frame Bank Sep)as(Head&_&All).
pose proof(Yg9i start x Bank Stack Order Lx Reads Links)as J.
right;left;refine(conj(ex_intro _ start(conj Bank Head))(conj(conj J _)(conj Create _))).
+intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))).
+intros _;right;intros rec parent _ _(child&prev&rest&Chain)Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
Definition Yg9k(x y:state 64 F):Prop:=forall ep,evaluate(Qdz.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->Yk4 x ep ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo x Ygx ep ->evaluate(Ygx,ep)=(None,y) ->Ycs y/\ forall en,Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->G en ->Live en ->Yk4 x en -> (forall z rv,evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z ->Yg9h x en z y) /\ (forall z exn,evaluate(Qcs.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg8V en \/Yg9h x en z y)).
Theorem Yg9l start s x y:Yj x=Yj s ->Yb4 start x ->Ycs x ->YbF x msg ->Live x ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->Yg9k x y ->Yg9T head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Frame Bank Pl Order Lx Sep Sites ep E A B C D H Run.
destruct(Sites ep E A B C D H Run)as(Stack&Body);split;[exact Stack|].
intros en Same At Gen Len Protect.
destruct(Body en Same At Gen Len Protect)as(Ret&Err);split.
- intros z rv R Z;exact(Yg9j start s x en z y Frame Bank Pl Order Lx Sep(Ret z rv R Z)).
- intros z exn R;destruct(Err z exn R)as[Room|Rest];[now left|right;exact(Yg9j start s x en z y Frame Bank Pl Order Lx Sep Rest)].
Qed.
End Finish.
Import Qa3 Qbp FrameIterationWork QaP Qao Qay.
Definition Yg9m {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YfEW(dec_clock x)y j ->Head y).
Import Qhh.
  Lemma YtZ {F}(start s t:state 64 F):Yj t=Yj s ->clock t<=clock s ->Yb4 start s ->Yb4 start t.
Proof.
intros Frame Cut(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
assert(M:memory t=memory s)by exact(f_equal(@memory 64 F)Frame).
destruct(YZa start s t root stack ev rec tail Nest Spill L Cut ltac:(intros;now rewrite M))as(Sp&La).
exists ev,rec,tail,root,stack;split.
- change(Qb1.YaE(Yj t)ev rec);now rewrite Frame.
- split;[exact Nest|split;[exact Sp|split;[exact La|split;[now rewrite M|]]]].
change(QbD.Yad(Yj t)ev/\ exists fp,FLOOKUP(globals(Yj t))(strlit "frame_mem_ptr")=Some(ValWord fp) /\ parked_buffers(memory(Yj t))fp((ev,rec)::tail)=true).
rewrite Frame;exact(conj Buf Ch).
Qed.
End QbSK.
Module QbSL.
Import Qbc QaV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF.
Import Parameters.
Import QgA QadU QeU QaF Qb4s Qadi Qw4 QDb Qb4 QFI Qx8.
Lemma read_price_cases(op:word 8):YerW op -> (YdCE(w2n op)=true \/YerS(w2n op)=true) /\ (YdCe(w2n op)=true \/w2n op=231 \/w2n op=232).
Proof.
unfold YdCe,YerS,YdCd,YdCE,YdBU.
repeat rewrite orb_true_iff;repeat rewrite andb_true_iff;repeat rewrite N.leb_le;repeat rewrite N.eqb_eq.
intros[S|[P|[Sw|[C|[([] &J)|([] &X)]]]]];unfold YHN,YNP in*;tauto.
Qed.
Import QYZ QrX QdE Qb4h Qb4i.
Theorem Yg9n {F}(s t:state 64 F)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ytg s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\ Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Check Fetch M Ix(ev&rec&a&b&Fr&Low&Gap&L)Call.
assert(Same:forall z r,evaluate(dispatcher,Ya2 s(w2w op))=(r,z) ->Yah r ->Yj z=Yj s).
{ intros z r Run Good.
destruct Check as[(Pop&Zero)|(Byte&owner&m&flag&Static)].
- exact(Yer5(Ya2 s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(Yeqx(w2n op)(Ya2 s(w2w op))z owner m flag r Byte eq_refl(proj1 M)Static Run Good)). }
split.
- exact(proj2(Ydf3 s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap(conj(proj1 L)Ix) (fun z r Run Good=>YkO s z ev rec bs pl rows n bo arr tx log builder msg fence first(Same z r Run Good) (conj(proj1 L)Ix))Call)).
- exists ev,rec,a,b;refine(conj Fr(conj Low(conj Gap _))).
exact(YdC5 s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L(fun z r Run Good=>YgQ s z ev rec bs pl rows n bo arr tx log builder msg fence first a b(Same z r Run Good)L)Call).
Qed.
End QbSL.
Module QbSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc Qap Qaa QZ QaG QaF QJ.
Open Scope N_scope.
Import Parameters.
Import QQ Qfh Qmy QZ Qaa Qak Qaq QaV QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdJ QQR Qmx Qg0 Qb4r QZL Qf4 QadU QgA.
Definition Yg9o {F}(origin x:state 64 F)ev rec:=YTD origin x ev rec/\ forall off,off=168 \/off=176 ->Yl x ev off=Yl origin ev off.
Lemma Yg9p {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:Ytk f=Some cost ->mapped s ->YH ev ->YJ site f args ->forall p ls rt r z,Yg9o origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yg9o origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z(Live&Slots)Entry Body Good.
split;[exact(YerQ origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros off Choice;rewrite<-(Slots off Choice).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*.
unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YEV en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
unfold Yl;apply(proj2(proj2(YGT en z ev sp v Ev Read Body))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+unfold Yl;now rewrite(f_equal fst(YR8 en z tag ex(proj1 M)Body):memory z=memory en).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy en z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
unfold Yl;apply Mem;left;rewrite Yq by lia;lia.
Qed.
Theorem Yg9q {F}(s t:state 64 F)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ys1 s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros(other&Active&Short)Fetch M(ev&rec&a&b&Fr&Low&Gap&L)Call.
pose proof L as(St&G);unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
exists ev,rec,a,b;refine(conj Fr(conj Low(conj Gap _))).
apply(YdC5 s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Good;set(en:=Ya2 s(w2w op))in*.
assert(Data:forall x y,Yx y=Yx x ->Yg9o s x ev rec ->Yg9o s y ev rec).
{ intros x y Eq(A&B);split;[exact(Ye1r s x y ev rec Eq A)|].
intros off H;unfold Yl;rewrite(f_equal fst Eq:memory y=memory x);exact(B off H). }
destruct(YerP ev rec(fun x=>Yg9o s x ev rec) (fun x H=>proj1(proj1 H))Data(fun site x=>Yg9p s site x ev rec)en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Run Good)as((Stack&Keys&Heap) &Slots).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Stack|apply(YAQ s z bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption].
- intros k In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End QbSM.
Module QbSN.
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
Import Qw4 QrX Qa2 QnA Qb4s QmE Qb4t.
Theorem Yg9r {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ybw s ev 16=0 ->w2n op<>71 ->w2n op<>74 ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Height NoBalance NoBlob Fetch M Fr Low Gap Live Run.
destruct(YerS(w2n op))eqn:Extra;[exact(YerT s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Extra Fetch M Fr Low Gap Live Run)|].
destruct(YdCE(w2n op))eqn:Static;[exact(Ydf8 s t ev rec op bs pl rows n bo arr tx log builder msg fence first(or_introl Static)Fetch M Fr Low Gap Live Run)|].
apply(YerL s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first);try assumption.
rewrite Height;destruct(N.eq_dec(YvA(w2w op))0)as[Z|NZ];[destruct(YerV op Z Extra Static);contradiction|lia].
Qed.
End QbSN.
Module Qiq.
Import QoL QbSK QbSL QbSM Qa2 Qb6C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaG QaH QJ Qaf Qa3 FrameIterationWork Qb7 QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qac Qt4 QbS FrameIterationWork QaC.
Import Parameters.
Import QgA QadU QNh QTa QnA QeU QsM QAA QbRJ Qb9E Qb2 QoP QcE QbD QKF Qbp QaF Qb4s QbCN QmE Qf4 QbSN Qadi Qw4 QDb Qb4 QFI Qx8.
Lemma read_price_cases(op:word 8):YerW op -> (YdCE(w2n op)=true \/YerS(w2n op)=true) /\ (YdCe(w2n op)=true \/w2n op=231 \/w2n op=232).
Proof.
unfold YdCe,YerS,YdCd,YdCE,YdBU.
repeat rewrite orb_true_iff;repeat rewrite andb_true_iff;repeat rewrite N.leb_le;repeat rewrite N.eqb_eq.
intros[S|[P|[Sw|[C|[([] &J)|([] &X)]]]]];unfold YHN,YNP in*;tauto.
Qed.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Ym3 F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 F=>Yff x bs pl rows n bo arr tx log builder msg fence first).
Definition Yvr(x:state 64 F):=Ix x/\W x.
Lemma Y35(x y:state 64 F):Yj y=Yj x ->Yvr x ->Yvr y.
Proof.
intros E(I&B);split;[exact(YNW x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|exact(Yoz bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.
Lemma Yg9s(x start:state 64 F):Yvr x ->Yb4 start x ->YfD bs pl rows n bo arr tx log builder msg fence first x/\(forall ev,YF x ev ->Ybi x ev msg).
Proof.
intros(I&W0) (ev&r&tail&root&stack& ((E&_) &_) &_&_&_&_&Buf&_).
pose proof W0 as(c&rec&a&b&Fr&Lo&Gap&St&_&_&Links).
pose proof(proj1 St)as A;unfold YF in E,A;rewrite A in E;injection E as<-.
split.
- split;[exact I|split;[exact W0|exists c,rec;exact(conj Fr(conj Gap(conj St Buf)))]].
- intros u U;unfold YF in U;rewrite A in U;now injection U as<-.
Qed.
  Definition Y11(head a b:state 64 F):Prop:=exists pre next,driver_prefix head pre/\Yam Yap pre=true/\ evaluate(YR,dec_clock pre)=(None,next) /\Yam Yap next=true/\ Yj a=Yj(dec_clock pre) /\Yj b=Yj next/\ clock b=clock next/\clock b<clock pre.
Definition Yg9t(head:state 64 F)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Y11 head a b ->~Yev3 a -> ~Ya b(strlit "go")(n2w 0) ->Yvr a ->Yvr b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Y11 head a b ->Yvr a -> (~Ydf7 a op ->~Ye6 a op -> (forall ev,YF a ev ->Ybw a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yf6n a op ->~Ye6 a op ->W b)).
Theorem Yg9u head lower:mapped head ->Yvr head ->Yg9t head lower ->forall x,driver_prefix head x ->lower<=clock x ->reached driver head Yce x/\(Yam Yap x=true ->Yvr(dec_clock x)).
Proof.
intros Mh Seed(Finish&Other)x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply Yaxn|intros _;exact(Y35 head(dec_clock(Ydf head))eq_refl Seed)].
- destruct(Yfo u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,Yj a=Yj(dec_clock u) ->Yj b=Yj v ->clock b=clock v ->Y11 head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(YbN6 driver head _ v(YN _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Yfo _ Again)as(ww&Test&Pos&_).
pose proof(YcJ(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
eapply(Y35 fin);[reflexivity|].
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl));[|exact Go|exact(Y35 _ _ Frame Live)].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdCm mid ep(YN _ _(proj1 Mh)_ _ Site)Ok)|exact(YdD1 mid ep z(YN _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Yeup mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMy ep fin Exit).
+eapply(Y35 out);[reflexivity|].
set(a:=Ybp(YaZ(dec_clock u))pc)in*.
pose proof(Y35(dec_clock u)a eq_refl Live)as La.
destruct(YVI a out Body)as(op&Fetch).
destruct(Other a out op Site Fetch Body Bound(Origin a out eq_refl eq_refl eq_refl)La)as(Index&More).
pose proof(path_mapped _ _ _ _ Mh Site)as Ma.
destruct La as(I&Wa).
destruct(classic(Ytg a op))as[Early|Late].
{ exact(Yg9n a out op bs pl rows n bo arr tx log builder msg fence first Early Fetch Ma I Wa Body). }
assert(Post:Ix out).
{ destruct Wa as(ev&rec&ca&cb&Fr&Lo&Gap&Stack&_).
assert(Standard:Ydf7 a op ->Ix out).
{ intro Test;exact(proj2(Ydf8 a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch Ma Fr Lo Gap(conj Stack I)Body)). }
destruct(classic(Ydf7 a op))as[Test|No];[exact(Standard Test)|].
destruct(classic(YerW op))as[Price|Unpriced].
- destruct(proj1(read_price_cases op Price))as[Sw|Ext];[apply Standard;now left|].
exact(proj2(YerT a out ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Ext Fetch Ma Fr Lo Gap(conj Stack I)Body)).
- pose proof(proj1 Stack)as Active.
destruct(classic(Ys1 a op))as[(c&E&Short)|Enough].
+unfold YF in E,Active;rewrite Active in E;injection E as<-.
exact(proj2(YerL a out ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Short Fetch Ma Fr Lo Gap(conj Stack I)Body)).
+destruct(classic(Ix out))as[Yes|Miss];[exact Yes|apply(Index No ltac:(unfold Ye6;tauto))].
intros c E Zero;unfold YF in E,Active;rewrite Active in E;injection E as<-.
destruct(classic(w2n op=71 \/w2n op=74))as[Yes|Not];[exact Yes|exfalso;apply Miss].
exact(proj2(Yg9r a out ev rec op bs pl rows n bo arr tx log builder msg fence first Zero ltac:(tauto)ltac:(tauto)Fetch Ma Fr Lo Gap(conj Stack I)Body)). }
split;[exact Post|].
*destruct(classic(Yf6n a op))as[Test|No].
2:{ destruct(classic(Ys1 a op))as[Short|Enough].
{ exact(Yg9q a out op bs pl rows n bo arr tx log builder msg fence first Short Fetch Ma Wa Body). }
destruct(classic(YerW op))as[Price|Unpriced];[|exact(More Post No ltac:(unfold Ye6;tauto))].
destruct(proj2(read_price_cases op Price))as[Old|Ext].
- exfalso;apply No;left;now left.
- exact(YfHp a out(w2n op)bs pl rows n bo arr tx log builder msg fence first Ext Fetch Ma Wa Body). }
destruct Wa as(ev&rec&ca&cb&Fr&Lo&Gap&L).
exists ev,rec,ca,cb;refine(conj Fr(conj Lo(conj Gap _))).
destruct Test as[Test|Test].
-- exact(YdCh a out ev rec op bs pl rows n bo arr tx log builder msg fence first ca cb Test Fetch Ma Fr Lo Gap L Body).
-- exact(YdC6 a out ev rec(w2w op)3 bs pl rows n bo arr tx log builder msg fence first ca cb Test Fetch Ma Fr Lo Gap L Body).
Qed.
End Joint.
Import QnJ Qas Qb4 QbRL.
Theorem Yg9v {F} (head:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address:let builder:=BuilderKeyBuffer buf in mapped head ->Ycs head ->YbF head msg -> (forall ev,YF head ev ->Yad head ev) -> (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)) -> (YMT head bs tx msg/\(forall ev,YF head ev ->Ybi head ev msg)) ->Yg9t bs pl rows n bo arr tx log builder msg fence first head lower ->forall pre,driver_prefix head pre ->Yam Yap pre=true ->lower<=clock pre ->Yvr bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros builder M(ev&rec&Fr&Lo&Gap&St)Order Buf Packets(Seed&Links)Steps pre Prefix On Time.
pose proof(proj1 St)as E.
destruct(Packets ev)as(prior& (rn&L&_&_&_&_&Tables&_) &_).
destruct(Yg6H head ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Seed Fr Lo Gap St(Buf ev E) (Links ev E))as(I&W&_).
destruct(Yg9u bs pl rows n bo arr tx log builder msg fence first head lower M(conj I W)Steps pre Prefix Time)as(_&Live).
exact(Live On).
Qed.
Lemma Yg9w {F}(start pre:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yvr bs pl rows n bo arr tx log builder msg fence first(dec_clock pre) ->Yb4 start pre ->YfD bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros R B;exact(proj1(Yg9s bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)start R(YtZ start pre(dec_clock pre)eq_refl(N.le_sub_l _ _)B))).
Qed.
End Qiq.
Module Qmq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import QaM Qwt Qbs Qan QmQ Qmo QG.
Import Qlc.
Import QN QJ ProtectedGlobal.
Import Qaq Qav Qae.
Import alignment.
Import Qan QmQ QaS Qqp Qfd.
Import words alignment.
Import panSem panProps.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq QQ QG SiteTracker Qae.
Import extra.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QaS Qav Qbs Qmo QG Qan QmQ Qqp Qfd.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Import QbFL.
Lemma Yg9x:forallb(YaD YfWl writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yg9y {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YfWl p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YfWn YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfWn YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfWn Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybxj entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Yom YGs c(w2n YG)Cc _ YfWl Yg9x Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Import QYS QaF Qae.
  Theorem YVU {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yz u ->Y7Y u.
Proof.
intros M Base Reach.
assert(Ob:YfWl Yz=true)by(vm_compute;reflexivity).
split;[exact(YG8 s u Yz M Base Ob Reach)|].
intros hp Hp;destruct(Yg9y s u Yz M Base Ob Reach)as(hp' &H&L1&L2).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact L1.
Qed.
End Qmq.
Module QbSO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 QtL Qap SiteTracker QbRO QJ QQ QT QN QAJ ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QaH Qah Qbp Qcs QG Qa3 QaP QaQ FrameIterationWork.
Import QRz Qlc Qav Qmo Qf7 Qae Qaw QbP.
Definition Yg9z(p:prog 64):=match p with|Dec k One(Var Global g)(Dec child One(Var Global e)_)=>bool_decide(k=strlit "rec") &&bool_decide(g=strlit "cur_cont") &&bool_decide(child=strlit "child") &&bool_decide(e=strlit "ev") |_=>false end.
Example child_return_heap_checks:forallb(YaD Yg9z Qlc.writer_family)(functions guestAst)=true/\ forallb(YaD Yg9z Ykd)(functions guestAst)=true/\ excludes_site Yg9z Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgA0 input ctxt s0 k fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcs.finish_body fin ->exists hp ew,Yn fin hp/\w2n hp<=scratchStart/\FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros D start Hit;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct child_return_heap_checks as(Writers&Init&First).
destruct(YdbN start fin Yg9z Qcs.finish_body M(Yaa _ _ _ D)Writers Init eq_refl eq_refl First eq_refl Hit)as(hp&H&_&Bound&_).
destruct(Ye8 input ctxt s0 k _ _ fin(strlit "evm_empty")D Hit(or_introl eq_refl))as(ew&E).
exists hp,ew;auto.
Qed.
End QbSO.
Module QbSP.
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
Import QaG QJ QT Qap QQ ProtectedGlobal QcK Qk2 SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QG QpI Qbk.
Import QSu QRp QaG QU QT Qac QQ QZ ProtectedGlobal Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qbk Qac Qes.
Import QcS RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QG QT QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK Qac Qbk.
Import extra.
Import Qvj.
Import Qvs QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QvD QAJ Qmt QZ Qap QaG Qes QQ Qae QT QJ QU Qac Qab.
Import Qtl Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QU QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qbk Qac.
Import Qes Qvw PlacedSites.
Import QcS Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO QAJ ProtectedGlobal.
Import QaQ QXe QKP QbD Qtl QvD QbRr Qmt QCn QRk Qvs QhD.
Import Qef.
Import Q7l Qbk Qae QcS QbRy Qac Qbp QaP QaH Qbu Qa2 QaG QU QPP QQh Qow Quj QbX Qap QCu QQ.
Import QtL Qkz QVW QjO QF7 Qadj.
Import FrameIterationWork Qa3 QZ Qab Qcs QeG QJ QG QT.
Import QaX.
Import ffi.
Import Qqb QaMp Qa2 QCJ QzL.
Import QP2 Qtl SiteTracker QF4 Qe0 QtL QjO QvD QAJ Qmt Qap QaG Qes QQ QT QJ QU Qac.
Import Qat Quw Qab.
Import QaH Qbp Qcs QG Qa3 QaP QKP QaQ QbD QZ FrameIterationWork.
Import Qlc Qae Qtd QhD QUo QXe QbSO.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YgA1 {F}(fin:state 64 F)(ev parent:word 64):mapped fin ->YF fin ev ->YH ev ->YH parent ->w2n ev<=w2n parent ->YqF fin ev ->forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ D))as Md.
assert(Ch:Ya ds(strlit "child")ev)by(unfold Ya;rewrite(YW2 fin ds D);exact Ev).
assert(Rd:YqF ds ev).
{ apply(Yfso fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Y8 _ _ _ _ D))|exact Ready]. }
exact(Yfsn ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.
  Theorem YgA2 input ctxt s0 k(fin:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcs.finish_body fin -> ((forall a,parent_watch parent prev a ->YeK(w2n a)(globals fin))) -> (mapped fin) -> (FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) -> (FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) -> (memory fin rec=Word parent) -> (Yl fin rec 0=panSem.Word parent) -> (YH child) -> (YH parent) -> (w2n child+280<=w2n prev) -> (w2n prev+104<=w2n parent) -> (scratchStart<=w2n prev) -> (Yhs fin parent) -> (Yl fin parent 144=panSem.Word rd) -> (Yl fin parent 216=panSem.Word cp) -> ((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) -> (Yl fin parent 8=panSem.Word base) -> (Yl fin parent 16=panSem.Word sp) -> (Yl fin parent 232=panSem.Word cap) -> (w2n sp<w2n cap) -> (w2n cap<=1024) -> (w2n base+32*w2n cap<=w2n parent) -> ((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) -> (holds(suspended_output parent rec)(memory fin)) -> (Yad fin parent) -> (FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) -> (w2n fp<=w2n prev) -> ((forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart)) -> ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16)) -> ((forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) -> (YqF fin child) -> ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid child)) -> ((forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev))) ->YGz fin child rec parent prev.
Proof.
intros D start Reach H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H18 H19 H20 H21 H22 H23 H24 H26 H27 H28 H29 H32 H33 H35 H36 H37 H38.
destruct(YgA0 input ctxt s0 k fin D Reach)as(hp&ew&Hp&Hpl&Emp).
assert(Room:Yss fin parent prev)by(destruct H14 as[Z|L];[left;rewrite H13,Z;reflexivity|right;exists rd,cp;auto]).
assert(Le:w2n child<=w2n parent)by lia.
assert(Roll:forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent)by exact(YgA1 fin child parent H1 H2 H6 H7 Le H36).
exists rd,cp,hp,ew,base,sp,cap,fp.
split;[exact H0|].
split;[exact H1|].
split;[exact H2|].
split;[exact H3|].
split;[exact H4|].
split;[exact H5|].
split;[exact H6|].
split;[exact H7|].
split;[exact H8|].
split;[exact H9|].
split;[exact H10|].
split;[exact H11|].
split;[exact H12|].
split;[exact H13|].
split;[exact H14|].
split;[exact Hp|].
split;[exact Hpl|].
split;[exact Emp|].
split;[exact H18|].
split;[exact H19|].
split;[exact H20|].
split;[exact H21|].
split;[exact H22|].
split;[exact H23|].
split;[exact H24|].
split;[exact(fun L=>Yg6S fin parent rec H26 H27 L)|].
split;[exact H26|].
split;[exact H27|].
split;[exact H28|].
split;[exact H29|].
split;[exact(fun ds arm s len Dd Mem A W Run Sc Ev L0 L80=>Yfsl fin rec parent prev hp ew H1 H3 H5 H7 H11 Room H10 H9 Hp Hpl Emp Roll H32 ds arm s len parent rec Dd Mem A W Run Sc Ev L0 H3 L80)|].
split;[exact Roll|].
split;[exact H32|].
split;[exact H33|].
split;[exact(Yfsv fin rec child parent H1 H2 H3 H5 H6 H7 Le H37)|].
split;[exact H35|].
split;[exact H36|].
split;[exact H37|].
exact H38.
Qed.
End QbSP.
Module QAK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa QbQ Qes QuV Qa7 QEx Qhh Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qai Qbp QG QaP Qa3.
Import SourceSemantics.
Import QDP.
Import panSem.
Import Qbv Qbu Qes QuV Qap Qaa QZ Qa2 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW Qes QaG.
Import FrameIterationWork.
Import QAJ.
Import Qai Qa2 Qpy Qbv QG QJ Qat Qa9 QMs QaM QKr QCO.
Import QDP QIY.
Import Q4G QT QN QZ QQ Qa7 Qap Qaa.
Import QbQ ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import ProtectedGlobal.
Import QP5 QnC QE1 QaQ Qa7 QEx QwK Qgp Qvj.
Import QG Qai QJ Qa3 FrameIterationWork Qbp Qcs Qow Qab QQ QN QT QaX QaH QZ QaG QaP.
Import Qap Qbv Qaa QbQ QgV QuE Qes.
Import QcE Q0R QDP Qhh Qa2 Qkz Qbu QuV.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma spill_head {F}(s:state 64 F)a b l:spill_chain s a b l ->exists t,l=(a,b)::t.
Proof. intros S;destruct S;eauto. Qed.
  Theorem YgA3 {F}(start s y:state 64 F)lower ev rec parent prev rest root stack fp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock s ->nested_frames root stack((ev,rec)::(parent,prev)::rest) ->spill_chain s ev rec((ev,rec)::(parent,prev)::rest) ->launch_chain start s root rec stack ->parked_banks(memory s)((parent,prev)::rest)=true ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory s)fp((ev,rec)::(parent,prev)::rest)=true ->clock y<=clock s ->Yeu s y parent prev ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory s)rec 56)) -> (forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->YF y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->empty_word y ->Yhs y parent ->Yv8 y parent prev ->Yb4 start y.
Proof.
intros M Base U P Low N Sp L PB Fp PBuf Clk Obs Fy Keep4 Act Cur Emp Pl Ex.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_&V&_);unfold Yl in*;congruence. }
subst p1.
destruct(YaK _ _ _ NP)as((FrP&GapP&_) &_).
assert(Obs16:forall i,List.In i[16;48;56] ->Yl y prev i=Yl s prev i).
{ intros i I;unfold Yl;apply Obs;apply(Y9t parent prev prev i GapP(or_introl eq_refl)); [destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfEl start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YZa start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY&LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro E;subst a;rewrite Yq in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YfEb s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_&R);exact R. }
destruct(Yfzg s y fp ev rec parent prev rest PBuf Fy)as(BufY&fp' &Fp' &PBufY).
{ intros a[->|[->|[->|C]]].
- exact(Keep4 24(or_introl eq_refl)).
- exact(Keep4 32(or_intror(or_introl eq_refl))).
- exact(Keep4 40(or_intror(or_intror eq_refl))).
- exact(Obs a(Yfzi root stack0 parent prev rest a NP C)). }
exists parent,prev,rest,root,stack0.
split;[split;[split;[exact Act|split;[exact Cur|split;[exact Emp|exact Pl]]]|split;[exact Ex|exact Rec]]|].
split;[exact NP|split;[exact SpY|split;[exact LY|split;[exact PBy|split;[exact BufY|exists fp';split;[exact Fp'|exact PBufY]]]]]].
Qed.
End QAK.
Module QnU.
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
Import Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qar Qao Qay Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qam Qai Qna QJ Qab QG Qil QiK QQ Qah QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qai QJ QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QG QJ QT QVF Qap Qam Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QkJ.
Import QbF.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qam QaF Qay Qao Qcm QbS Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaw QaP Qah Qar Qkz Qa3 QeG QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qaw Qah Qab QHK QyN Qai.
Import Q8y Qam FrameIterationWork QbS QeG QaF Qcm Qgp QaH Qao Qay Qap Qar.
Import QDh.
Import Relations.
Import Qbp QDh Qai Qa3 FrameIterationWork QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qar Qap Qa2 Qab.
Import lemmas.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ.
Import Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork Qcm.
Import QAJ QoL.
Import Qai Qao Qay QT Qam QQ Qap Qa2 Qpy Qa7 Qar Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QcE Qbp.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qaw Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QQ Qao Qay Qum QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ Qai Qar QkJ Qee QR7 QDh.
Import Qam Qby QaF QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QDh.
Import BBPc.
Import Qoc QfW QXc.
Import BBCopy Qmq.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YgA4 {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
Definition YgA5 {F}(start:state 64 F)lower:=Yg5r start lower/\YgA4 start lower.
Theorem YgA6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YgA5 start lower ->Yg6F start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)32)as[E|N32].
- exfalso;apply NK;split;[exact E|exact(YVU start a M(Yaa _ _ _ D)Site)].
- exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp N32 Pc Site Body Ey Fetch P2 Arena).
Qed.
  End QnU.
Module QbSQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV QgH QaF Qay Qao Qaj QFX Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QR7 QmM.
Import lemmas.
Import QbD QIo QaF QmM Qs6.
Open Scope N_scope.
  Lemma YgA7 {F}(s t:state 64 F)ev rec op(L:state 64 F->Prop):eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r -> (YdX s z ev rec/\YjK z ev rec) \/(exists rv,r=Some(panSem.Return rv) /\L z)) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,L z/\t=set_locals(locals s)z).
Proof.
intros Fetch M Fr Gap Action Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(grade&W).
destruct(YhL s t op grade(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as[(Bw&Bs)|(rv' &_&Lz)].
+left;split;[exact(YsT s z _ ev rec eq_refl Bw)|exact(proj2(YQq z(set_locals(locals s)z)ev rec eq_refl Bs))].
+right;exists z;split;[exact Lz|reflexivity].
- destruct(Action z _ Run eq_refl)as[(Bw&Bs)|(rv' &E&_)];[|discriminate E].
left.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct Bw as(Lz&Keep).
split.
+split.
*exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body)).
*intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydza entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
+destruct(YQq z entry ev rec eq_refl Bs)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
exact(proj2(YQq u t ev rec End(conj(conj Et(conj Ct(conj Bt St)))(Ydcs entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz)))).
Qed.
End QbSQ.
Module Qd2.
Import QZ.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx.
Import Qng QaV SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QZ QT Qap Qna QJ Qab QG Qil QiK QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QbF QJ QG QZ Qap QjF QcO QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QG QJ QT QaV QVF Qap QZ Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import QZ QaV QBa Qcm Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qkz Qa3 QeG QcO Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QT QJ QZ Qab QHK QyN.
Import Q8y FrameIterationWork QeG Qcm Qgp QaH Qap.
Import Relations.
Import Qbp Qa3 FrameIterationWork Qbv QeG Qa2 QZ QaP QaH.
Import panSem.
Import Qbv Qbu Qap QZ Qa2 Qab.
Import lemmas.
Import QT QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QZ QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork Qcm.
Import Qdz QAJ Qmt.
Import QT QZ Qap Qa2 Qpy Qa7 Qbv QG QJ Qae.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QcE Qbp.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX QZ Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QZ QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QT QJ.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QZ Qum QbM QiZ QcO Qab.
Import FrameIterationWork.
Import QJ Qee Qbv QR7.
Import Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X Qbv Q9y Qb5z Qb60 QaM QtL QDq.
Import QT Qap QZ QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdz Qlx QeG Qm2 Qcs QaV Qjc QcG Qby Qae Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qmt Qtl Qk2 Qlc QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QEH.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QbRr QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj Qcm.
Import Qlx Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 Qtl SiteTracker QF4 Qe0 QtL QAJ Qmt.
Import Qat QKP Qlc QhD QUo Qbp QfH Qdz Qow QaX QaP QgV QIY.
Import Q4G Qap.
Import QAw QZ QT.
Import FrameIterationWork QeG.
Import Qww QJ.
Import ProtectedGlobal QcO.
Import Qab QaH QG QaV QP5 QnC QE1 Qbv QCn QaQ Qae Qa7 QBa QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs QcE Qa2 Qkz Qbu.
Open Scope N_scope.
  Definition YwX(start:state 64 HostMemory.HostMemory)lower:= (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->lower+1<=clock y ->Yb4 start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\ (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 8=panSem.Word prev ->w2n(load_table(memory x)rec 48)<=w2n prev) /\ (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yl x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(Yex,YaZ(dec_clock x))=(None,mid) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en YeJ ds ->memory ds=memory en ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev))))))).
  End Qd2.
Module QbSR.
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
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap Qa7 QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QaF QEx Qa2.
Import Qbu QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qmv Qe0 Qjy SiteTracker Qgp Qvj Qqb.
Import Ql5 QwK.
Import SourceSemantics.
Import QaF Qgp Qab.
Import Qbe SiteTracker.
Import QaM.
Import Qkh.
Import Qap Qpy QaM.
Import MessageFields.
Import Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3 QR7.
Import QJ QT QN Qab Qbc QaF FrameIterationWork.
Import Qft.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgA8 op:(op=244 \/op=250) ->exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.
  Definition YgA9 {F}(s z:state 64 F)op:=exists e f0 en mid value t', (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f0/\ Yj e=Yj(Ya2 s(n2w op)) /\evaluate(Yh f0,e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t'=Yj mid.
  End QbSR.
Module ReachReturning.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaN Qav Qbs QbN Qd0 QbK Qach Qdx Qaj Qaq Qa5.
Import extra.
Import panSem panProps.
Import QN QT QJ Qaj QaV Qbo QGV Qab Qaq Qax Qaci QKr.
Open Scope N_scope.
Local Opaque evaluate.
  Section ReachReturning.
Variables(mark:prog 64->bool)(allowX:funname->bool)(leaf:prog 64->bool)(allow:funname->bool).
Fixpoint rr_check(p:prog 64):bool:=if excludes_site mark allowX p then true else match p with|Dec _ _ _ b=>rr_check b|Seq a b=>rr_check a&&rr_check b&&(excludes_site mark allowX b||fallthrough_check leaf allow a) |If _ a b=>rr_check a&&rr_check b|DecCall _ _ f _ b=>allowX f&&(excludes_site mark allowX b||allow f) &&rr_check b|Call(Some(_,None))f _=>allowX f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis transfer:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis leaves:forall q,leaf q=true ->YdEK root start P q.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YdEL root start P site f args.
Hypothesis closed:forallb(YaD mark allowX)(functions guestAst)=true.
End ReachReturning.
End ReachReturning.
Module QQX.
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
Import Qbe Qap Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qak Qaq QaF QEx Qa2.
Import Qbu QaV QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 Qar QBh.
Import Qmv Qe0 QbK QQ Qjy SiteTracker Qgp Qvj Qqb.
Import Qac QY Ql5 QwK.
Import SourceSemantics.
Import QaF Qgp Qab.
Import Qar QbK Qbe SiteTracker.
Import QaM.
Import Qpy Qbl.
Import QaM Qe0 Q0m.
Import QmZ QkO Qat Qa9.
Import QEx QPT Qj5 Qai Qbp Qaw QaP Qah.
Import QmR.
Import QaQ Qa7.
Import MessageFields.
Import QbF Qwz QiK Qil QjF Qac.
Import QE1 Q4b Qkh QR7 QwK Qvj Qbe Qgp QBh Qbu QmD QQi QbK Qar.
Import Qql.
Import QN QT QJ QPP QG QQh Qow Qaq Quj QbX Qak QCu QQ Qcs QtL QVW QY Qa3 Qab.
Import QaV Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import QbFQ.
Import Base.
Import Qbl QaM QbM QSF.
Import QN QT QJ QG QQ QaT Qab QiP QhA QaX Qak Qac QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import words alignment.
Import panSem.
Import Qat QaT.
Import SourceSemantics Parameters.
Import Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qaq Qah QaT QG Qaw Qac Qak QhI Qbl Qar QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import Qaw Qah QY QG Qak QMs QaM Qbl QKr QbK Qae2.
Import QQ Qac QJ Qab Qhl.
Import Qaq Qce Qap.
Import QN QT QnC Qat Qa9 QaT Qby.
Import extra.
Import QaQ QiF Qef Qnj Qai Qha QgV QY Qkb QiP QaT Qbl Qar Qac QaYQ.
Import Qby.
Import QN QT Qak QG Qaw QQ QbK QJ QaM Qab QbF.
Import option.
Import ProtectedGlobal QaH.
Import QN QQ QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt.
Import Qce Qaq Qdc Qlc QV0 Qby Qmv Qe0 Qqb.
Import Qbp Qai QG QbFQ QbF Qak Qbc QY QaF QoL Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import Qbl QBh.
Import Qaw Qah QPT QbK.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qap QQ Qar Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG Qgk QaH QY Qa3 QaP Qab Qak.
Import QaF Qac FrameIterationWork Qbc.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah Qaw QbCq QbCu QbCt Qar QfW QaV QbK Qaq QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap QQ QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu Qbe.
Import list.
Import QbDp QXc QbK Qbu QBh QdH QoT.
Import QmZ.
Import Qar QkO Qf0.
Import QIY.
Import Q4G QT QN QQ Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu QkM.
Import QfF Qg2 Qil QiK Qar5.
Import QiB QaV Qdx QjF QBh Qj5 Qdc Qak QaX Qac QhI QbY QfS Qa9 Qce Qa2 Qpy QMs.
Import QbK QKr.
Import Q1c.
Import QaH QaF FrameIterationWork.
Import QaP Qa3 QK4 QCO Qaw.
Import QT QkO QbX Qbc QtK QmZ.
Import MessageFields.
Import QIY QQ.
Import QwL Qab.
Import Qah QG Qa7 Qai Qar Qbp QoL Qat QR6 Qvj.
Import Qhl ProtectedGlobal.
Import QaT Q8O QJ QaM Qbl QN Qaq QY Qap QgV QbF.
Import finite_map alist.
Import Qwg Qaq QwL Qlc QiZ QAR QBG QaCv Qow Qar QN QT QQ Qg2 Qsl Qai QmR Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma warm_safe:YrL(Yh guestFn_warm_address).
Proof. unfold YrL,YbLi;intros k I;cbn[YKZ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YgAA:complete_pairs(Yh guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgAB:YrL(Yh guestFn_get_account).
Proof. unfold YrL,YbLi;intros k I;cbn[YKZ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YgAC:complete_pairs(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YgAD input ctxt s0 k lower(en z:state 64 HostMemory.HostMemory)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body en ->YrL body ->complete_pairs body=true ->evaluate(body,en)=(r,z) ->Yah r ->lower<=clock z ->YZ en ->YZ z.
Proof.
intros D start U P Reach Safe Complete Run Fl Low Ar.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
assert(HR:Yb2c r)by(destruct r as[[| | | |rv|tag ex|evt]|];cbn in Fl|-*;tauto).
exact(Ybi5 QG.entry_call start lower C0 B U P(body,en)Reach Safe Complete r z Run HR Low Ar).
Qed.
  Lemma YgAE input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(YfyN(before_mark mark body)e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
exact(conj Bz(conj Pz(YgAD input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)warm_safe YgAA Body Fl Lz(proj2(proj2 Ix))))).
Qed.
  Lemma YgAF input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ysk a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(YfyO input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgAD input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)YgAB YgAC Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QQX.
Module ReachKey.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaN Qav Qbs QbN Qd0 QbK Qach Qdx Qaj Qaq Qa5.
Import extra.
Import panSem panProps.
Import QN QT QJ Qaj QaV Qbo QGV Qab Qaq Qax Qaci QU QKr QaN Qbg.
Import ReachReturning Q1c.
Open Scope N_scope.
Local Opaque evaluate.
  Section ReachKey.
Variables(mark:prog 64->bool)(allowX:funname->bool)(leaf:prog 64->bool)(allow:funname->bool)(key:mlstring).
Fixpoint rrk_check(p:prog 64):bool:=if excludes_site mark allowX p then true else match p with|Dec name _ _ b=>negb(bool_decide(name=key)) &&rrk_check b|Seq a b=>rrk_check a&&rrk_check b&&framed key a&& (excludes_site mark allowX b||(fallthrough_check leaf allow a&&keeps_operand_on_descent key leaf a)) |If _ a b=>rrk_check a&&rrk_check b|DecCall name _ f _ b=>negb(bool_decide(name=key)) &&allowX f&&(excludes_site mark allowX b||allow f) &&rrk_check b|Call(Some(_,None))f _=>allowX f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(w:word 64).
Hypothesis transfer:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis leaves:forall q,leaf q=true ->forall x t,reached root start q x ->P x ->Ya x key w ->evaluate(q,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YdFD root start P key w site f args.
Hypothesis closed:forallb(YaD mark allowX)(functions guestAst)=true.
Theorem YgAG p:rrk_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->Ya s key w ->reached p s q t ->mark q=true ->P t/\Ya t key w.
Proof.
induction p;intros Check st site fin C Root Init Key At Mark;cbn[rrk_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaR mark allowX closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact(conj Init Key);pose proof(YfE _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- destruct Check as(No&Check);inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(transfer st(set_var m val st)eq_refl Init)| |exact Tail|exact Mark].
apply Yat;[apply YdFC;exact No|exact Key].
- destruct Check as(((L&R) &Frame) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| | |exact Tail|exact Mark].
*apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaR mark allowX closed _ _ _ _ Cu Bad Tail);congruence|].
apply andb_true_iff in Good as(Good&KeepA).
eapply(YdFE root start P key w transfer leaf allow leaves calls _ Good KeepA);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|exact Key|eassumption].
*match goal with L0:evaluate(p1,st)=(None,_)|-_=>unfold Ya;rewrite(Ybg key p1 Frame st _ None L0 Logic.I);exact Key end.
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowX closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaR mark allowX closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as(((No&Allowed) &Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowX closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaR mark allowX closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaR mark allowX closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| | |exact Tail|exact Mark].
*lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(transfer z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact Key|exact E|exact B]end.
*apply Yat;[apply YdFC;exact No|exact Key].
Qed.
End ReachKey.
End ReachKey.
Module QbSS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab QdH QZ.
Import asm.
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qad Qbe QU Qap QZ Qa7 QN QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QZ QEx Qa2.
Import Qbu QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qad Qmv Qe0 Qjy SiteTracker Qgp Qvj Qqb.
Import Ql5 QwK Qb1.
Import SourceSemantics.
Import Qgp Qab Qco.
Import Qbe SiteTracker.
Import QaM.
Import Qpy.
Import QaM Qe0 Q0m.
Import QmZ QkO Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ Qa7 Qco.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qad Qkh QR7 QwK Qvj Qbe Qb1 Qgp QBh Qbu QmD QQi.
Import QN QT QJ QU QPP QQh Qow Quj QbX QZ QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import QbFQ.
Import Base.
Import QaM QbM QSF.
Import QN QT QJ QaT Qad Qab QU QZ QiP QhA QaX QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import words alignment.
Import panSem.
Import Qat QaT Qad.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qad QaT QZ QU QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QMs QaM QKr Qqq Qae2.
Import QU QJ Qab Qhl.
Import Qap.
Import QN QT QnC QZ Qat Qa9 QaT Qad Qby.
Import extra.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT QZ.
Import Qby.
Import QN QT Qad QJ QaM Qab QU QbF.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt.
Import Qdc Qlc QV0 Qby Qad Qmv Qe0 Qqb.
Import Qbp QbFQ QbF Qbc Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU QZ Qap Qa7 Qgp Qvj Qb1 Qbe Qa2 Qarr QJ Qco.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QZ Qgk QaH Qa3 QaP Qab.
Import FrameIterationWork Qbc.
Import Qbp QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap QU QbD0 Qqf QbD6 Qjy Qco Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu Qbe.
Import list.
Import QbDp QXc Qb1 Qbu QBh QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT QN QU QZ Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qb1 Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy Qco QMs.
Import Qqq QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QT QU QkO QbX Qbc QtK QmZ.
Import MessageFields.
Import QIY.
Import QZ Qab.
Import Qa7 Qbp Qad Qkc Qat QR6 Qvj.
Import Qhl ProtectedGlobal.
Import QaT Q8O QJ QaM QN Qap QgV QkB QbF.
Import finite_map alist.
Import Qlc QiZ QAR QaCv Qow QN QT Qg2 Qa7 Qsl Qqq Qkc.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgAH {F}(x:state 64 F)ev rec:YaE x ev rec ->w2n Yy<=w2n rec.
Proof.
intro Sx;destruct(Yft x ev rec Sx)as(sp&_&Lo&Hi).
change(w2n Yy)with scratchStart;lia.
Qed.
  Lemma YgAI {F}(x:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first addr:Ygs x ev rec root bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->Ya x(strlit "addr")addr ->w2n Yy<=w2n rec ->Y9b rec x.
Proof.
intros(_&_&_& (L1&L2) & (account&storage& (RM& (fl&Rows) & (R1&R2))))Ev Addr HL.
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC x bs tx hp msg fence first _ root fl account storage RM Hp Rows R1 R2)as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl x ev 168=Word(Yo account))by(rewrite TA,R1,<-L1;apply Ybx).
exists ev,account,hp,addr;exact(conj Ev(conj S168(conj Row(conj Hp(conj Lim(conj Addr HL)))))).
Qed.
End QbSS.
Module QbST.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qav Qdx.
Import extra.
Import panSem panProps.
Import QT QJ Qab Qaci QKr.
Import ReachReturning Q1c.
Import lemmas.
Import QT Qap Qab QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap Qa7 QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT Qcf QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QEx Qa2.
Import Qbu QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qcf Qmv Qe0 Qjy SiteTracker Qgp Qvj Qqb.
Import Ql5 QwK.
Import SourceSemantics.
Import Qgp Qab.
Import QjM Qcf Qbe SiteTracker.
Import QaM.
Import Qpy.
Import QaM Qe0 Q0m.
Import QmZ QkO Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import Qav.
Import QaQ Qa7.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK Qvj Qbe Qgp QBh Qbu QmD QQi QjM.
Import QT QJ QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qcf Qap QF7.
Import ProtectedGlobal Qa3C.
Import QbFQ.
Import Base.
Import QaM QbM QSF.
Import QT QJ QaT Qab QiP QhA QaX QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import words alignment.
Import Qat QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qdc ProtectedGlobal Qav.
Import QaX QaT QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QMs QjM QKr Qcf QJp Qae2.
Import Qhl.
Import Qap.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import Qby.
Import QT QJ QaM Qab QbF.
Import option.
Import ProtectedGlobal QaH.
Import QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt.
Import Qav Qdc Qlc QV0 Qby Qmv Qe0 Qqb.
Import Qbp QbFQ QbF QjM Qcf Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk QaH Qa3 QaP Qab.
Import FrameIterationWork.
Import Qbp Qav QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QJ Qap QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu Qbe.
Import list.
Import QbDp QXc Qbu QBh QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy QMs QjM.
Import QJp QKr.
Import Q1c QLg.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO QIP.
Import QT QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 Qbp Qat QR6 Qvj.
Import Qcf Qhl ProtectedGlobal.
Import QaT Qav Q8O QJ QaM Qap QgV QbF.
Import finite_map alist.
Import Qlc QiZ.
Import QAR QaCv Qow Qg2 Qa7 Qdx QjM QaM QK4.
Import QT QJ ProtectedGlobal QgI.
Import QAw.
Import ReachKey QIP QLg QJp QCO Qcf Qav.
Open Scope N_scope.
Local Opaque evaluate.
  Definition wmark(key:mlstring)(q:panLang.prog 64):bool:=match q with|panLang.Call(Some(None,None))f[Var Local n]=>bool_decide(f=strlit "warm_address") &&bool_decide(n=key)|_=>false end.
Lemma YgAJ key q:wmark key q=true ->q=YdFd key.
Proof.
unfold wmark;intro H;destruct q;try discriminate H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply andb_true_iff in H as(H1&H2);apply bool_decide_spec in H1,H2;subst;reflexivity.
Qed.
Fixpoint grow_bad(m:panLang.prog 64->bool)(bad:list mlstring)(n:nat):list mlstring:=match n with O=>bad|S n'=>let nb:=List.map fst(List.filter(fun it=>negb(YaD m(fun f=>negb(Ydz bad f))it))(functions guestAst))in if Nat.eqb(List.length nb)0 then bad else grow_bad m(bad++nb)n' end.
Definition YgAK:=Eval vm_compute in grow_bad(wmark(YhS 244))[]20.
Definition YgAL:=Eval vm_compute in grow_bad(wmark(YhS 250))[]20.
Definition wax(op:N)f:=negb(Ydz(if N.eqb op 244 then YgAK else YgAL)f).
Definition wlf op(q:panLang.prog 64):bool:=YdEO q||wmark(YhS op)q.
Definition wal f:=YdFG f||bool_decide(f=strlit "calculate_delegation_cost").
Example warm_closed op:(op=244 \/op=250) ->forallb(YaD(wmark(YhS op))(wax op))(functions guestAst)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example warm_check op:(op=244 \/op=250) ->rrk_check(wmark(YhS op))(wax op)(wlf op)wal(YhS op)(Yo5 op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QbST.
Module QbSU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qav Qdx Qaq.
Import extra.
Import panSem panProps.
Import QT QJ Qab Qaq Qaci QKr.
Import ReachReturning Q1c.
Import lemmas.
Import QT Qap Qab QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap Qa7 QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT Qcf QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qaq QEx Qa2.
Import Qbu QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qcf Qmv Qe0 Qjy SiteTracker Qgp Qvj Qqb.
Import Ql5 QwK.
Import SourceSemantics.
Import Qgp Qab.
Import Qcf Qbe SiteTracker.
Import QaM.
Import Qpy.
Import QaM Qe0 Q0m.
Import QmZ QkO Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import Qav.
Import QaQ Qa7.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK Qvj Qbe Qgp QBh Qbu QmD QQi.
Import QT QJ QPP QQh Qow Qaq Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qcf Qap QF7.
Import ProtectedGlobal Qa3C.
Import QbFQ.
Import Base.
Import QaM QbM QSF.
Import QT QJ QaT Qab QiP QhA QaX QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import words alignment.
Import Qat QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qdc ProtectedGlobal Qav.
Import QaX Qaq QaT QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QMs QKr Qcf Qae2.
Import Qhl.
Import Qaq.
Import Qap.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import Qby.
Import QT QJ QaM Qab QbF.
Import option.
Import ProtectedGlobal QaH.
Import QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt.
Import Qaq Qav Qdc Qlc QV0 Qby Qmv Qe0 Qqb.
Import Qbp QbFQ QbF Qcf Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk QaH Qa3 QaP Qab.
Import FrameIterationWork.
Import Qbp Qav QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW Qaq QbCW QbCl.
Import ProtectedGlobal.
Import QT QJ Qap QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu Qbe.
Import list.
Import QbDp QXc Qbu QBh QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QT QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 Qbp Qat QR6 Qvj.
Import Qcf Qhl ProtectedGlobal.
Import QaT Qav Q8O QJ QaM Qaq Qap QgV QbF.
Import finite_map alist.
Import QiZ.
Import QAR QaCv Qow Qg2 Qa7 Qdx QaM QK4.
Import ProtectedGlobal QgI.
Import QAw.
Import ReachKey QCO Qcf.
Import QiB Qaq QT Qlc QaQ QEr QaMx QJ QbST Qav.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nsuffix n(p:panLang.prog 64):option(panLang.prog 64):=match n with|O=>Some p|S k=>match p with panLang.Seq _ q|panLang.Dec _ _ _ q|panLang.DecCall _ _ _ _ q=>nsuffix k q|_=>None end end.
Section SuffixReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool).
Fixpoint nonly n(p:panLang.prog 64):bool:=match n with|O=>true|S k=>negb(m p) &&match p with panLang.Seq a q=>excludes_site m ax a&&nonly k q|panLang.Dec _ _ _ q=>nonly k q|panLang.DecCall _ _ f _ q=>ax f&&nonly k q|_=>false end end.
Hypothesis closed:forallb(YaD m ax)(functions guestAst)=true.
  End SuffixReach.
  Definition wcall(q:panLang.prog 64):bool:=match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Lemma YgAM q f args:YJ q f args ->f=strlit "warm_address" ->wcall q=true.
Proof. intros Here ->;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[wcall];apply bool_decide_spec;reflexivity. Qed.
Definition YgAN:=Eval vm_compute in grow_bad wcall[]20.
Definition wcx f:=negb(Ydz YgAN f).
Example wcall_closed:forallb(YaD wcall wcx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbSU.
Module QAu.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qdx.
Import extra.
Import panSem panProps.
Import QT QJ Qab Qaci QKr.
Import ReachReturning Q1c.
Import lemmas.
Import QT Qap Qab QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap Qa7 QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QEx Qa2.
Import Qbu QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qmv Qe0 Qjy SiteTracker Qgp Qvj Qqb.
Import Ql5 QwK.
Import SourceSemantics.
Import Qgp Qab.
Import QjM QlI Qbe SiteTracker.
Import QaM.
Import Qpy.
Import QaM Qe0 Q0m.
Import QmZ QkO Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ Qa7.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK Qvj Qbe Qgp QBh Qbu QmD QQi QjM QlI.
Import QT QJ QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import QbFQ.
Import Base.
Import QaM QbM QSF QlI.
Import QT QJ QaT Qab QiP QhA QaX QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import words alignment.
Import Qat QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QaX QaT QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QMs QjM QlI QKr Qae2.
Import Qhl.
Import Qap.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import Qby.
Import QT QJ QaM Qab QbF.
Import option.
Import ProtectedGlobal QaH.
Import QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt.
Import Qdc Qlc QV0 Qby Qmv Qe0 Qqb.
Import Qbp QbFQ QbF QjM QlI Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk QaH Qa3 QaP Qab.
Import FrameIterationWork.
Import Qbp QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QJ Qap QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu Qbe.
Import list.
Import QbDp QXc Qbu QBh QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy QMs QjM.
Import QKr QlI.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QT QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 Qbp Qat QR6 Qvj.
Import Qhl ProtectedGlobal.
Import QaT Q8O QJ QaM Qap QgV QbF.
Import finite_map alist.
Import QiZ.
Import QAR QaCv Qow Qg2 Qa7 Qdx QaM QK4.
Import ProtectedGlobal QgI.
Import QAw.
Import ReachKey.
Import QiB QT Qlc QaQ QEr QaMx QJ QAJ QbSU QjM QCO QlI.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Ygd(op:N):=if N.eqb op 244 then guestFn_op_delegatecall else guestFn_op_staticcall.
Example cut_setup op:(op=244 \/op=250) ->nsuffix 7(Ydu(Yh(Ygd op)))=Some(Yo5 op).
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QAu.
Module QbSV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qav Qbs Qdx.
Import extra.
Import panSem panProps.
Import QN QT QJ Qab Qaci QU QKr.
Import ReachReturning Q1c.
Import lemmas.
Import QT QN QU Qap Qab QdH.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QU Qap Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QEx Qa2.
Import QmC Qoa Qbu QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 Qar QBh.
Import Qmv Qe0 QQ Qjy SiteTracker Qgp Qvj Qqb.
Import QY Ql5 QwK.
Import SourceSemantics.
Import Qgp Qab.
Import Qar QlI Qbe SiteTracker.
Import QaM.
Import Qpy.
Import QaM Qe0 Q0m.
Import QmZ QkO QHG Qb2 Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import Qav.
Import QaQ Qa7.
Import MessageFields.
Import QbF Qwz QiK Qil QjF QmC.
Import QE1 Q4b Qkh QR7 QwK Qvj Qbe Qgp QBh Qbu QbFP QmD QQi QlI Qar.
Import QN QT QJ QU QPP QG QQh Qow Quj QbX QCu QQ Qcs QtL QVW Qbs QY Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import QbFQ.
Import Base.
Import QaM QbM QSF QlI.
Import QN QT QJ QG QQ QaT Qab QU QiP QhA QaX QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import words alignment.
Import Qat QaT.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Import QQ QY QaX QaT QG QU Qbs QhI Qar QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import Qoa.
Import QMs QlI QKr Qqq Qae2.
Import Qhl.
Import Qap Qb2.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV QY Qkb QiP QaT Qar.
Import Qby.
Import QN QT QG QQ QJ QaM Qab QU QbF.
Import option.
Import ProtectedGlobal QaH.
Import QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt Qbs.
Import Qav Qdc Qlc QV0 Qby Qmv Qe0 Qqb.
Import Qbp QG QbFQ QbF QY QlI Qb2 Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import QBh.
Import Qon QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qap QQ Qar Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG Qgk QaH QY Qa3 QaP Qab.
Import FrameIterationWork.
Import Qbp Qav QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt Qar QmC QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap QU QQ QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu Qbe.
Import list.
Import QbDp QXc Qbu QBh QdH QoT.
Import QmZ.
Import Qar QkO Qf0.
Import QmC QIY.
Import Q4G QT QN QU QQ Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc QaX Qbs QhI QbY QfS Qa9 Qa2 Qpy QmC QHG Qoa QMs.
Import Qqq QKr QlI.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO Qb2.
Import QT QU QkO QbX QtK QmZ.
Import MessageFields.
Import QIY QQ.
Import Qab.
Import QG Qa7 Qar Qbp Qat QR6 Qvj.
Import Qhl ProtectedGlobal.
Import QaT Qav Q8O QJ QaM QN QY Qap QgV QbF.
Import finite_map alist.
Import QiZ.
Import QAR QaCv Qow Qar Qg2 Qa7 Qb2 Qdx QaM QK4.
Import ProtectedGlobal QgI.
Import QAw.
Import ReachKey.
Import QG QY QiB QT QU Qlc QaQ QEr QaMx QJ Qav Qbs QAJ QQR QlI Qab.
Import QN QQ QAu QbSU QSo Qon QCO Qqq.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YgAO {F}(s mid:state 64 F)key f args ev rec root bs pl rows n bo arr tx log builder msg fence first cost:Ytk f=Some cost ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yzo s mid key f args ->Ygs mid ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fe Fr Place(Arenas&Ar&Stack&Links&a&b&G)Bind.
pose proof(YdDb s bs pl rows n bo arr tx log builder msg fence first root ev a b G Fe Links)as Child.
destruct(Y1I s mid key f args ev rec cost bs pl rows n bo arr tx log builder msg fence first a b Price M Fe(conj Stack Child)Bind)as((St&New) &High&Gl).
split;[destruct Arenas as(h&f' &top&Ptr&Ord);exists h,f',top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
exists a,b.
destruct Place as[->|Above];[exact New|].
destruct(YdE1 s mid ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybi mid root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybi;split;congruence. }
exact(YdDb mid bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
Section ChainReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Fixpoint donly n(p:panLang.prog 64):bool:=match n with|O=>true|S k=>negb(m p) &&match p with panLang.DecCall _ _ f _ q=>ax f&&match Ytk f with Some _=>true|None=>false end&&donly k q|_=>false end end.
Hypothesis closed:forallb(YaD m ax)(functions guestAst)=true.
  Lemma YgAP {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:state 64 F)q bound,nsuffix nn p=Some cut ->donly nn p=true ->mapped s ->Ygs s ev rec root bs pl rows n0 bo arr tx log builder msg fence first -> (bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\ Ygs z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\ (scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(Ytk _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaR m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:Yzo s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YI _ _ _ _ B M)as Mu;pose proof(YgAO s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place Ps Bind)as Pm;pose proof Ps as(_&_&Stack&_);pose proof(YdEU key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdET key bound k f)Cut Dn Mu Pm Km More Mark)as(z&Path&Last&Mz&Pz&Kz);exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];cbn[scanned_to];rewrite Price;exact Kz end end.
Qed.
End ChainReach.
Example cut_donly op:(op=244 \/op=250) ->donly wcall wcx 7(Ydu(Yh(Ygd op)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example cut_scanned op:(op=244 \/op=250) ->scanned_to(YhS op)7(Ydu(Yh(Ygd op)))false=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QbSV.
Module QbSW.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qar Qao Qay Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qam Qna QJ Qab QG Qil QiK QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QbF QJ QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qao Qdx QG QJ QT QVF Qap Qam Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QkJ.
Import QbF.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qam QaF Qay Qao Qcm QbS Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qar Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QT QJ Qab QHK QyN.
Import Q8y Qam FrameIterationWork QbS QeG QaF Qcm Qgp QaH Qao Qay Qap Qar.
Import QDh.
Import Relations.
Import Qbp QDh Qa3 FrameIterationWork QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qar Qap Qa2 Qab.
Import lemmas.
Import QT QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ.
Import Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork Qcm.
Import QAJ.
Import Qao Qay QT Qam Qap Qa2 Qpy Qa7 Qar QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QcE Qbp.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap Qao Qay Qum QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ Qar QkJ Qee QR7 QDh.
Import Qam Qby QaF QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QDh.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qam Qcs Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qao Qay Qam.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qar SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj QkJ Qcm.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QgV QIY.
Import Q4G.
Import QAw QbS.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF QaH QG QP5 Qar QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs QcE Qa2 Qkz Qbu Qab QdH QmZ.
Import QaP Qao Qay Qf0 QpE QJ.
Import Qbe Qam Qap Qa7 QT QnC.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 Qjy Qvj Qqb Ql5 QwK QaF Qgp Qab Qay.
Import Qar Qbe SiteTracker.
Import QaM.
Import Qkh.
Import MessageFields.
Import QJ QT Qab QaF FrameIterationWork QbS.
Import QbSR.
Open Scope N_scope.
    Definition YgAQ {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
  End QbSW.
Module QbSX.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qar Qao Qay Qaj Qdx QbK Qgz QU.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qam Qna QJ Qab QN QG Qil QiK QQ Qah Qac Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbF Qac Qaq QJ QbK QN QG Qap QjF QcK Qaj.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QbK Qaj QG QJ QN QT Qaq QVF Qap Qam Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK QdU.
Import Qgk.
Import QkJ Qs6.
Import QbF.
Import QT QN QU Qcf Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qam QbK Qaq Qac QaF Qay Qao Qaj Qcm QbS Qa7 QEx Qvj Qb1 QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qah Qar Qkz Qa3 QeG QmM QbD Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QN QJ Qah QU Qab QHK QyN Qaq.
Import Qaj Q8y Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qar Qbc.
Import QDh.
Import Relations.
Import Qbp QDh Qa3 FrameIterationWork QU QeG Qa2 Qac QaP QaH.
Import panSem.
Import Qbu Qar Qap Qa2 Qab.
Import lemmas.
Import QT QN QU QQ QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ.
Import Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork Qcm.
Import QAJ QdU QoL.
Import Qs6 Qao Qay QT QN Qam QU QQ Qap Qa2 Qpy Qa7 Qac Qar Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM Qft QaM Qbl QKr Qcf Qaq QbK QCO.
Import QbD QcE Qbp QmM.
Import finite_map alist.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX Qap QCu Qaj QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import Qaq ProtectedGlobal.
Import Qlc QiZ QN QU QQ QT QJ Qao.
Import alist.
Import panProps.
Import Qaj.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qlc Qaq QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qao Qay Qum Qbc QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ Qar QkJ QbD Qee QR7 QDh.
Import Qam Qby QaF QmM QV0 Qvj Qgp Qbu QBh Qb1 Qbe Qa7.
Import BBPc QmM.
Import BBJump.
Import BBSwap.
Import QDh.
Import BBPc.
Import QfW Qnp QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu QQ ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN QU Qbc Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qam Qcs Qjc QcG Qby Q2V QRp Qcf QcK Qac Qaq QbK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ QdU Qk2 Qlc QT QN QU Qcf Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qao Qay Qam QbK Qaq Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qar SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qah Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI Qbl QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj QkJ Qcm.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ QdU.
Import Qat QbD Qlc QhD QUo Qbp Qow Qac QaX QgV QIY.
Import Q4G.
Import Qcf QAw QbS Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF Qaj QaH QG Qah QbK Qaq QP5 Qar QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs QcE Qa2 Qkz Qbu Qb1 Qab QdH QmZ.
Import QaP Qao Qay Qf0 QpE QJ.
Import Qbe Qam QU Qap Qa7 QN QT QnC QQ.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 QQ Qjy Qaj Qvj Qqb Qac Ql5 QwK Qb1 QaF Qgz Qgp Qab Qay Qs6 QmM.
Import QdU Qar QbD QjM Qcf QbK Qbe SiteTracker.
Import QaM.
Import QaM Qe0 Q0m.
Import QmZ QkO Qap.
Import QaQ Qa7 Qkz ProtectedGlobal QU.
Import QCu MessageFields.
Import Qwz QiK Qil QjF QN QT QJ Qac Qaq.
Import QE1 Q4b Qkh QR7 QwK.
Import Qbe QBh Qbu QmD QQi.
Import Qaj Qql QdU Qs6 Qvj Qbp QG Qah QQ QbFQ QbF QbS Qbc QkJ QjM QbK Qcf Qa2 QaF Qao Qay Qcm QoL Qb1.
Import FrameIterationWork QmM.
Import Qfp Qgp Qa3 QbCW Q1E QbD Qar QfW Ql5 QXc.
Import SiteTracker Qab.
Import QzG Qbl QbSW Qj7 QbFU QbSR QbSQ Qgz Qft Qnp.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YgAR {F}(s z:state 64 F):=exists e en mid value t',Yj e=Yj(Ya2 s(n2w 242)) /\evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t'=Yj mid.
  Theorem YgAS {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(Ya2 s(n2w 242)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAR s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn _ start s t(n2w 242)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(YgA7 s t ev rec(n2w 242)(fun z=>YgAR s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYN _ start _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxs start h t' ev rec value Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYO _ start _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxt start h t' ev rec exn Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
  Definition YgAT {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(Ya2 s(n2w 242)) ->YaE s ev rec ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args.
  Definition YgAU {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
Theorem residuals5_of_6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgAT start ->YgAU start lower ->YgAQ start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,YgAR a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
destruct(YgAS start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>WW a e ev rec Site Re Fe Ex)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
  End QbSX.
Module BBCall.
Import QZ.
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
Import Qg4 QkR Qb7 QbP Qaw QdP QaH Qa3 FrameIterationWork.
Import Qwd Qfy QaP Qbp QMW Qj5 QNY Qkj QSx QuV Qct Qcc Qar Qrm Qrr Qcj Qzg Qij Qib Qes Qbr QS8 QbW QaO QRZ Qao Qay Qsh QfP Qym Qaj Qd8 QaA QNl QAP Qdx Qbo Qbf Qdb Q3g QaI QbK Qgz QbP0 QU.
Import Qng Qhw Qnk QaK Qaa QaV QbQ QaG SiteTracker QbF QY QOd Qx4 Qc8.
Import Qwz QVF QQi Qf5 Qag Qcu QcI Qca Qk1 QiB Qak Q3h QyB QdX QUA QZ QT Qea Qap Qam QlX Qai QdI Qna Qdm Qaf QJ Qab Qck QvI QN QG Qip Q0H QiH Q90 QbN9 Q1e Q6p Qb0 QsQ Qdg Qch Qil QiK Qln QcX Q1W Qig QQ Qah Qac Qaq QuR Qj9 QiX QmD QjF QcS.
Import Base.
Import SourceSemantics.
Import QTX QT QDz QU Qan Qah Q6h Q9Z QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Q2T Qaf Qaq QJ QbK QY QN Qc5 QG Qaz Qbz Qak Q1B Qnz QbN5 QZ Qap Qbr QaG QdI QyB QjF QcO QcK QcS Qy5 Qc7 Qaj.
Import Parameters.
Import extra.
Import QT1 Q44 Qbk Qdm QcX QuR Q17 Q3W Q0u QSm QR4 QcK QcI QyN Qv7 QHK QPj Qa7 Qaw.
Import Qls Qdj Q0H QnX QdF QbES QbBM QbBJ QBR Qea QiH QzX Qf2 Qq3 Qeh Qav Qip QbBL Qai Qcy Qck QvI QcS Qb0 Qab QbF.
Import Qil SiteTracker.
Import Q6Y Q3h Q0S QAP QiK Qaa QjF QaG QQ Qk1 QdX QbQ Qc0 QaK QaU Qao Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT Qaq QY QaV Qbo Qf5 QVF QlX Qap Qag Qcu Qam QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR QzX Qta Qk2 Qca Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 QlX Qna Qng Qn2 QnN QjF Qls Qip QiK QRZ Qk0 Q6Y QdU Qg4 QnQ.
Import Qgk QtA Qck Qkd QLp QaB QaA.
Import Qt4 QkJ QaC QNa QNh QsM QdJ QdE QMZ QAA Qw4 QaJ QmL QIo Qs6 QVB QJA Q3B Q3I QZe.
Import Q2A QbF Qfy QbEj QVn QGp.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ Qap QaG Qmn QaH FrameIterationWork QJ Qab.
Import QnO QaD Qdw Qby QQ Qag ProtectedGlobal QcI Qae Qad QY.
Import Qdu Qh6 Qam Qfh Qmy Qnw QnV QdT QZ Qaa Qka Qfx Qgu Qak QbK Qaq Qbk Qba QaV Qac Qir QfR Qfa Qnh QgH QbQ QaF Qpu Qay Qao Qbo Qaj Qm7 Qob Qes QlK QFX QL0 Qr0 QDb QvL QAs QBa QaK QdX Qcu Qsh Qct QEJ Qch Qbr QuV QMM Qcm QbS Qa7 QRt QEx Qwd Qhh Qvj Qb1 QwK Qa2 Qbu QfP Qea QOe QPT Qgp Qj5 QeY Qcj Qbp QG Qaf Qaw QaP Qah Qb7 Qar QMT QST QuB Q5p QDP Qkz QMW Qa3 Qb0 QkN QuR QWR Qcc QbJ QeG Qxo Q87 QxL QBl Qgm QWw QcO Qge Qiu Qb6 Qcy QxN QbEa QjK Qo2 QKN Qih QyA Q4q QlE QbP QbEb QbEc QbEd QUJ QbEe QbEh QMC QuZ Qx8 QmM Q2q QRJ QbD QqR QaI QbQZ QmE Qus Q3U QY0 QAa Qoh QtE QbQo Q4J Qdp QbR6 QcX Qai Qlz QZj QFC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qt8 QsO QDK Qwd Qcy Qfy QBl Qls Qdm Q3W QbQe QbQf Qb0 QbQg QtG Qj5 QkN QbQd QfC Qgr Qgt QmN Qgy Qot QdG Qb8 Qb6 QbR7 Qdj Qmr Qr2.
Import Q17 Qgk Q1e Q2A Q0u QcK QcX QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdI QsQ Qig QPj QHK Qzx QyN Qyy Q1q QbFA QO4 QFM QOW Qaq QUu Qnq Qlz QY0 QuR QGp Qai Qdg QcI Qaf Qv7 QR4 QSm Qag Qcu QZj QFC.
Import QaG Qaj Q8y QmE Qf4 Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qea Qar Qbc.
Import Ql8 QDh Qdp.
Import Relations.
Import Qtc QTM Qbp QDh Qai Qcy QaI Qcj QqR Qa3 FrameIterationWork QU QaG Qaa Qbv Qiu QeG Qa2 QY Qac Q3U QZ QaP Qb7 QbP Ql8 Qx0 QzO QaH.
Import QtE QKN QDP Qb0 Qfy QDK QCG QuB QbJ.
Import panSem.
Import QRh Qbv QuB QCG Qbu Qar Qrr QcS Qes QuV Qap Qaa QZ Qa2 QaK Qab QOe Qct.
Import lemmas.
Import QT QN QU QjN Qvf QQ QOc QKW QaZ QaY QkL Qva QdH.
Import asm.
Import QQg Qp8 Qew QB6 Ql6 Qmk QoA Qbq QoT Qbn Qpk Qk7 Qbx Qao Qay Qa8 Qa1 Qax QeL Qam QaK QaO Qa7 QmZ Que.
Import Qjf QZ Qaa QkU Qar Qiw QkO QaN Qf0.
Import alignment.
Import QtL Qcu QF7 QjO Quj QcI Qwl Qcs.
Import QPW QTa Qes Qj6 QeU QaG Qdu.
Import QL9 QYZ QFX Q9r QYp QsM Qgl Qiu FrameIterationWork Qcm.
Import QzB Qdz Qfx QcL Qgu Qfa Qbo QaC Qbg QrX QGV QSh QUR QCd QAJ QvD Q9U Qtb QUj QbI Qmt Q7x QbAP QSt QbAN QV7 QSY QDD QUf QbAO QCR QCo QvE QdU QW8 QoL QVK QbAU Qka Q6o.
Import QL2 Qs6 Qai Qao Qay QT QN Qrf Qhi Qam QaY QU QQ QZ Qjf Qc9 Qap Qa2 QBt QGE Qpy Qly QaO QaK Qa7 QaZ QaN QpT QsU Qm9 Qa1 QaA QeL QC7 Qlk Qtj QcA Qdb QGQ QmC Qbr Qa5 Qbb Qax Qer QcZ QfX Qlt Qak Qt9 Qvh QHM QIx Qaf Qac QY Qar Qbv Qco Qjj Qah Qaa Qg5 QjY QbQ Qos QG QbP QJ QHb Qqz Quk QJY QI6 QHc Qae Qch.
Import Qa4 Qc8 Qqk Qlr Qct Qbh Qbk QBp QHG QI3 QdJ QjU Qb2 Qj1 QIZ Qag ProtectedGlobal Qat Qa9 QgR QcU.
Import QLn QdE QF1 QL4 Qhw QMx Qd8 Qoa QMr QmL QBw Qab Qaj QMs QjM Qft QGo Qq8 QlI QaM Qbl QjX QKr Qcf Qqq QJp Qaq QbK QCO QGG QLg QIP QRd Qi9 Q4R.
Import QSK QDP QbD QcE QY0 Qbp QmM QkN QKN Qhh.
Import finite_map alist.
Import QN QT QJ Qaf QU QAh QaN QbH Qtb Qex QPR Qci QPP QG QuI QBE QQh Qow Qaq Quj QlD QbX QQc QaC QZ QeM Qap QxP Qak QCu Qhw Qaj QbP QQ QIs QSl QbQ Qcs QtL Qc8 QbI QcI Qwl QGD Qgf Qkz QVW QjO QF7.
Import QdP Qbs QY Qa3 FrameIterationWork Qvm.
Import QpC Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Q2Q Qog Ql9 Qh2 Qsx Qq4 Qhj QbY QHB QBe Q3V QrR QrI Qem Qeo QrD Qhn Qh3 Q5g QO3 QPr Qni Qfk Q6j QjE Q5f Q6e QSF QVi Qak Qbx QVD Q7i QYa Qm3.
Import Qa3 FrameIterationWork Qww QAw QZ Qa8 QaP Qf0.
Import QB9 Qiu Qa2 QgE QgB Qx0 QRX QbJ QbT Qn0 Qro Qlw QHa QpC Q54 Qb0 Qgp QZj Qmw.
Import Qaq Qaf Qce QmR Qwg QaF0 Ql1 Qdg QwL ProtectedGlobal Qsb QcS QnH QBW Qk0 Qav.
Import QbI QY QaI QZz Qlc QiZ Qeh Q8n Qad Qax QN QU Qet Qrw Qa1 QkU Qbt Qc6 Qbq QQ QfG QT Qfs QaC QoM Qf6 Qms Qqu Qk6 QJ QqM Qjb Qrh QoO Qnm Qns QcV Qao Qbn QjB QaA Qer QeM Qiv QqD.
Import alist.
Import panProps.
Import QmU Qsc QqL QgX QcQ QqX Qud Qt6 QfV Qms Qdo Qdd Qoe Qaj Qjl.
Import QgM Qto Qtk Qrx Qrp Qur QuA Qvn QuC QuL Qt7 QuG Qmh Qu8.
Import Qtv ProtectedGlobal Qo6 QgS Qa4.
Import QuD Qtf Ql0 Qp0 Qsw Qui QsV QaM Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr Qbs Qan QmQ QcB Qmo QqN QcW Qah Qaw QbH QnP Qn5 Qlc Qaq Qci Qce QhB Qwg QmR QuI QCF Quj Qk8 Qbt QwL Qag QwG QAR QBW QnH QaI Qf7 Qa3 QCl QBG QbG QCy QDk QDy QkO QbX QeM Qxr QtK QaN Qc8 Qma QmZ Qy8 QeL Qlg QCI QfR QvM.
Import MessageFields QkU.
Import QRG Qny QIY QAd.
Import QZT Qaf Qav QbW QG2 QaW QHj QG Qd5 Qb8 Qbd QPJ Qdg QaH QYM Qdk QvV QT Qax QU Qaa QaA Qap QaC QN QQ QdS QaK QaO Qao Qay Qhm Qa1 QaL QZ Qon Qfh Qyt Qyv Qum Qc9 Qg0 Qbc Qd1 QkZ QbM Qqa QaeS Q1X QiZ Qqe QcL QcO Qab QbS QrF QaZ.
Import FrameIterationWork QpC.
Import QJ QY QbC Qbg QAF Qai QaU Qar Qmw Q4O Qcc Qcj QkJ QJA QkN QVL QVr QOs QMI QAx QlP QWY QRJ QbD Qku QHV QHv QTM Qee Qbv Qco QR7 Qvr Qmx QvE QOf QbR8 QuZ QMC QFC QY0 QGp QDh QZj.
Import QbR9 Qt4 QlE Qct Q9V Q9W Qad Qae Qgu QQ7 Qx8 Q97 QVB Qam QZL Qvx Qb4h Qb4i Qf4 QaR Qb4 Qey Qzh Qby QtD QaF QmM QFI Qw4 QbDR QV0 QdM Qvj Qhh Qgp QfB Qs7 Qbu QBh QeY Qb1 Qmi Qr0 QNU QNX QNm QPF QvF Qex Qbe QPk Qa7 QpL QaY QfQ Q1t Q20 Q28 QadE QUv QDb.
Import BBPc QDv QDb Qw4 QmM.
Import QVn QFC Qcc Qcj.
Import Qoy QbRA Qx8.
Import BBJump QbRB QFI.
Import BBSwap QbRC.
Import QoE QbRD QDh Qf4 QoH QbRE.
Import QoI BBPc.
Import Qoc QbRF QfW Qnp QbRG QbRH QbRI QYS Qku QGp QHV Qco QXc.
Import BBCopy Qmq.
Import QdF QdG Qfc Qgj QzW QSZ Qcu QBE Qk2 QsK Qgu QQ5 Q8b Qdx QG Qfz QpI.
Import QBm QTB QSu QKg QyS QbQ Qaf QQ QtD Qdu QaE QnT ProtectedGlobal QaD Qas QaL.
Import QR9 Qb5y Q9X QTo Qjj Q1b Q5Y Qbv Q9y Qb5z Qb60 QCR QQW Qdd QaM QbE8 Qca Q6Z Q81 QtL QjO QaN Q6q QDq.
Import QT QN QU Qbc Qez QlJ Qap Qaa QZ QaG Qmn QaH QaF FrameIterationWork QJ Qab.
Import Qye Qhi Qmy Qob QnO Qa4 QlK Qnh QuH QcS Qyd RunInvCont QrZ Qyk Qi9 Qxa.
Import SiteEm Qwj QwI QiZ QmR QnH Qqa Qav Qeh Qw1 PlacedSites Qmp Qs9 HandlerFam3 Qvw QwR Qv5 CoreSites2 QwE QwY Qvt Qs1 Qg0 QwH QwF Qf2 Qar Qax Qbt Qc0 QbN SiteTracker QwZ Qtc Qss Qwx Qkr Qfh Qir Qbf QwQ QwO Qjy Qwy Qak Qaj QvR QkO QfR Qwf QwV Qc9 Qbr QpM Qa7 Qe0 Qse QsI Qky QxC QwJ QgF Qfe QaY QaQ QsR Qxj Qqf Qhm Qbe Qw8 QwN Qw0 Qq3 CoreSites3 QaB Qvq QbI QeS Qwu.
Import QKF Qdz QAA QsM QY Qgl Qlx QaZ QfD QeG QM9 Qm2 QAs Qam Q8o QvL Qag QfX Qa1 Qcs QaV QAF Qjc QcG QkS QaR Qby Qae Qad QaU QbP Q98 Q7Q Q2V QRp Qcf QcI Qka Qrv QoD QcK QPs Q6P Q9m QT5 QpW Qac Qaq QbK Qbo Qkj Qbk.
Import QQW QbBP QbRc Q8i Q7V QCR QdF QbBQ Q8q Q9h Qhh QPs Qfz QSZ Qvj.
Import QbRd QSA Qvs QRp QBE Qzp.
Import QP2 QUo QF4 QFr QtL QjO QvD QAJ Qmt QCd QDD Que Qct Qtb Qdd QdU Qs0 Qdb Qbq QSN Q4s Qtl Qk2 QJV Qqp Qlc Qav Qfd Qcw QaS QMl QbB QcI QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ QsR Qap.
Import Qaa QZ QaG Qmn QeG QaH QaF FrameIterationWork QJ Qab QnO QaD.
Import Qdw Qby QQ Qag ProtectedGlobal Qae Qad QY Qdu Qpu QgH QbQ.
Import Qh6 Qao Qay Qam Qfh Qmy QaV Qnw QnV QdT Qka Qfx Qgu Qak QbK Qaq Qbk Qba Qac Qir QfR Qaf.
Import Qfa Qnh Qbo Qaj Qm7 Qob Qes QlK Qbf Qmp Qvw PlacedSites.
Import Qye Qv5 QwH Qhi QuH QcS Qa7 Qc9 Qbr Qyd RunInvCont QwF.
Import Qf2 QrZ SiteEm QwO QwQ QwV Qyk Qi9 Qjy.
Import Qwy Qxa Qq3 Qwj Qw0 QwI QiZ QmR QnH Qqa Qeh Qw1.
Import Qs9 HandlerFam3 QwR CoreSites2 QwE QwY Qrv Qvt Qs1 QpM CoreSites3.
Import Qvq Qhm Qbe Qg0 Qw8 Qar Qax Qbt QwN Qc0 QbN SiteTracker.
Import QwZ Qtc Qss Qwx Qkr QvR QkO Qwf Qe0 Qse QsI Qky QxC QwJ QgF Qfe QaY Qxj Qqf Qa1 QaB QeS Qwu QoD QCQ QCV QsK QJI QFA QbU QJF Qeq Qdc QbH QG QdD Qce Qe3 QL5 QHk QLM QLX QBu Qd7 QL1 QMk QDH QCr QDJ QhA Qdt QFp QfV QgG Qb9 Qki QIE QHp QHN QH5 QC8 Qzx Qbg QvQ QzT Qgi Qan QaW Qah QaI QcT Qa6 QAl Qbs QwG Qyy QbP QcB QdW Qkl Qef Qu5 Qel QwC QgK QD0 QnL Qc1 QHS Qfm QJb Qai QvK Ql1 QgV QdR Qg8 QIX Qow QbG QIg Qgj Qgh QbW QiB QaJ Qhk QCa QBH QHW QdC Qn3 QLO QJZ QLT Qwl QaA QxU QDB QHL Qjp QIR QI7 QLE QbX QeM QdS QfQ QcL Qxr QtK QaN Qc8 Qt7 Qma Qhw Qch Qnq Qea Qcu QEM QAH QCU Qx4 QC9 QIy Qrr Qwg QwL QEg QJx QId QJM Qg5 QIQ Qco QAd.
Import QEV QBf QJz QKT Qke QK7 LowCells QLh QLi QKU QKY Qj1.
Import Qbv QKu QLz QKj Qkf QER QLJ Qaw Qdy Qfr QMc QL6 QLx QLq Qqs QqE QB4 QMj QMi Qc4 QfS QbO Qcx Qc2 Qas Qaz QfK Qbj Qfv Qli QaU Qic QLA QJN Qc7 Qx6 QeX QiL Qcd Qbd Qbz QvW Qu4 QEK QFD QxE Qu2 QIp QJR Qe2 Qxc Qw5 QeH QeB QdO Qkv Qgq QEC QeO QHD Qkt QyJ QGw Qrq QbE Qau QkW Qa0 Qbm QaT Qbi QGZ QAz QF9 Qat QaL QcH QMa Qh7 QgL QiT QiR QaM Qcv QhG Qbw Qdi QgW Qhy QaX Qa5 QcW Qfq Qcq QeZ Qei QfM Qde Qe7 Qdn Qdf QcN Qg1 QfE QgN Qhp Qep Qhz Qdh QeV Qi0 QhZ QiU QiG QhR Qi8 QhI Qja QiJ Qjd Qi3 QiS Qje Qi1 Qii Qis QfN Qhu Qjk Qjm QiY Qi6 Qjs Qjg Qjh QhL QgP Qjt Qjn QcY QiO QeI Qjw Qi7 QiW Qiz QiC Qbl QcA QeT QjD QbY Qi5 QhY QjW Qb8 QjH QeP QiE QjQ Qi2 QjT QjZ QjC QfU QgC QcM QjA Qd5 QdK Qe8 QgT Qgg Qfi QhJ QaE QbV QdY Qeg Qa9 QhM Qj8 QhP QhX Qdq QmK QhB Qci Qex QhW Qh9 QmA QiI QnM Qd4 QxQ QbC QMb Qr5 QLL QAo QgJ.
Import words alignment.
Import QL8 QMD QMN QMB QNy QN3 QMU QNE QG1 QNG QN4 QNH QOg QnI QOq Qzu QNF QN2 QOa Qnk QNv QNu QN1 QjY QjJ Qg2 Qbq Qlr Qcc QMA Qet Qrw QkU Qc6 QfG Qfs QaC QoM Qf6 Qms Qqu Qk6 QqM Qjb Qrh QoO Qnm Qns QcV Qbn QjB Qer Qiv QqD QmU Qsc QqL QaO QgX QcQ QqX QaK Qud Qt6 QaZ Qdo Qdd Qrx Qoe Qjl QgM Qto Qtk Qrp Qur QuA Qvn QuC QuL QuG Qmh Qu8 Qtv Qo6 QgS QuD Qtf Ql0 Qp0 Qsw Qui QsV Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr QmQ Qmo QqN QnP Qn5 QuI QCF Quj Qk8 QAR QBW Qf7 Qa3 QCl QBG QCy QDk QDy QMG QMJ QCu QMS Qlt QML QNb QOb Qkm Qkd QNN QOo Qkz Qck QdP Qdk Qib QgE Qda QcZ Qpm Qa2 Qg6 Qiw Qre QsS Qs3 Qlg QdV Qo0 QmJ QgO Qu1 QtN QDt QtV QtT QuS QkI Qzr Qxu QAh Qfc QfX QyH Qvl QOK QOF QNV QDf QC4 QOh QOp Qta QNd QMO Qva QOi Qv3 Qmf QdA QCH Qsq Qtg QOL QuU.
Import Parameters SourceSemantics.
Import option.
Import QNO Qy9 QM6 Qca QMp QMg QLR QK9 QEw QL3 QxR Qs5 Qbb QKt QFW QFw QMf Qdb QCq QNM QeQ Qp8 QAY Qkn QGy QK6 QNs QNR QxB QA8 QBq QJv QMK Qfq QeI Qv3 Qa6 Qmf QuU QOM QkH QiF Qnj Qha Qn1 Qpb Qpc Qlo Qho Qdr QdQ QeE Qkb Qh1 QkG Qjz Qhg Qo9 QjR Qox Qph QfT QiP QmI Qok Qpi Qpj QoC QgU QhU Qek Qe6 Qp4 Qfg Qm8 Qiy QlW QoS QpY QnW QlV QnD QlA Qkk QrA Qth QqF Qpa QAp Qo8 QzI Qnl Qvz Qfn QE3 Qy7 QHZ QIi QIj QIt QHC QHR QON QwS QBK QcY QB2 QBy QA3 QyX QKx QOY.
Import QOG QuK Qsb Qvd Qqb QOr LinRel QIS QEO QIq QJJ LinDom.
Import QIW QK3 QOj QPd QFt QBR QMt Qta.
Import ZArith.
Import QBx Qf9 QzE QJ0 QJ1 QFE QKJ QLB QLY Qr8 QzX QG0.
Import QdF QvF QAe QEr QNz QMH RmdEffect ShaEffect.
Import QPe QOZ QNC QuU QwS QBK QcY Qzu QGu QKf QJW QtC QNx QOy Qu3 QFB Qzn QKk Qv2 Qv0 QJ4 QKl QN5 QMh QNT QJ7 QOz QNS QOA QKH QOR QMQ QzW QLP QOP QDd QOE QN7 QPf Qyx QDq QO6 QPg QNQ QPl QJf QPo QAS QPh.
Import Qy9 Qk2 QsK Qky Qc0 SiteTracker QeS Qke.
Import QdQ QtZ QwX QqT Qr4 QeE Qae QaL QpR Qd1 Qfg Qe6 QZ Qef Qu5 Qa4 Qav QbI Qeh.
Import Classical.
Import QEi Qkm.
Import QcB Qtg Qwr QJk QPm Qbm QKZ QKm QD2 Qb2 QbB QME Qba Qbz QaE QOB QEo QJy QOS QIJ QEW Qy6 Qxy QC5 Qx5.
Import QwW QFl Qmz FirstDirectRows QAS Qas Qhl.
Import QRT QN0 QRv QM5 Qd0 QPy QPn QPK Qks QN9 QBA QJr QaD Qb3 Qc2 QbO Qbh QaR QcF QQy QPc Qbj Qfn QaJ QlH QJO QLs QH6 QeA Qa6 QEH QQ3 QBC QHq QRo QEE QMX QCK QsA QQ4 QLU QSM Qbi Qfu QlN QJ2 QPU QKw QNc QuP.
Import QQ9 QSH QbE QS5 QTj QQq QPi QN8 QDL QNi QSp QTz QNo QS0 QpN QRw QiN QsF QS1 QTA QLK Qx2 QTc QqV Qsd QT9 QTH QTu QTn Qyg QeZ QaT Qde Qa0 Qy7 QUe QDW QO7 Qve QeR QUx QGH QKe QHX QUy QjJ QRY QnT QBm QTB Q7U QUD QSu Qgu QQ5 Qby Qka QnV Q6D Qnw QKg.
Import Qny QbM Q9q QpT QBT Qy1 Q8u Qum Qal7 QkZ QaDI.
Import Q4r QU4 QbF3 QbRg QrV.
Import SiteEm Qwj QwI QiZ Qw1 PlacedSites Qmp HandlerFam3 Qvw QwR Qv5 CoreSites2 QwE QwY Qrv Qvt Qs1 Qg0 QwH QwF Qf2 QbN QwZ Qtc Qss Qwx Qkr Qfh Qir Qbf QwQ QwO Qjy Qwy QvR QkO QfR Qwf QwV QpM Qse QsI Qky QxC QwJ QgF Qfe QsR Qxj Qqf Qhm Qw8 QwN Qw0 Qq3 CoreSites3 QaB Qvq Qwu QoD QCQ QCV Qc0 Qs9 QsK Qk2 QBx QG1 Qv3 Qf9.
Import QzE QJ0 Qy9 QEO QIq QJJ LinDom LinRel QIS Qgh QEw QJ1.
Import QbRf QFt QR9 QbRO.
Import QbRh QbRi QbRj QbRk QbRR QbRl QbRm Qzp QbRn QbRo QJn Qbt QbRp QbRr QRk QbRs QbRe QcT QaW QqR QTt QTF QTT QEl.
Import Qfc Qgj Qef.
Import QwG.
Import Q7l QTf Qbk QQr QJl Q5C Q7g QbN7 QbLB QbRt QbRv QbRw QbRy Q4s QqI Qnn QnF QRX QaK5.
Import Qadj QbC QkJ Qcm Qt4 QCo.
Import QRm Qlx QKF Q1T Qqb QvE QBF Qmx QD7 QaMp QbRz QPO QXw Qvf Qca QCJ QzL QBt Qyx QaY QZN QaU.
Import QmR QnH Qqa Qeh Qan QMW Qdx Qago Qbo QcK Qar1 Qx4 Qgl Qar3 Qadp Qado QzW QM9 Qa9B QjI.
Import Qxf Q0j QdT Qhi QZG QN6 QJ6 QEN Qrf QTL QOV QxB QA8.
Import QP2 Qtl QSN QSA SiteTracker QF4 Qe0 QFr QeS QtL QjO QzB QvD QAJ Qmt QCd QDD Que Qfa Qtb Qdd QdU.
Import QjU QCR Q89 QGb QUf QPS QcU Qat Qm5 Quw QAz QKP QbD QRz Qci Qlc Qav Qmo Qf7 QcW Qbs QhD QUo QXe QbSO Qw9 QbSP Qb6 Qai QwU QBl Qfy Qcy QY Qbp QfH QlR Qdz QkX QAA QsM Qd7 Qbw QbG Qow Qac QaX QaI QGD QaG QIs QaKL Qk8 Qyz QYi QgV Qrm Qg4 QkR QlD QGi Qip Qsh QuE QkN Qes Q1w QmC QUi QIY Qg5.
Import Q3t Qrr.
Import Q4G Q2Z QTy Q4n QSc Q4Y Q3Q Qbq Q1H Q1x.
Import QF3 Qcf QAw Qxi QCv QbS Qbc.
Import QLF QzO FrameIterationWork QeG QgE.
Import Qww Qc9 QGB QGC QKq QK8 QgB QB9 Qiu.
Import Qa4 ProtectedGlobal QcO QK5 QKO Qge.
Import Qh6 QdX QbJ QLw QMV QC2 QA9 QdI QgH QaF Qaj Qym Qvm QaH Qck QdP Qbb Qaf QG Qah Qag Qcu QbI QcI QbK Qaq QaV Qb0 QAP QvI Qdk QHa QpC QiH Q2R QRr Qjf Qch QbQ QbP Q4h QOI QP5 Q4M QW4 Qsk Q5k Qar QaS Q1Y Q46 QKh QE1 QDa Q2I Qbv Q5v Q3S Q1g QOd QXO QIv QCn QNj QaQ Qgw QwM Q3T Qgb.
Import QdJ QUN QWn Qoa QdE QBa QZf QZk QWz QZt QWp QDK QEx QwK Qih QjK Qo2 Qea QEJ Qa3 Qs7 Qgp Qvj Qwn QcS QuB QCG Q8G QbX Qak Qcs QfD Qtd Qit Qgx Qgf Qcj Qb7 Qco Qwd Qbr QcE Q0R Q1A QDP Qhh Qa2 Qkz Qbu QuV Qct Qb1 QAK Qoc Qaw Qvs QnU QeM QdS Qab Qax Qew Qjj QaN QsX QdH QcL QXr Qy8 QmZ QXV QhC.
Import QZY QKp Qbn QaP Qao Qay Qf0 QpE QJ QX9.
Import Qc8 QaBV QaBU QlA Qbg Qae QaCi Qad Qd1 QpR QbAM Qix Qbe QaK QaO Qam QU QaA Qap Qeu Ql3 QaL Qau QZ QD6 Qa7 Qaa Qt2 Qa1 QaC QN QT QHE QnC QQ QbAK Qiy Qfg Qtu QqT QaDn Qr4 QeE QaZ QaNA.
Import QaDo QTh QaCJ QaAV QZ0 Qaz3 QbAA Qaz4 QAI QCt QbAF QDj Qbg QRn QeE QQ Qe6 QaCC QaBz QQO QOC QBn QTv Qab QbAL QVX QsX Qy1 QbAJ Q99 Q4b Qo8 QaS QbAB Qdr QD6 QbAM QEB QmI QVb Qac QOI QDa QP5.
Import SourceAllocation.
Import QE1 QbAj Q6u QbAm QbAn Q99 QbAy QjR QD6 QbJ Qa2.
Import QMT QTL QtD Qdu Qnh QBa Qqk Qm7 Qoa QaeY QWp QDK QWz QV8 Qgb Qbu QwM Qau Qnw QEN QadS QJ6 QaS Qae QIv QPQ QdT Qct Qes QuV Qhi QnV QuH QaV Qfh Qmy QaG.
Import QbB0 Qmi Q4X QaR Qbm Qa0 QaD Qbi QaJ QeR Qbh QV0 Qkh QKh.
Import QbDr ProtectedGlobal QbDs QbDq QbE4 QbE5.
Import Qg2 QZV QdM QBh QX4 Qs7 QfB QbE3 QbDu QMy QCw Qad Qbt Qax Qmv Qe0 QQ QbE2 QbDt QbBC QaA Qjy Qr8 Qbo Qaj Qhh Qvj QeY QHv Qqb Qaa Qac QY QJU Ql5 Q3J QwK Qb1 QbE7 QaF Qgz QoY QgH QfP Q4N Qgp QdX Qab Qzh Qey Qay QbEC QbEG QbEI Q7k Qlk QC7 Qbv Qwd QbEH QaK QJn Qa5z Qa4 Qbr Qco Qgu Qs6 QbEF QvD QsU Q4p QO8 Qbk QmM QaB.
Import QAB QdU Qar QbD QBV QjM QlI QrZ Qg0 Qli Qbf Qf2 Qmx QAb Qhq Qcf Qfx QbK QaO Qbe Qhm QrV Qi9 SiteTracker.
Import QbEJ QGj QaM Qq8.
Import QbEK.
Import QbEL Ql4 QbEM.
Import QO8 QbIF QbDH Qx8 Qadd.
Import QadT QnQ QVB QIo Qak QAF Qez.
Import Qd2 QBV QaM Qf2 Qe0 QaL5 Q0m Qa7V.
Import QOV QmZ QkO QN6 QaO QdJ QadD QrX Qj6 Q7k QJn QvD Qa5z Qch Qln QbEO Qain QF1 QdE QeU Qb4n Qdu QbE9 QbEQ Qj1 QHd Qq8 QJo Qads QIv QKh Qap QpW.
Import QSx Q0R QGD.
Import QRZ Qlz Qk0 QcS Qqa QmR Qav QnH QRz Qbo Qck Qeh QbBp QbBo QSl Qhw.
Import Qk1.
Import Qqk QjY Qg5 Qlr Qo2 Qa4 QaQ Qa7 QbQ Qkz QEJ Qea Qm7 ProtectedGlobal QaK QU Qco.
Import Qd8 QzN QCU QdS Qma Qa1 Qaa QjK QUA QaA QAH.
Import Qtj Qm9 QaY QCu QIs QxP MessageFields.
Import QbER Qwz QiK Qnk QwM QbCI Qil QbET QjF QdI QaV QN QT QJ Qag Qcu Qac Qaq QbCJ Quw QGo Qlk QmC QaG.
Import QD6 Q6u QDa QE1 Q4b QZ0 QeE QaL Qad Qkh QbB2 QR7 QMT QbB0 QPQ Qes QdT QX4 QbB3 QarO QFI QgH Qh6 QfP QdX QarG QMM QBa QuV QwK Qwd Qbv.
Import Qbe QV8 QaS Qae Q4N QeY Qhb QfB QBh Qgb Qmi Qau QZV Qbu QbEU QbFP QmD QQi QiX Qkj.
Import QcL QaB QbP Qbb Qbk QSe Qmx QvE QBF Qa9M Qaj Qbf QAQ QoD QcA Qji QCw QbEI Qql QbEH QpT QdU Qs6 QaZ Qvj Qbp Qai QG QY Qah QQ Qey QoY QbFQ QtB QbEJ QbFO Q6B QbF QaI QCW QbS Qbc Qt4 QkJ QaC QbFS QCM QRF QDZ Q6z QjM QlI QbK Qcf QCG Qa2 QbJ QaF Qao Qay Qb7 Q4H Qbr Qiu Qct Qc8 Qcm QoL Qb2 QKP QY5 QkN Q1A QL9 Qb1 Qs7.
Import QDv Qhh QKN FrameIterationWork QdM QmM.
Import Qfp QuZ QVL QDP QbEN Qgp QbEV QVS QOs QlP Qa3 QbEY QbCW QAx QaR Qnc QMI QbDe Q1E QbEZ QVr Qaz Qmb QWY QFC QbD Qar Qcc Qmc QHV QGp Qhq QfW Ql5 QXc Qnf QbFN Qnd QYS.
Import QbE5 QbE4 QbDs QbDq SiteTracker Qab.
Import QzG Qbl QbSX QbOP QFJ QbSW Qj7 QbFU QbSR QbSQ Qgz QbFR Qft Qnp QnU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YgAV {F}(s z:state 64 F):=exists e en mid value t',Yj e=Yj(Ya2 s(n2w 241)) /\evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t'=Yj mid.
  Theorem YgAW {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAV s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn _ start s t(n2w 241)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(YgA7 s t ev rec(n2w 241)(fun z=>YgAV s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYN _ start _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfy3 start h t' ev rec value Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYO _ start _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfy4 start h t' ev rec exn Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
  Definition YgAX {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->YaE s ev rec ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL e ev rec)site f args.
  Definition YgAY {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
Theorem residuals6_of_7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgAX start ->YgAY start lower ->YgAU start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgAV a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
destruct(YgAW start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>WW a e ev rec Site Re Fe Ex)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
  End BBCall.
Module QbSY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab QdH.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QU Qap Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1.
Import QT QN QU Qcf Qbc QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qak Qaq QEx Qa2.
Import Qbu QV0 Qkh.
Import ProtectedGlobal QAB.
Import Qg2 Qar QBh.
Import Qcf Qmv Qe0 Qbf QbK QQ QBV Qjy SiteTracker Qbo Qaj QO8 Qgp Qvj Qqb.
Import Qaa QbD Qfx Qac QY Ql5 QwK Qb1.
Import SourceSemantics.
Import Qgp Qab Qbv Qco Qs6 QO8.
Import QAB Qar QbD QBV QjM QrZ Qg0 Qli Qbf Qf2 Qmx Qcf Qfx QbK Qbe SiteTracker.
Import QGj QaM.
Import Qpy Qbl.
Import QO8 QBV QaM Qf2 Qe0 Q0m.
Import QmZ QkO Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ Qa7 Qco.
Import Qaa.
Import MessageFields.
Import QbF Qwz QiK Qil QjF Qac QGo.
Import QE1 Q4b Qkh QR7 QwK Qbv Qvj Qbe Qb1 Qgp QBh Qbu QmD QQi QjM QbK Qar.
Import QSe Qmx Qbf QcA Qji Qql Qs6.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX Qak QCu QQ Qcs QtL QVW QY Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qbo Qa9G Qa2 Qcf Qap QF7.
Import ProtectedGlobal Qa3C Qaj.
Import QbFQ QtB QCM QRF Qj7 QbD.
Import Base.
Import Qbl QT QaM QbM QSF QN QJ.
Import QCM Q6b.
Import Qj7 Qs6 Qkq QwB QbFW QVx QRF Qgp Qar Qa2 Qvj Qbp QG QY QQ.
Import SourceSemantics Parameters.
Import QbFQ QtB QbF QCM QRF Qak QU QJ QT QN QQ Qbc QY QjM QbK Qcf Qa2 QoL Qb1.
Import FrameIterationWork.
Import Qfp Qgp Qa3 QbCW Q1E QbD Qar QfW Ql5 QXc.
Import SiteTracker Qab.
Import Qbl Qkq QVx QbFW Q6b Qs4 QbFY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgAZ {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL o ev rec)site f args) -> (forall site f args,YfYi f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark YjM(Yh guestFn_op_create2),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjk Yns(effect_function YfYj 5)(before_mark YjM(Yh guestFn_op_create2))=true)by exact create2_prefix_checked.
refine(YCA _ e Q T _(Yqm _ _ Q T YfYj _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YfYj in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfYX in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydz Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
  Theorem YgAa {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall site f args,YfYi f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create2)e Yby en ->YfyF e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create2)e YcK u2/\qbb e ev rec u2/\ evaluate(YcK,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhh _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YgAZ start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYk u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YfyG en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QGj.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
  Theorem YgAb {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall site f args,YfYi f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create2)e Yby en ->YfyF e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create2)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDG _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(YgAZ start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YgAZ start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYk u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(YfyH en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(Yho e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(Yho e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YfyG en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QbSY.
Module QpO.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qar Qao Qay Qaj Qdx QbK Qgz QU.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qam Qna QJ Qab QN QG Qil QiK QQ Qah Qac Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbF Qac Qaq QJ QbK QN QG Qap QjF QcK Qaj.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QbK Qaj QG QJ QN QT Qaq QVF Qap Qam Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK QdU.
Import Qgk.
Import QkJ Qs6.
Import QbF.
Import QT QN QU Qcf Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qam QbK Qaq Qac QaF Qay Qao Qaj Qcm QbS Qa7 QEx Qvj Qb1 QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qah Qar Qkz Qa3 QeG QmM QbD Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QN QJ Qah QU Qab QHK QyN Qaq.
Import Qaj Q8y Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qar Qbc.
Import QDh.
Import Relations.
Import Qbp QDh Qa3 FrameIterationWork QU QeG Qa2 Qac QaP QaH.
Import panSem.
Import Qbu Qar Qap Qa2 Qab.
Import lemmas.
Import QT QN QU QQ QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ.
Import Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork Qcm.
Import QAJ QdU QoL.
Import Qs6 Qao Qay QT QN Qam QU QQ Qap Qa2 Qpy Qa7 Qac Qar Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM Qft QaM Qbl QKr Qcf Qaq QbK QCO.
Import QbD QcE Qbp QmM.
Import finite_map alist.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX Qap QCu Qaj QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import Qaq ProtectedGlobal.
Import Qlc QiZ QN QU QQ QT QJ Qao.
Import alist.
Import panProps.
Import Qaj.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qlc Qaq QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qao Qay Qum Qbc QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ Qar QkJ QbD Qee QR7 QDh.
Import Qam Qby QaF QmM QV0 Qvj Qgp Qbu QBh Qb1 Qbe Qa7.
Import BBPc QmM.
Import BBJump.
Import BBSwap.
Import QoE QDh.
Import BBPc.
Import QfW Qnp QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu QQ ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN QU Qbc Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qam Qcs Qjc QcG Qby Q2V QRp Qcf QcK Qac Qaq QbK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ QdU Qk2 Qlc QT QN QU Qcf Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qao Qay Qam QbK Qaq Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qar SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qah Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI Qbl QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj QkJ Qcm.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ QdU.
Import Qat QbD Qlc QhD QUo Qbp Qow Qac QaX QgV QIY.
Import Q4G.
Import Qcf QAw QbS Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF Qaj QaH QG Qah QbK Qaq QP5 Qar QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs QcE Qa2 Qkz Qbu Qb1 Qab QdH QmZ.
Import QaP Qao Qay Qf0 QpE QJ.
Import Qbe Qam QU Qap Qa7 QN QT QnC QQ.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 QQ Qjy Qaj Qvj Qqb Qac Ql5 QwK Qb1 QaF Qgz Qgp Qab Qay Qs6 QmM.
Import QdU Qar QbD QjM Qcf QbK Qbe SiteTracker.
Import QaM.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7 QU.
Import QCu MessageFields.
Import Qwz QiK Qil QjF Qac Qaq.
Import QE1 Q4b Qkh QR7 QwK.
Import Qbe QBh Qbu QmD QQi.
Import Qql Qvj Qbp QG Qah QbF.
Import QjM QbK Qcm QoL Qb1 QmM Qfp Qgp Qa3 QbCW Q1E Qar QfW Ql5 QXc.
Import SiteTracker.
Import QbS QkJ Qab.
Import Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qcf Qap Qam QF7.
Import ProtectedGlobal Qa3C Qaj.
Import QbFQ QdU QbD Qbl QT QaM Qao Qay QbM QQ QSF QN QJ.
Import Qs6 Qkq QbFW Q6b.
Import QbFY.
Import BBCall Qs4 QbSY QbFX QbSX Qj7 QbSR QbSQ Qgz Qft Qnp.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YgAc {F}(s z:state 64 F)op:=exists e value t' u2 last2,Yj e=Yj(Ya2 s(n2w op)) /\evaluate(Yh(Yax op),e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh(Yax op))e YcK u2/\ evaluate(YcK,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t'=Yj last2.
  Definition YgAd {F}(e:state 64 F)ev rec:= (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL e ev rec)site f args) /\ (forall site f args,YfYY f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL e ev rec)site f args) /\ (forall en,reached(Yh guestFn_op_create)e Yby en ->YfyF e ev rec en) /\ (forall u2 last2 exn,reached(Yh guestFn_op_create)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem YgAe {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(Ya2 s(n2w 240)) ->YgAd e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAc s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn _ start s t(n2w 240)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YgA7 s t ev rec(n2w 240)(fun z=>YgAc s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYf _ start _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
destruct(YfyJ start h t' ev rec value Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYg _ start _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
left;exact(Done h t' MGh HEnd(YfyK start h t' ev rec exn Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah CX HRun)).
Qed.
  Definition YgAf {F}(e:state 64 F)ev rec:= (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) /\ (forall site f args,YfYi f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) /\ (forall en,reached(Yh guestFn_op_create2)e Yby en ->YfyF e ev rec en) /\ (forall u2 last2 exn,reached(Yh guestFn_op_create2)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem YgAg {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(Ya2 s(n2w 245)) ->YgAf e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAc s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn _ start s t(n2w 245)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YgA7 s t ev rec(n2w 245)(fun z=>YgAc s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYf _ start _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
destruct(YgAa start h t' ev rec value Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYg _ start _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
left;exact(Done h t' MGh HEnd(YgAb start h t' ev rec exn Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah CX HRun)).
Qed.
  Definition YgAh {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->YaE s ev rec -> (reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(Ya2 s(n2w 240)) ->YgAd e ev rec) /\ (reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(Ya2 s(n2w 245)) ->YgAf e ev rec).
  Definition YgAi {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
Theorem residuals7_of_8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgAh start ->YgAi start lower ->YgAY start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct Eop as[E|E].
- assert(Fa:eval a Yar=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YgAe start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>proj1(WW a e ev rec Site Ex)Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yar=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YgAg start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>proj2(WW a e ev rec Site Ex)Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.
  End QpO.
Module QbSZ.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qar Qaj Qdx QbK Qgz QU.
Import Qng SiteTracker QbF QY Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN QG Qil QiK QQ Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU QQ QbF Qaq QJ QbK QY QN QG Qap QjF QcK Qaj.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qdx QbK Qaj QG QJ QN QT Qaq QY QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK QdU.
Import Qgk.
Import Qs6.
Import QbF.
Import QT QN QU Qcf Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import QbK Qaq QaF Qaj Qa7 QEx Qvj Qb1 QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qar Qkz Qa3 QeG QmM QbD Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QN QJ QU QY Qab QHK QyN Qaq.
Import Qaj Q8y FrameIterationWork QeG QaF QmM Qgp Qb1 QaH Qap Qar Qbc.
Import Relations.
Import Qbp Qa3 FrameIterationWork QU QeG Qa2 QY QaP QaH.
Import panSem.
Import Qbu Qar Qap Qa2 Qab.
Import lemmas.
Import QT QN QU QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ QdU.
Import Qs6 QT QN QU QQ Qap Qa2 Qpy Qa7 QY Qar QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM Qft QlI QaM Qbl QKr Qcf Qaq QbK QCO.
Import QbD Qbp QmM.
Import finite_map alist.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX Qap QCu Qaj QQ Qcs QtL Qkz QVW QF7.
Import QY Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import Qaq ProtectedGlobal.
Import QY Qlc QiZ QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc Qaq QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qum Qbc QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qar QbD Qee QR7.
Import Qby QaF QmM QV0 Qvj Qgp Qbu QBh Qb1 Qbe Qa7.
Import BBPc QmM.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu QQ ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN QU Qbc Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QY QeG Qcs Qjc QcG Qby Q2V QRp Qcf QcK Qaq QbK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ QdU Qk2 Qlc QT QN QU Qcf Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import QbK Qaq.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qar SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI Qbl QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ QdU.
Import Qat QbD Qlc QhD QUo QY Qbp Qow QaX QgV QIY.
Import Q4G.
Import Qcf QAw Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF Qaj QaH QG QbK Qaq QP5 Qar QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu Qb1 Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QN QT QnC QQ.
Import QQ Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 QQ Qjy Qaj Qvj Qqb QY Ql5 QwK Qb1 QaF Qgz Qgp Qab Qs6 QmM.
Import QdU Qar QbD QjM QlI Qcf QbK Qbe SiteTracker.
Import QaM.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7 QU.
Import QCu MessageFields.
Import Qwz QiK Qil QjF Qaq.
Import QE1 Q4b Qkh QR7 QwK.
Import Qbe QBh Qbu QmD QQi.
Import Qql Qvj Qbp QG QbF.
Import QjM QbK Qb1 QmM Qfp Qgp Qa3 QbCW Q1E Qar QfW Ql5 QXc.
Import SiteTracker.
Import QzG.
Import Qab.
Import Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qcf Qap QF7.
Import ProtectedGlobal Qa3C Qaj.
Import QbFQ QdU QbD Qbl QT QaM QbM QQ QSF QN QlI QJ.
Import Qs6.
Import BBCall QbSX QbSR QbOP Qj7 QbFU QbSQ Qgz QbFR Qft QY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgAj {F}(start s t:state 64 F)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 s(n2w op)) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgA9 s z op/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
apply(YgA7 s t ev rec(n2w op)(fun z=>YgA9 s z op)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(YgA8 op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w op)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yerp _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxi start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as(en&mid&flag&Inner&CallG&Qg&Ien&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists h,f0,en,mid,value,t';split;[exact Kind|split;[exact Fb|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact(One F1)]]]]]]].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXy _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxn start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YgAk {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(Ya2 s(n2w 242)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAR s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn Yz s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(YgA7 s t ev rec(n2w 242)(fun z=>YgAR s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYN _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxs start h t' ev rec value Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYO _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxt start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YgAl {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAV s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn Yz s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(YgA7 s t ev rec(n2w 241)(fun z=>YgAV s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYN _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfy3 start h t' ev rec value Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYO _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfy4 start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
    End QbSZ.
Module QbSa.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN QG Qil QiK Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QbF Qaq QJ QN QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QG QJ QN QT Qaq QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QN Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qaq QaF Qa7 QEx Qvj Qb1 QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QT QN QJ Qab QHK QyN Qaq.
Import Q8y FrameIterationWork QeG QaF Qgp Qb1 QaH Qap Qbc.
Import Relations.
Import Qbp Qa3 FrameIterationWork QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QN QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import QT QN Qap Qa2 Qpy Qa7 QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM Qbl QKr Qaq QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QPP QG QQh Qow Qaq Quj QbX Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import Qaq ProtectedGlobal.
Import Qlc QiZ QN QT QJ.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc Qaq QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QN Qum Qbc QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QaF QV0 Qvj Qgp Qbu QBh Qb1 Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN Qbc Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK Qaq.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qaq.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI Qbl QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QgV QIY.
Import Q4G.
Import QAw Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF QaH QG Qaq QP5 QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu Qb1 Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 Qjy Qvj Qqb Ql5 QwK Qb1 QaF Qgp Qab.
Import Qbe SiteTracker.
Import QaM.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import Qb1 Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QzG.
Import Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qaq QaT QG QhI Qbl QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT Qbl QaYQ.
Import QG QaM Qab QbF.
Import QaH Qaq Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qap Qa7 Qgp Qvj Qb1 Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QbX QaQ QYL Qadc Qdx QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QiB QfF Qil QiK Qar5 QjF QBh Qb1 Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH Qbc QaF FrameIterationWork.
Import QaP Qa3 Qbp QK4 QCO.
Import Qab.
Import QG Qa7 Qat QR6 Qvj.
Import Qhl ProtectedGlobal.
Import QaT Q8O QJ QaM Qbl Qap QgV QbF Qaq Qlc QiZ QAR QaCv Qow QN QT Qg2.
Import BBCall Qsl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition bb_ww_callWS(start:state 64 HostMemory.HostMemory)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall x p ls rt site args,reached(before_mark Yb8(Yh guestFn_op_call))e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x)).
Definition bb_ww_callGS(start:state 64 HostMemory.HostMemory)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall x p ls rt site args,reached(before_mark Yb8(Yh guestFn_op_call))e site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
  End QbSa.
Module QIk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qdx Qaj.
Import extra.
Import panSem panProps.
Import QT QJ Qaj Qab Qaci QKr.
Import ReachReturning Q1c.
Import lemmas.
Import QT Qap Qab QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap Qa7 QT QnC.
Import Parameters SourceSemantics.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1.
Import QT QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QaF QEx Qa2.
Import Qbu QaJ QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 Qar QBh.
Import Qmv Qe0 Qjy SiteTracker Qaj Qgp Qvj Qqb.
Import Ql5 QwK Qb1.
Import SourceSemantics.
Import QaF Qgp Qab.
Import Qar Qbe SiteTracker.
Import QaM.
Import Qpy.
Import QaM Qe0 Q0m.
Import QmZ QkO Qb2 Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ Qa7.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK Qvj Qbe Qb1 Qgp QBh Qbu QmD QQi Qar.
Import QT QJ QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork QaF.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C Qaj.
Import QbFQ.
Import Base.
Import QaM QbM QSF.
Import QT QJ QaT Qab QiP QhA QaX Qaj QbX Qbe QaJ Qhl Qat.
Import Qa9 Qas.
Import words alignment.
Import QaJ Qat QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QaX QaT Qaj QhI Qar QbY Qab Qat QfS Qa9 QaJ Qby.
Import Ast HostMemory.
Import QMs QKr Qqq Qae2.
Import Qhl.
Import Qap Qb2.
Import QnC Qat Qa9.
Import Qaj QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT Qar.
Import Qby.
Import QaJ QT QJ QaM Qab QbF.
Import option.
Import ProtectedGlobal QaH Qaj.
Import QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import QgM QaM Qwt.
Import Qdc Qlc QV0 Qby Qmv Qe0 Qqb.
Import Qbp QbFQ QbF QaF Qb2 Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT Qap Qar Qa7 Qgp Qvj Qb1 Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk QaH Qa3 QaP Qab.
Import QaF FrameIterationWork Qaj.
Import Qbp QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt Qar QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QJ Qap QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu QaJ Qbe.
Import list.
Import QbDp QXc Qb1 Qbu QBh QdH QoT.
Import QmZ.
Import Qar QkO Qf0.
Import QIY.
Import Q4G QT Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qb1 Qj5 Qdc Qaj QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import Qqq QKr.
Import Q1c.
Import QaH QaF FrameIterationWork.
Import QaP Qa3 QK4 QCO Qg7 Qb2.
Import QT QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 Qar Qbp Qat QR6 Qvj.
Import QaJ Qhl ProtectedGlobal.
Import QaT Q8O QJ QaM Qap QgV QbF.
Import finite_map alist.
Import QiZ.
Import QAR QaCv Qow Qar Qg2 Qa7 Qdx QaM QK4.
Import ProtectedGlobal QgI.
Import QAw.
Import ReachKey.
Import QiB QT Qlc QaQ QEr QaMx QJ QAJ Qab Qaj.
Import QbSU QCO QaJ Qap Qb2 QbSV Qg7 Qqq.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YpW {F}(a:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YH ev ->YaE a ev rec ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Ygs a ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Sx Ba RM Links W1 W2.
split;[exact Ba|split;[|split;[exact(proj1 Sx)|split;[exact Links|exact(Yf6s a ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2)]]]].
destruct Ba as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
  Lemma YgAm {F}(a h:state 64 F)op ev rec bs pl rows n bo arr tx log builder msg fence first:Yj h=Yj(Ya2 a(n2w op)) ->YH ev ->YaE a ev rec ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Ygs h ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros En Fe Sx Ba RM Links W1 W2.
apply(Ype a h ev rec ev bs pl rows n bo arr tx log builder msg fence first); [exact(f_equal(@Yx F)En)|exact(f_equal(@memaddrs 64 _)En)|exact(f_equal(@be 64 _)En)|].
exact(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba RM Links W1 W2).
Qed.
  End QIk.
Module Qq7.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx.
Import Qng QaG SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QbF QJ QN Qap QaG QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QaG Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QaJ.
Import QbF.
Import QT QN Qbc QaQ Qap QaG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import QbS Qa7 QEx Qvj Qb1 QwK Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QT QN QJ Qab QHK QyN.
Import QaG Q8y FrameIterationWork QbS QeG Qgp Qb1 QaH Qap Qbc.
Import Relations.
Import Qbp Qa3 FrameIterationWork QaG QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QN QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW QaG.
Import FrameIterationWork.
Import QAJ.
Import QT QN Qap Qa2 Qpy Qa7 Qco QJ.
Import QjU Qb2 ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QPP QQh Qow Quj QbX Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QN QT QJ.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT Qap QN Qum Qbc QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ Qee Qco QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qb1 Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW Qco QXc.
Import BBCopy.
Import Qk2 Qdx QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN Qbc Qap QaG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN Qbc QaQ Qap.
Import QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ Qco.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 Qb2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QaJ.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import QjU Qat Qlc QhD QUo Qbp Qow QaX QaG QgV QIY.
Import Q4G.
Import QAw QbS Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaH QP5 QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qco Qa2 Qkz Qbu Qb1 Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu QaG.
Import QaJ QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 Qjy Qvj Qqb Ql5 QwK Qb1 Qgp Qab Qco.
Import Qbe SiteTracker.
Import QaM.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7 Qco.
Import QCu MessageFields.
Import Qwz QiK Qil QjF QaG.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import Qb2 Qb1 Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QbS.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX QaT QhI QbY Qab Qat QfS Qa9 QaJ Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QjU Qb2.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import QaJ QaM Qab QbF.
Import QaH Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QbS QeG.
Import Qdx Qkh Qfp QwK QN QT Qap Qa7 QaG Qgp Qvj Qb1 Qbe Qa2 Qarr QJ Qco.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe.
Import QbX QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qil QiK Qar5 QjF QBh Qb1 Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy Qco QMs.
Import QaH QbS FrameIterationWork.
Import Qat QR6 Qvj Qhl QaT Q8O.
Import QgV QbF QiZ.
Import QAR QaCv Qow Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import Qa7 Qdx QaM QK4.
Import ProtectedGlobal QgI.
Import Qbc QAw.
Import ReachKey.
Import QiB QT Qlc QaQ QEr QaMx QJ QAJ Qab.
Import QN QbSU QCO QaJ Qap Qb2 QbSV Qbp Qa3 QaG QaP.
Import BBCall Qg7 QgA QjU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YyV {F}(s:state 64 F)hp child a b msg:YfF s hp child a b ->Ybi s child msg ->YbO s msg 152/\YbO s msg 160.
Proof.
intros(TA&TB&_&_&Ra&Rb&_)(L1&L2).
split;[exists hp,a;split;[rewrite TA,L1;apply Ybx|exact Ra]|exists hp,b;split;[rewrite TB,L2;apply Ybx|exact Rb]].
Qed.
  Lemma YWT {F}(x:state 64 F)pc ev rec bs pl rows n bo arr tx log builder msg fence first:let a:=Ybp(YaZ(dec_clock x))pc in Ym3 bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->YaE a ev rec ->Yak a bs pl rows n bo arr tx log builder msg fence first/\Ybi a ev msg/\ YbO a msg 152/\YbO a msg 160.
Proof.
intros a AW Sx.
pose proof(Yoz bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a eq_refl AW)as(ev' &rec' &a' &b' &Fr' &Lo&Gap' &Stack' &RM& (hp&Rows) &Links).
pose proof(proj1 Stack')as E;pose proof(proj1(proj1 Sx))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
destruct(YyV a hp ev a' b' msg Rows Links)as(W1&W2).
exact(conj RM(conj Links(conj W1 W2))).
Qed.
  End Qq7.
Module QbSb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qgk QaH QJ Qaf Qa3 Qb7 QaP Qab QU.
Import QaF Qap Qac Qt4 QbS FrameIterationWork QaC.
Import Parameters.
Import QNh Qbp Qa3 QaP QadU QgA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section ActiveDriverTimed.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
  Theorem YKi(head:state 64 F)lower:mapped head ->Ym3 bs pl rows n bo arr tx log builder msg fence first head -> (forall s t,reached driver head Ybo s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->Ym3 bs pl rows n bo arr tx log builder msg fence first t) -> (forall s t(op:word 8),reached driver head Yz s ->eval s Yar=Some(ValWord(w2w op)) -> ~Yf6n s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->Ym3 bs pl rows n bo arr tx log builder msg fence first t) ->forall pre,driver_prefix head pre ->Yam Yap pre=true ->lower<=clock pre ->Ym3 bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros M Seed Finish Other pre Prefix.
enough(H:reached driver head Yce pre/\ (Yam Yap pre=true ->lower<=clock pre ->Ym3 bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)))by exact(proj2 H).
induction Prefix as[|x y P[Previous IH]Enter Iter].
- split;[apply Yaxn|intros _ _;exact(Yoz bs pl rows n bo arr tx log builder msg fence first head(dec_clock(Ydf head))eq_refl Seed)].
- destruct(Yfo x Enter)as(w&G&Nz&Cl).
split;[eapply reached_child;[exact Previous|apply(while_next_run _ _ _ w None y G Nz Cl Iter(or_introl eq_refl))]|intros Next Time].
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Iter)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
pose proof(IH Enter Tx)as Live.
pose proof(reached_child _ _ _ _ _ _ Previous(while_body_run _ _ _ w G Nz Cl))as At.
destruct(YbN6 driver head(dec_clock x)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+eapply(Yoz bs pl rows n bo arr tx log builder msg fence first fin);[reflexivity|];apply(Finish mid fin Site Done End);[|exact Time|exact(Yoz bs pl rows n bo arr tx log builder msg fence first _ _ Frame Live)].
intro Stop;destruct(Yfo _ Next)as(v&Guard&Pos&_).
pose proof(YcJ(dec_clock x)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;apply Pos;reflexivity.
+set(u:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof(Yoz bs pl rows n bo arr tx log builder msg fence first(dec_clock x)u eq_refl Live)as Lu.
eapply(Yoz bs pl rows n bo arr tx log builder msg fence first out);[reflexivity|];destruct(YVI u out Body)as(op&Fetch).
destruct(classic(Yf6n u op))as[Check|Residual];[|exact(Other u out op Site Fetch Residual Body Time Lu)].
destruct Lu as(ev&rec&a&b&Fr&Lo&Gap&L).
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
destruct Check as[Test|Test].
*exact(YdCh u out ev rec op bs pl rows n bo arr tx log builder msg fence first a b Test Fetch(path_mapped _ _ _ _ M Site)Fr Lo Gap L Body).
*exact(YdC6 u out ev rec(w2w op)3 bs pl rows n bo arr tx log builder msg fence first a b Test Fetch(path_mapped _ _ _ _ M Site)Fr Lo Gap L Body).
Qed.
End ActiveDriverTimed.
End QbSb.
Module Qgd.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx QU.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN QG Qil QiK QQ QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU QQ QbF QJ QN QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qdx QG QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QN QU Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QaF Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QN QJ QU Qab QHK QyN.
Import Q8y FrameIterationWork QeG QaF Qgp QaH Qap Qbc.
Import Relations.
Import Qbp Qa3 FrameIterationWork QU QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QN QU QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import QT QN QU QQ Qap Qa2 Qpy Qa7 QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QU QPP QG QQh Qow Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qum Qbc QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QaF QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu QQ ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN QU Qbc Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN QU Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QgV QIY.
Import Q4G.
Import QAw Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF QaH QG QP5 QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QN QT QnC QQ.
Import QQ Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 QQ Qjy Qvj Qqb Ql5 QwK QaF Qgp Qab.
Import Qbe SiteTracker.
Import QaM.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QaX QaT QG QU QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import QG QaM Qab QbF.
Import QaH Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe.
Import QbX QYL Qadc QwK Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qil QiK Qar5 QjF QBh Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import QaH QaF FrameIterationWork.
Import Qat QR6 Qvj Qhl QaT Q8O.
Import QgV QbF QiZ.
Import QAR QaCv Qow Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import Qa7 Qdx QaM QK4.
Import ProtectedGlobal QgI.
Import Qbc QAw.
Import ReachKey.
Import QG QiB QT QU Qlc QaQ QEr QaMx QJ QAJ Qab.
Import QN QQ QbSU QCO Qap QbSV Qbp Qa3 QaP.
Import BBCall QgA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Ynp(start:state 64 HostMemory.HostMemory)lower:=forall head,reached QG.entry_call start driver head ->lower<=clock head ->exists bs pl rows n bo arr tx log builder msg fence first,mapped head/\Ym3 bs pl rows n bo arr tx log builder msg fence first head/\ (forall s t,reached driver head Ybo s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->Ym3 bs pl rows n bo arr tx log builder msg fence first t) /\ (forall s t(op:word 8),reached driver head Yz s ->eval s Yar=Some(ValWord(w2w op)) -> ~Yf6n s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->Ym3 bs pl rows n bo arr tx log builder msg fence first t) /\True.
  End Qgd.
Module QbSc.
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
Import QdP QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx QaI.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab Qck QN QG Qil QiK QQ Qah Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qaq QJ QN QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qck Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qdx QG QJ QN QT Qaq QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk Qck.
Import QbF.
Import QT QN Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qaq QaF Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qah Qkz Qa3 QeG QaI QAa Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN Qot.
Import Q17 Qgk Q0u QcK QG QQ QT QN QJ Qah Qab QHK QyN Qaq.
Import Q8y FrameIterationWork QeG QaF Qgp QaH Qap Qbc.
Import Relations.
Import Qbp QaI Qa3 FrameIterationWork QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QN QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ QoL.
Import QT QN QQ Qap Qa2 Qpy Qa7 Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr Qaq QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QPP QG QQh Qow Qaq Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import QdP Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import Qaq ProtectedGlobal.
Import QaI Qlc QiZ QN QQ QT QJ.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qlc Qaq QCF Quj QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH Qdk QT Qap QN QQ Qum Qbc QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QaF QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu QyS QQ ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN Qbc Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK Qaq.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qaq.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qah QaI QcT Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QNN QOo Qkz Qck QdP Qdk Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk QcT.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QaI QgV QIY.
Import Q4G.
Import QAw Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF QaH Qck QdP QG Qah Qaq Qdk QP5 QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC QQ.
Import QQ Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 QQ Qjy Qvj Qqb Ql5 QwK QaF Qgp Qab.
Import Qbe SiteTracker.
Import QaM.
Import Qe0 Q0m.
Import QmZ QkO.
Import Qck.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import QoL Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QaX Qaq Qah QaT QG QhI QaI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import QG QaM Qab QbF.
Import QaH QaI Qaq Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN Qot.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe.
Import QbX QYL Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import QfF Qil QiK Qar5 QjF QBh Qj5 Qdc QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import QaF FrameIterationWork.
Import QbAR QoL Qat QR6 Qvj Qhl QaT Q8O.
Import QgV QbF QiZ.
Import QAR QaCv Qow Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import Qa7 Qdx QaM QK4.
Import ProtectedGlobal QgI.
Import Qbc QAw.
Import ReachKey.
Import QiB Qlc QaQ QEr QaMx QAJ.
Import QQ QbSU QCO Qap QbSV Qbp Qa3 QaP.
Import QbCQ QbCP Qcs.
Import QbCW Qlh Qah QbCd Qab QT.
Import QdP QaI QcT QaH Qaq QJ Qdk Qck QN QG.
Import BBCall QgA QbCS QbCr QbCX QbCO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgAn {F}(start en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start Yb6P en ->exists x y,clock en<clock x/\clock en+1<=clock y/\reached QG.entry_call start Ycj x/\evaluate(start_call,x)=(None,y) /\ Yj en=Yj y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygm _ _ _ D P QG.entry_call start en Yb6P Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
assert(Tick:clock u<>0)by(destruct Enter as(vs&A&L&T);exact T).
unfold Yb6R in N;apply bool_decide_spec in N;subst f.
assert(I:Yb6S p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Ygm _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb6Z in T;subst q.
assert(S:u=v).
{ unfold Yqq in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygm _ _ _ D2 P2 QG.entry_call start v Yqq Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
pose proof(YBG _ _ _ _ Before)as Earlier.
apply Yb6a in T;subst q;unfold Ycj in Before;inversion Before;subst.
exists x,v;split;[change(clock v-1<clock x);lia|].
split;[change(clock v-1+1<=clock v);lia|].
split;[exact Init|split;[assumption|reflexivity]].
Qed.
Lemma leaf64 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=64 ->eval s Yar=Some(ValWord(w2w op)) ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 64:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfIe start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr t _ ancestor_byte_checked Fetch Lo Gap L Call).
Qed.
Lemma leaf74 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=74 ->eval s Yar=Some(ValWord(w2w op)) ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 74:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
destruct(Y99 input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfIl start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ blobbasefee_checked Fetch Lo Gap L Call).
Qed.
Lemma leaf8 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=8 ->eval s Yar=Some(ValWord(w2w op)) ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 8:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
destruct(Y99 input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfIx start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ addmod_byte_checked Fetch Lo Gap L Call).
Qed.
Lemma YgAo i:List.In i YfHq ->i<>231%nat ->i<>232%nat ->~List.In(N.of_nat i)YfI8 ->N.of_nat i<>92 ->N.of_nat i<>64 ->N.of_nat i<>74 ->N.of_nat i<>8 ->List.In i YfIy.
Proof.
intros I H1 H2 Ha H92 H64 H74 H8;cbn[YfHq List.In]in I.
repeat destruct I as[<-|I];try contradiction.
all:first[exfalso;first[congruence|apply Ha;vm_compute;tauto|apply H92;reflexivity|apply H64;reflexivity|apply H74;reflexivity|apply H8;reflexivity] |vm_compute;repeat(first[left;reflexivity|right])].
Qed.
    End QbSc.
Module QbSd.
Import QeU QgA Qbh QbO Qau QaD Qac Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qah Qbc Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbDe Q1E Qaz Qzs QZ.
Import QbSc QajV Qec Qajt Qbv.
Theorem YgAp input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 64)) ->Yff a bs pl rows n bo arr tx log builder msg fence first ->Ym3 bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->Yff out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix Warm Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Warm as(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_).
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YfM8 start a out ev rec(n2w 64)bs Ms Site ancestor_byte_checked Fetch Fe Low Gap St Bs ltac:(lia)Call)as(_&Keys&W).
assert(Next:Yn out hp0)by(unfold Yn;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
destruct(QbSc.leaf64 input ctxt s0 k a out(n2w 64)bs pl rows n bo arr tx log builder msg fence first D Site eq_refl Fetch Warm Call)as(_&_&_&_&_&_&_&_&New&_).
destruct Ix as((_&Cache&Idx) &Order).
split;[split;[exact New|split]|].
- set(lo:=(bs+n2w 72)%w).
assert(Bound:w2n lo=w2n bs+72)by(unfold lo;apply Yq;pose proof(w2n_lt hp0);lia).
apply(Ydc0 a out hp0 hp0 lo tx(YE bs)Cache Hp0 Next(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte).
intros x L H;apply W;lia.
- apply(YdaM a out bs pl rows n bo arr tx log builder msg fence first hp0 hp0 Rp Idx Hp0 Next(N.le_refl _)Dom Byte).
+unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt hp0);lia);lia.
+unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt hp0);lia);lia.
+intros base off q Which Slot Row Away b len x Seg[L E].
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcE a hp0 _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
- assert(Slots:forall i,i+8<=176 ->load_table(memory out)msg i=load_table(memory a)msg i).
{ intros i Fit;unfold load_table;rewrite W;[reflexivity| |];rewrite Yq by(pose proof(w2n_lt hp0);lia);lia. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End QbSd.
Module QbSe.
Import Qac Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qah Qbc QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbEZ Qaz QazD Qzs Qyf QgP Qag Qbz Qa6.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import QeR QUO Qau QeU Qad Qae.
Import Qlb Qio QaD QgA.
Import ListNotations.
Theorem YgAq input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 92)) ->Yff a bs pl rows n bo arr tx log builder msg fence first ->Ym3 bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->Yff out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YM5 input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(YfTB input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_&Keys&Wint).
destruct(YCH a bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L).
pose proof(proj1 L)as Layout.
pose proof(proj1 Layout)as Ptr;unfold Yn in Ptr;rewrite Hp0 in Ptr;injection Ptr as<-.
assert(Next:Yn out hp0)by(unfold Yn;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(proj2(Ydet a out bs pl rows n bo arr tx log builder msg fence first hp0 hp0 old fresh warm L Next Al(conj(N.le_refl _)Hi0) (Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto))Dom Byte _)).
intros x Cell.
pose proof(YKF a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
pose proof(YuH a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Above.
apply Wint;[split;[right;lia|]|lia].
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YD in C;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply Qio.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
Qed.
End QbSe.
Module QbSf.
Import Qam Qas QbSG Qcm Qbu QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbS FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbSI QbJ Q6B Qhh Qa2 Qcj Qbp Qbc Qaa QaF QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qoa QbSI Qs7 Qbu QuZ QlP Qa3 QoY QdM Qgp QmB Qey QbRL Qmj.
Section Stable.
Context(start:state 64 HostMemory.HostMemory)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Ygn start bs pl rows n bo arr tx log buf address msg fence first lo).
  Definition YgAr(code:N)(en:state 64 HostMemory.HostMemory):Prop:=forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->eval en Yar=Some(ValWord(n2w code)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg9V en bs tx msg fence first ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\ (exists l',xinv ev rec tail l' u) /\Yeu en u ev rec/\ Yg9V u bs tx msg fence first/\ forall parent prev,List.In(parent,prev)tail -> (forall b len,YcF u parent b len ->YcF en parent b len) ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Definition YgAs(code:N):Prop:=forall en,YgAr code en.
Lemma YgAt head x y j pc(b:word 8):mapped start ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Head(dec_clock x) ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->YgAr(w2n b)(Ybp(YaZ(dec_clock x))pc) ->Head y.
Proof.
intros M At Past On Step Live W NC Pc Fetch Handle.
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ At(Yck head x Past)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YiD(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Bn:eval en Yar=Some(ValWord(n2w(w2n b))))by(change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(YfR(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(Yib(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
destruct(Handle u root stack ev rec tail l Site Bn Men Nest Xen Cen(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness)Call)as(Cu& (ly&Xu) &Ob&Owned&Protect).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yib u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail ly y)by exact(YfR u y root stack ev rec tail ly Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfX5 start(dec_clock x)y ev rec tail ly bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YZa start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9a u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
pose proof(Yg9a(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(Ymh _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:Yp3 en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Protect parent prev I(Y54 en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I)) (Earlier parent prev I)).
Qed.
End Stable.
End QbSf.
Module QbSg.
Import QcE Qcm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qah Qbp Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa3 QbD Qar Qcc Qai Qaw Qcj QY.
Import Qam Qaf Q4O BBPc Qnp QlE QmM Qap Qaq Qb7 QJ QaF QbS Qac Qcm Qb1.
  Lemma YgAu input ctxt s0 k lower head x y j pc0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc0 ->let a:=Ybp(YaZ(dec_clock x))pc0 in(forall u,reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdX a u ev rec/\Yad u ev) ->Yb4 start y.
Proof.
intros D start U P At Past On Run Cut Bx W NC P0 a Handle.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(Yg5L _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg59(w2n fp)(globals(Ybp(YaZ(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybp(YaZ(dec_clock x))pc)p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg58 start s p lower M(Yaa _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg5G _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
rewrite P0 in Pc;injection Pc as<-.
exact(Yg5y start x y u _ Bx Run Ey P2(Handle u Site Body(path_mapped _ _ _ _ M Site)Arena)).
Qed.
End QbSg.
Module QbSh.
Import QaD.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvo Qae Qmj QaJ QeR Qb9a QQy QDW Qbh QcF QaE QnT Qat Qau QbRL Qwr Qad.
  Lemma Y8k {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yau(YcF s parent)r) ->packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Yba s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Import Qbm Qdq QaT QbE Qa0 QZ Qaa.
  Lemma YgAv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall row,List.In row(block_rows++[YaL]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall a,YD msg 176 a ->memory t a=memory s a) -> (forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YD b len a ->memory t a=memory s a) ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Stop Al Span BG TG Dom Byte Fields KeepTx KeepMsg Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds Keep. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact KeepTx]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact KeepMsg]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
exact(Keep r b len a I Seg Word).
Qed.
Theorem YgAw {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall row,List.In row(block_rows++[YaL]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall a,YD tx 72 a \/YD msg 176 a \/YD log YP a ->memory t a=memory s a) -> (forall b len a,w2n bs+80<=w2n b ->w2n b+len<=w2n hp ->YD b len a -> (forall base size,YS bs pl rows n bo arr tx log builder fence first base size ->YU base size b len) ->memory t a=memory s a) -> (forall b len,YcF t parent b len ->YcF s parent b len \/w2n hp<=w2n b) ->packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Fields Keep Segments Alloc.
destruct(YN6 s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Apart).
pose proof Rows as(prior& (rn&_&_&_&_& (hq&old&fresh&warm&Lay) &_&Ext&_) &_).
change(Yhe s bs pl rows n bo arr tx log builder msg fence first hq old fresh warm)in Lay.
pose proof(Ydo s hp hq H(proj1 Lay))as E;subst hq.
pose proof Lay as(_&_&_&_&TX&FM&MF&FH&_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell.
pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext I Seg).
destruct(proj1(proj1 Gr r I))as(B&W&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End).
apply(Segments b len a);[assumption|exact End|exact Cell|].
intros base size Own;exact(proj2(proj1 Gr r I)_ _ _ _ Own Seg). }
assert(Layt:Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YgAv s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byt Fields).
- intros a C;apply Keep;now left.
- intros a C;apply Keep;right;now left.
- intros r b len a I;exact(Row r(in_or_app _ _ _(or_intror I))b len a). }
apply(Y8k t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
2:{ intros r I b len c k A Seg;destruct(Alloc b len A)as[Old|New];[exact(Apart r I b len c k Old Seg)|].
destruct(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first L r Ext I hp old fresh warm Lay))as(B&W&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep B Wide c k Seg)as(_&_&End);right;lia. }
apply(Yf2u s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;now left.
- intros a Cell;apply Keep;right;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydn t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydo t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yz4 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yz4 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yz4 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Theorem packet_interval {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall b len,YcF t parent b len ->YcF s parent b len \/w2n hp<=w2n b) ->packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Keep Alloc.
pose proof Live as(prior& (rn&L&_&_&_&_& (hq&old&fresh&warm&Ptr&_&_&_&Tx&FM&MF&FH&_) &_) &_).
pose proof(Ydo s hp hq H Ptr)as E;subst hq.
apply(YgAw s t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop Live H Pt At Span Before After Dom Byt Keys);[| | |exact Alloc].
- intros row I.
assert(R:record_offset row+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]).
unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros a C;apply Keep;unfold YD in C;lia.
- intros b len a Lo Hi C _;apply Keep;unfold YD in C;lia.
Qed.
End QbSh.
Module QbSi.
Import QT Qad QbSG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qah Qbc Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb56 QeY QbDe Q1E QbEZ Qaz QazD Qzs Qyf QgP Qag Qbz Qba Qbm Qdq QaT QZ Qap Qkh QdX QtD Qb1 QRA Qai Qa6.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgAx op:op=64 \/op=92 ->YVs(n2w op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Theorem YgAy input ctxt s0 k sys lower bs log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n(YE bs)+64<=w2n log.
Proof.
intros D start Sys Time U P Bs J.
destruct(YeWY input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo&Gap&Hi&Bo&G).
destruct(YJz input ctxt s0 k sys D Sys)as(bs' &Bs' &K).
rewrite Bs in Bs';injection Bs' as<-.
destruct(G _ _(reached_root _ _))as(J0&_&S1);destruct(K _ _(reached_root _ _))as(_&S2).
rewrite J in J0;injection J0 as<-;rewrite S2 in S1;injection S1 as<-;exact Gap.
Qed.
  Theorem lookup_effects input ctxt s0 k(a out:state 64 HostMemory.HostMemory)ev rec op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (op=64 \/op=92) ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yg9V a bs tx msg fence first ->evaluate(Yz,a)=(None,out) ->Yaj bs tx/\ (forall k,List.In k Yjt ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\ (forall row,List.In row(block_rows++[YaL]) ->Yl out bs(record_offset row)=Yl a bs(record_offset row)) /\ (forall hp,Yn a hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp -> (w2n addr+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n addr) ->memory out addr=memory a addr).
Proof.
intros D start Site Cases Fetch M Fe Gap Sx(P&Rp&Pfx&Pk)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YcS a ev rec Sx)as Low.
pose proof Rp as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
split;[exact(conj Ok1 Ok2)|].
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Check.
destruct(YfM8 start a out ev rec(n2w 64)bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
split;[exact Keys|split].
2:{ intros hp Hp addr A1 A2 _;unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-;apply Wint;lia. }
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(YjB 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Cls:Yna ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:Yfq ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:YvG a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;left;lia).
exact(YfM5 start a out ev rec x bs(n2w 64)Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
- destruct(YM5 input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(YfTB input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
split;[exact Keys|split].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(YjB 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Kx:YWy kb(YE bs)x)by(split;[right|left];lia).
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x Kx X8).
+intros hp Hp addr A1 A2 A3.
unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-.
assert(Kx:YWy kb(YE bs)addr)by(split;[right|];lia).
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr Kx X8).
Qed.
End QbSi.
Module QbSj.
Import Base Classical.
Import words.
Import Qb56 Q6B QbCW QMI.
Open Scope N_scope.
Lemma YgAz(b:N):List.In b YfX7 ->YfI4(n2w b)=true/\Y1V(n2w b)=true/\YVs(n2w b)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;repeat split;reflexivity. Qed.
End QbSj.
Module QbSk.
Import QcE QbSG Qcm QaE Qbu QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbS FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbSI QbJ Q6B Qhh Qa2 Qah Qcj Qbp Qbc Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QfB QbSH Qoa Qb56 Qx8 QeY QbSI Qb1 Qs7 Qbu Qb4 Qfp QuZ QVL QVS QOs QlP Qa3 QoY QdM Qgp QmB QbSK Qey.
Theorem YgB0 {F}(s t:state 64 F)ev rec tail root stack(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YerW op ->YVs(w2w op)=true ->Yeu s t ev rec ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaE s ev rec ->YzI s tail ->evaluate(Yz,s)=(None,t) ->Y4E s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y4E t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After Price Check Obs Fetch M N Exec Tl Run Sep p r I.
pose proof(Sep p r I)as Live.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(YH0 s t ev rec hp op(or_introl Price)Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fp).
assert(Hi:Yp3 s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yq in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YVB s t _ M Fetch Check Run)as J.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yg9Y bs pl rows n bo arr tx log buf address msg fence first lo s t p hp hp Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- intros b len U;left;exact(Y54 s t ev p r Hi Fp Above(Tl p r I)b len U).
Qed.
Definition YgB1 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YfX6(dec_clock x)y j ->Head y).
Theorem YgB2 input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgB1 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yg9m start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad)];[contradiction|].
destruct(classic(w2n b=53 \/w2n b=86 \/w2n b=87))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ At(Yck head x Past)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YiD(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(YfR(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(Yib(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
assert(Test:w2n byte=53 \/exists c,w2n byte=YHN c).
{ rewrite<-Eq;destruct Cases as[H|[H|H]];[now left|right;exists false;exact H|right;exists true;exact H]. }
assert(Price:YerW byte)by(unfold YerW;tauto).
assert(Key:YVs(w2w byte)=true).
{ change(YVs(n2w(w2n byte))=true);apply YesI;lia. }
assert(Post:Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yeu en u ev rec).
{ change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0.
destruct Test as[D53|(c&Bc)].
- rewrite D53 in B0.
exact(conj(YfLi input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site B0 Men Nest Xen Call Cen) (conj(YfLl input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call) (proj2(YfLC input ctxt s0 k en u ev rec D Site B0 Men Fr Gap(proj1 Xen)Call)))).
- rewrite Bc in B0.
exact(conj(YfLK c en u root stack ev rec tail l bs tx msg fence first B0 Men Nest Xen Call Cen) (conj(YfLO c en u root stack ev rec tail l B0 Men Nest Xen Call) (proj2(YfKC c en u ev rec B0 Men Fr Gap(proj1 Xen)Call)))). }
destruct Post as(Cu&Xu&Ob).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yib u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(YfR u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a A;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a A)).
split;[exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YZa start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yg9W en u bs tx msg fence first ev rec byte Price B0 Men Fr Gap L Call(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness))). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9a u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply(YgB0 en u ev rec tail root stack byte bs pl rows n bo arr tx log buf address msg fence first lo Before After Price Key Ob B0 Men Nest(proj1 Xen)(proj1(proj2(proj1(proj2 Xen))))Call).
exact(Yg9a(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs)).
Qed.
End QbSk.
Module QbSl.
Import QcE Qas QbSG Qcm QaE Qbu QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbS FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbSI QbJ Q6B Qhh Qa2 Qah Qcj Qbp Qbc Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qoa Qb56 QeY QbSI Qs7 Qbu QuZ QlP Qa3 QoY QdM Qgp QmB Qey QbSh QbSj QbSk QbEY QAx QaR Qnc Qlh.
Definition YgB3 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YfX8(dec_clock x)y j ->Head y).
Theorem YgB4 input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgB3 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgB1 start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53)];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct(in_dec N.eq_dec(w2n b)YfX7)as[Ar|NAr]; [|exact(Next x y j Past On Step Active Time Live Bx W(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj Bad(conj N86(conj N87(conj N53 NAr)))))))))) ].
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ At(Yck head x Past)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YiD(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(YgAz(w2n b)Ar)as(Ck&Pz&Check).
assert(Bn:eval en Yar=Some(ValWord(n2w(w2n b))))by(change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(YfR(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(Yib(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
destruct Witness as(Pw&Rp&Pfx&Pk).
assert(Rpe:Y7 en bs tx msg fence first Pw)by exact(Yji(dec_clock x)en bs tx msg fence first Pw Rp eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
pose proof(YfSv input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfSt input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YWI input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct(Y99 input ctxt s0 k en D Site)as(bsg&ws&Bs&Ws&Fit).
pose proof Rpe as(hp&_&_&_&H&A&Max&_&_&_&_&_&Bslot&_).
rewrite Bslot in Bs;injection Bs as<-.
destruct(YfSs input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_&Keys&Wint).
pose proof(YVB en u _ Men Bn Check Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Clear:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
{ change(w2n hp<=scratchStart)in Max;intros a Lo Hi;apply Wint;lia. }
assert(Owned:Yg9V u bs tx msg fence first).
{ exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfSu en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hh;unfold Yn in Hh,H;rewrite H in Hh;injection Hh as<-;exact Clear. }
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yib u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(YfR u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YZa start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9a u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
pose proof(Yg9a(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(Ymh _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:Yp3 en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp(Earlier parent prev I)H Top A(conj(N.le_refl _)Max)Before After Dom Be).
- intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
- exact Clear.
- intros base len Alloc;left;exact(Y54 en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I)base len Alloc).
Qed.
End QbSl.
Module QbSm.
Import QcE QDh Qas Qcm QaE Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q6B Qah Qbp Qbc QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb56 Qbu Qa3 QdM Qgp QmB Qey QbSh QAx QbSi QbSf QbSl QbDe Q1E QbEZ QVr QMI Qaz Qau QaD.
Theorem YgB5 input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log -> (op=64 \/op=92) ->YgAs start bs pl rows n bo arr tx log buf address msg fence first lo op.
Proof.
intros D start Before After Key Cases en u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(lookup_effects input ctxt s0 k en u ev rec op bs tx msg fence first D Site Cases Bn Men Fr Gap(proj1 Xen)Witness Call)as(Order&Keys&Fields&Keep).
pose proof(YVB en u _ Men Bn(YgAx op Cases)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
assert(Ret:Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yeu en u ev rec).
{ destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Ck.
assert(Pz:Y1V(n2w 64)=true)by(vm_compute;reflexivity).
exact(conj(YfMB input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen) (conj(YfMA input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call) (proj2(YWI input ctxt s0 k en u ev rec(n2w 64)D Site Pz Bn Men Fr Gap(proj1 Xen)Call)))).
- exact(conj(YfTE input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Call Witness Cen) (conj(YfTD input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Cen Call) (proj2(YfSw input ctxt s0 k en u ev rec D Site Bn Men Fr Gap(proj1 Xen)Call)))). }
destruct Ret as(Cu&Xu&Ob).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfTC en u bs tx msg fence first Pw Pw Rpe Rpe Pfx Pk Order); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|exact Fields|exact Keep].
- intros parent prev I Back Live.
pose proof Rpe as(hp&_&_&_&H&A&Max&BT&TF&FM&MF&FH&_).
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
apply(YgAw en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp Live H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+exact Fields.
+intros a Cell;apply(Keep hp H);unfold YD in Cell;lia.
+intros b len a Low Hi Cell Apart.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
specialize(Apart _ _ Reg);apply(Keep hp H);unfold YD,YU in*;lia.
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Definition YgB6 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YfX9(dec_clock x)y j ->Head y).
Definition YgB7 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YfX9(dec_clock x)y j ->Head y/\ (Ysv(dec_clock x)y j ->Yb4 start y)).
Theorem YgB8 input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->reached QG.entry_call start driver head ->YgB6 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgB3 start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After Key At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr)];[contradiction|].
destruct(classic(w2n b=64 \/w2n b=92))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(YgAt start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch(YgB5 input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo _ D Before After Key Cases _)).
Qed.
End QbSm.
Module QbSn.
Import Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb56 Qbu QbD Qar QeY Qmc QHV Qku QdM Qey Qgp QaF.
Import ListNotations.
Lemma YgB9 wide:YVs(n2w(YfN5 wide))=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
  Theorem YgBA wide(en u:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:eval en Yar=Some(ValWord(n2w(YfN5 wide))) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->YZ en ->Yad en ev ->YMF(memory en)ev=true ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yeu en u ev rec/\ (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory u a=memory en a.
Proof.
intros Bn Men Nest Xen Cen Arena Buf Check Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Ye2p en ev rec Fr(proj1(proj1 Xen))Buf Check)as(cur&gas&Lc&Gc&GM&Alc&Rfc).
pose proof(proj2(proj1(YfNA wide en u ev rec cur gas Bn Men Fr Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call)))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct wide.
- exact(conj(YfNc en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen) (conj(YfNb en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call) (conj Ob(proj2(YfNa en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
- exact(conj(YfNS en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen) (conj(YfNR en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call) (conj Ob(proj2(YfNQ en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
Qed.
End QbSn.
Module QbSo.
Import QbSh QbSG Qas QcE QDh Qcm QaE Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q6B Qah Qbp Qbc QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb56 Qbu Qa3 QmB QbSf QbSm Qmb QWY QbD Qar Qcc Qai Qaw Qcj QbEY QbSH QeY QaG QY QbSn QGp Qku QHV QdM Qey Qgp QaF QbS.
Import ListNotations.
Lemma YgBB:YVs(n2w 81)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgBC {F}(en u:state 64 F)(bs hp:word 64) (P Q R S:Prop):w2n hp<=scratchStart -> (P/\Q/\R/\S/\forall a,w2n a+8<=scratchStart ->memory u a=memory en a) -> (P/\Q/\R/\S/\forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
Proof.
intros Max(A&B&C&D&Low);refine(conj A(conj B(conj C(conj D _)))).
intros a _ Ha;apply Low;lia.
Qed.
  Theorem YgBD(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo en code:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YVs(n2w code)=true -> (forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->eval en Yar=Some(ValWord(n2w code)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg9V en bs tx msg fence first ->forall hp,Yn en hp ->w2n hp<=scratchStart ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yeu en u ev rec/\ (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->YgAr start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Ck LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(YVB en u _ Men Bn Ck Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
pose proof Rpe as(hp&_&_&_&H&A&Max&_).
destruct(LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call)as(Cu&Xu&Ob&Keys&Keep).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfSu en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hp a Lower Bound;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep a Lower Bound).
- intros parent prev I Back Live.
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp Live H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+exact Keep.
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Theorem YgBE start bs pl rows n bo arr tx log buf address msg fence first lo en code:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ en ->(forall ev,YF en ev ->Yad en ev) -> (code=81 \/exists wide,code=YfN5 wide/\ forall ev,YF en ev ->YMF(memory en)ev=true) ->YgAr start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Arena BufAt Kind.
apply(YgBD start bs pl rows n bo arr tx log buf address msg fence first lo en code Before After).
- destruct Kind as[->|(wide& -> &_)];[exact YgBB|apply YgB9].
- intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(YgBC en u bs hp _ _ _ _ Max).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(BufAt ev(proj1(proj1(proj1 Xen))))as Buf.
destruct Kind as[->|(wide& -> &Check)].
+exact(conj(YfMW en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Buf Arena Call Cen) (conj(YfMV en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Buf Arena Call) (conj(proj2(YfM2 en u ev rec Bn Men Fr Gap(proj1 Xen)Buf Arena Call)) (proj2(YfMS en u ev rec Bn Men Fr(YcS en ev rec(proj1 Xen))Gap(proj1(proj1 Xen))Buf Arena Call))))).
+exact(YgBA wide en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Arena Buf(Check ev(proj1(proj1(proj1 Xen))))Call).
Qed.
Definition YgBF {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Q6B.after_mload_cases(dec_clock x)y j -> (YbS(dec_clock x)y j \/forall wide,~YfU5 wide(dec_clock x)) ->Head y/\ (Ysv(dec_clock x)y j ->Yb4 start y)).
Theorem YgBG input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgBF start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgB7 start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean)(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr&N64&N92)];[contradiction|].
destruct(classic(w2n b=81))as[Byte|Other].
2:{ destruct(classic(exists wide,YfU5 wide(dec_clock x)))as[(wide&Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W).
- right;exists pc,b;tauto.
- right;intros wide Ready;apply NoneReady;now exists wide. }
split.
- destruct Ready as((p&Pp&Fb) &Fields);rewrite Pc in Pp;injection Pp as<-.
assert(Code:w2n b=YfN5 wide).
{ unfold w2w in Fetch;rewrite Fb in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as Small;change(dimword 8)with 256 in Small.
change(dimword 64)with 18446744073709551616 in Eq;destruct wide;cbn[YfN5]in Eq|-*;rewrite !N.mod_small in Eq by lia;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yme start x Yce lower M(Yaa guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(YgAt start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgBE start bs pl rows n bo arr tx log buf address msg fence first lo(Ybp(YaZ(dec_clock x))pc)(w2n b)Before After Arena).
+intros ev Act;exact(proj1(Fields ev Act)).
+right;exists wide;split;[exact Code|intros ev Act;exact(proj2(Fields ev Act))].
- intros(((_&B8) &B32) &_);destruct wide;[destruct B32|destruct B8];contradiction. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
split.
- apply(YgAt start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
rewrite Byte.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yme start x Yce lower M(Yaa guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(YgBE start bs pl rows n bo arr tx log buf address msg fence first lo(QbS.Ybp(YaZ(dec_clock x))pc)81 Before After Arena);[|now left].
intros ev Act;change(YF x ev)in Act.
destruct Bx as(e&r&tail&root&stack&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
- intros((((_& [Clean|NotLoad]) &_) &_) &_);[contradiction|].
exfalso;apply NotLoad;exists pc;split;[exact Pc|].
unfold w2w in Fetch;rewrite Byte in Fetch;exact Fetch.
Qed.
End QbSo.
Module QbSp.
Import Qae QbSG QcE QDh Qcm QaE Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q6B Qah Qbp Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb56 Qbu Qa3 QmB QbSf QbD Qar Qcc Qai Qaw Qcj QeY QaG QY QGp QdM Qey Qgp QaF QbS.
Import ListNotations.
Import QbSo QbSg QfW Qhq QbRF QmM Qap Qb1 Qam.
Lemma YgBH rev:YVs(n2w(YN4 rev))=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.
  Lemma YgBI input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w b)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YVs(n2w(w2n b))=true -> (forall u,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->mapped en ->YZ en ->forall ev rec,YaE en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->YdX en u ev rec/\Yad u ev) -> (forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg9V en bs tx msg fence first ->forall hp,Yn en hp ->w2n hp<=scratchStart ->Yad en ev ->YZ en ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yeu en u ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->Head y/\Yb4 start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Check Bank Effects.
split;[|exact(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc Bank)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yme start x Yce lower M(Yaa guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(YgAt start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgBD start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After Check).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(Effects u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max);[|exact Arena|exact Call].
destruct Bx as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
Qed.
Definition YgBJ {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Q6B.after_mload_cases(dec_clock x)y j -> (YbS(dec_clock x)y j \/forall wide,~YfU5 wide(dec_clock x)) -> (YbS(dec_clock x)y j \/forall rev,~YfXA rev(dec_clock x)) ->Head y/\ (Ysv(dec_clock x)y j ->Yb4 start y)).
Theorem YgBK input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgBJ start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgBF start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store.
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store(or_introl Clean))|].
destruct(classic(exists rev,YfXA rev(dec_clock x)))as[(rev&pc&Pc&Fetch)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store);right;intros rev O;apply No;now exists rev. }
pose(b:=n2w(YN4 rev):word 8).
assert(Byte:w2n b=YN4 rev)by(destruct rev;reflexivity).
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Fb:eval en Yar=Some(ValWord(w2w b)))by(unfold w2w;now rewrite Byte).
assert(Check:YVs(n2w(w2n b))=true)by(rewrite Byte;apply YgBH).
refine(let R:=YgBI input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc Fb Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(Yg5x input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap L Buf Arena Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
apply(YgBC en u bs hp _ _ _ _ Max).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exact(conj(YfO2 input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call Cen) (conj(YfO1 input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call) (conj(proj2(YfO0 input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Call)) (proj2(YfNy input ctxt s0 k en u rev ev rec D Site Fetch Men Fr(YcS en ev rec(proj1 Xen))Gap(proj1 Xen)Buf Arena Call))))).
Qed.
End QbSp.
Module QbSq.
Import QcE QDh Qcm QaE Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q6B Qah Qbp Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb56 Qbu Qa3 QmB Qai Qaw QeY QGp QaF QbS.
Import ListNotations.
Import Qam.
Import QbSp BBCopy Ql5 Qnf QbRG QbRH Qmq QbRI Qnd QbFN Qan.
Lemma YgBL code:List.In code[55;57;62;94;32] ->YVs(n2w code)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Definition YgBM {F}(s:state 64 F) (code:N):= (List.In code[55;57;62;94] /\YeD s) \/code=32.
Definition YgBN {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Q6B.after_mload_cases(dec_clock x)y j -> (YbS(dec_clock x)y j \/forall wide,~YfU5 wide(dec_clock x)) -> (YbS(dec_clock x)y j \/forall rev,~YfXA rev(dec_clock x)) -> (YbS(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~YgBM(dec_clock x)(w2n b)) ->Head y/\ (Ysv(dec_clock x)y j ->Yb4 start y)).
Theorem YgBO input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgBN start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgBJ start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Floor Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out.
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ YgBM(dec_clock x)(w2n b)))as[(pc&b&Pc&Fetch&Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out);right;intros pc b Pc Fetch R;apply NoneReady;exists pc,b;tauto. }
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Check:YVs(n2w(w2n b))=true)by(apply YgBL;unfold YgBM in Ready;cbn[List.In]in Ready|-*;intuition congruence).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa guestAst _ s0 D)as Base.
refine(let R:=YgBI input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc Fetch Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
unfold w2w in Fetch;pose proof(YcS en ev rec L)as Low.
destruct Ready as[(Mem&Rdy)|Eq].
+destruct(Ywc en ev Buf Arena(Rdy ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite<-E in Fetch.
*exact(Yg67 input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg67 input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg64 input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg6A input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low L Buf Arena Lc Gc Gc2 Alc Rfc Call).
+rewrite Eq in Fetch;exact(Yg6D input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low L Buf Arena(YVU start en M Base Site)Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS en ev rec(proj1 Xen))as Low.
unfold w2w in Fetch;destruct Ready as[(Mem&Rdy)|Eq].
+destruct(Ywc en ev Buf Arena(Rdy ev(proj1(proj1(proj1 Xen)))))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite<-E in Fetch.
*pose proof(copy_reserved input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfOg input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg67 input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfOe input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(copy_reserved input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfOg input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg67 input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfOe input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(YfOP input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfOO input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg64 input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfOM input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(YfUX input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfUW input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg6A input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfUU input ctxt s0 k en u ev rec hp _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
+rewrite Eq in Fetch.
pose proof(YVU start en M Base Site)as Rdy.
destruct Witness as(Pw&Rpe&Pfx&Pk).
pose proof(YfX2 input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfX1 input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call)as Xu.
pose proof(proj2(YfX0 input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Rdy Call))as Ob.
destruct(proj2(YfWz input ctxt s0 k en u ev rec hp D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Rdy Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a Start End;apply Keep;lia.
Qed.
End QbSq.
Module QbSr.
Import QwM QaR Qae QcE QDh Qcm QaE Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q6B Qah Qbp Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbu Qa3 QmB QbSf Qai QeY QaG QGp QdM Qey QaF QbS.
Import ListNotations.
Import QbSg QmM Qap Qam QM7 Qf4 Q8y QVS QbDe QV8 QfB QBh Qs7 QtD QaG QZ Qae QbSH Qnc Qaa QQ QdX Qb4.
Lemma YgBP ev rec i:YH ev ->w2n rec+104<=w2n ev ->(i=8 \/i=88 \/i=136 \/i=232) ->YO2 ev(ev+n2w i)%w/\Yfq ev rec(ev+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
- rewrite Off by lia;lia.
- intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YgBQ start bs pl rows n bo arr tx log buf address msg fence first lo en(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ytg en op \/Ys1 en op) ->YgAr start bs pl rows n bo arr tx log buf address msg fence first lo(w2n op)en.
Proof.
intros Before After Short out root stack ev rec tail l Site Fetch M N Live C Witness Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
destruct Witness as(Pw&Rt&Prefix).
pose proof Rt as(hp&_&_&_&Hp&Al&Hi&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Yfev en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yjt ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(YerY en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(YerR en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yl out ev i=Yl en ev i).
{ intros i I;destruct(YgBP ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdX en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfet en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2l en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Own:forall a,YeP en ev a ->memory out a=memory en a).
{ intros a A;destruct(YAd en ev rec hp a(YfC en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfM9 ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
{ intros a X;apply Obs;split;[right;exact X|].
intro Ex;subst a;rewrite Yq in X by(pose proof(w2n_lt ev);lia);lia. }
assert(Khp:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr"))by(apply Keys;vm_compute;tauto).
assert(Banks:xinv ev rec tail l out).
{ split;[exact Wo|split].
- apply(YV8 en out root stack ev rec tail hp N Ps Hp Dom);[|exact Own|exact High|].
+intros low(h&H&Bd);exists h;rewrite Khp;exact(conj H Bd).
+intros p r b len I Rs a Cell.
destruct(YJt en p r b len a(YfC en p r(Tl p r I))Rs Cell)as(h&H&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;apply W;lia.
- split;[intros b c B Cap;rewrite Fields in B,Cap by auto;exact(Pl b c B Cap)|rewrite Fields by auto;exact L88]. }
assert(Tables:forall owns,Y7 en bs tx msg fence first owns ->Y7 out bs tx msg fence first owns).
{ intros owns R;exact(Yji en out bs tx msg fence first owns R Dom Be Keys W). }
refine(conj _(conj(ex_intro _ l Banks)(conj Obs(conj(ex_intro _ Pw(conj(Tables Pw Rt)Prefix))_)))).
- destruct C as(owns&T&Res);exists owns;split;[exact(Tables owns T)|].
intros p r[E|I]b len Seg.
+injection E as E1 E2;subst p r;apply(Res ev rec(or_introl eq_refl)b len);exact(YfHP en out ev rec b len Act Own Seg).
+destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
pose proof(YfC en p r(Tl p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res p r(or_intror I)b len);apply(YDb en out p tab' b len Q136);[|intros i Ii|exact Seg].
*apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros parent prev I Back Packet.
apply(Yg9Y bs pl rows n bo arr tx log buf address msg fence first lo en out parent hp hp Packet); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
+constructor;[exact Hp|unfold Yn;rewrite Khp;exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|intros a Bound;apply W;lia].
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Import QbSq.
Definition YgBR {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Q6B.after_mload_cases(dec_clock x)y j -> (YbS(dec_clock x)y j \/forall wide,~YfU5 wide(dec_clock x)) -> (YbS(dec_clock x)y j \/forall rev,~YfXA rev(dec_clock x)) -> (YbS(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~YgBM(dec_clock x)(w2n b)) -> (YbS(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~Ytg(dec_clock x)b/\ ~Ys1(dec_clock x)b) ->Head y/\ (Ysv(dec_clock x)y j ->Yb4 start y)).
Theorem YgBS input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgBR start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgBN start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy.
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ (Ytg(dec_clock x)b \/Ys1(dec_clock x)b)))as[(pc&b&Pc&Fetch&Case)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy);right;intros pc b Pc Fetch.
split;intro E;apply No;exists pc,b;tauto. }
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
split.
- exact(YgAt start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch(YgBQ start bs pl rows n bo arr tx log buf address msg fence first lo en b Before After Case)).
- intros(_&Alt);destruct Case as[E|S].
+apply(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(conj(Yfet en u ev rec b E Fetch Men Fr Gap L Call)(Yfeu en u ev rec b E Fetch Men Fr Gap L Buf Call)).
+exfalso;destruct Alt as[Cl|Bad];[contradiction|apply Bad;exists pc,b;tauto].
Qed.
End QbSr.
Module QeJ.
Import QcE QDh Qcm QaE Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q6B Qah Qbp Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbu Qa3 QmB QbSf QeY QaF QbS.
Import ListNotations.
Import Qf4 QQ Qb4 Qb56 QbSr QbSo QbFx QbFw QAx Qlh QMC QbS Qam.
Lemma YgBT op:List.In op YfZz ->YVs(n2w op)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Theorem YgBU input ctxt s0 k head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w b)) ->List.In(w2n b)YfZz ->Head y/\(Ysv(dec_clock x)y j ->Yb4 start y).
Proof.
intros D start Before After At Past On Step Head Live W NC Pc en Fetch Byte.
split.
2:{ intros(((([Cl|(_&NA)] &_) &_) &_) &_);[contradiction|].
exfalso;apply NA;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
destruct Byte as[<-|[<-|[]]];cbn;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
apply(YgAt start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgBD start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After(YgBT _ Byte)).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
destruct(Yfa0 _ Byte)as(Ck&Pz).
destruct Witness as(Pw&Rpe&Pfx&Pk).
pose proof(YfZy input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfZw input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YWI input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct(Y99 input ctxt s0 k en D Site)as(bsg&ws&Bs&Ws&Fit).
pose proof Rpe as(_&_&_&_&_&_&_&_&_&_&_&_&Bslot&_).
rewrite Bslot in Bs;injection Bs as<-.
destruct(YfZv input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_&Keys&Wint).
refine(conj Cu(conj Xu(conj Ob(conj _ _)))).
- intros key I;apply Keys;apply in_or_app;left;exact I.
- intros a Lo Hi;apply Wint;lia.
Qed.
Import Qus BBCopy QHV Qku.
  Definition Yf2:list N:=[49;59;60;63;71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Definition YgBV:list N:=[55;57;62;82;83;94].
Lemma YgBW n:List.In n Yg4w ->List.In n Yf2 \/List.In n YgBV \/n=32 \/n=243 \/n=253.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(Yf2++YgBV++[32;243;253]))Yg4w=true).
{ rewrite funded_residual_bytes_checked;vm_compute;reflexivity. }
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
apply in_app_iff in In as[W|R];[now left|right].
apply in_app_iff in R as[C|[E|[E|[E|[]]]]];[now left|right;now left|right;right;now left|right;right;now right].
Qed.
Import Qbv QaG.
  Definition YgBX {F}(s:state 64 F)code:=exists ev,YF s ev/\ (w2n(load_table(memory s)ev 32)mod 32<>0 \/ (List.In code[82;83] /\18446744073709551615<=w2n(load_table(memory s)ev 64)) \/ (List.In code[55;57;62;94] /\200000000<w2n(load_table(memory s)ev 64))).
Definition YgBY {F}(s t:state 64 F)j:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ (List.In(w2n b)Yf2 \/List.In(w2n b)YgBV/\YgBX s(w2n b))).
Definition YgBZ {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YgBY(dec_clock x)y j ->Head y/\Yb4 start y).
Theorem YgBa input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgBZ start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgBR start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy Short.
assert(Rest:YgBY(dec_clock x)y j ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y/\ (Ysv(dec_clock x)y j ->Yb4 start y)).
{ intro R;destruct(Next x y j Past On Step Active Time Live Bx W R);auto. }
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
destruct Un as[Cl|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr&N64&N92&N81)];[contradiction|].
destruct(in_dec N.eq_dec(w2n b)YfZz)as[Ar|NAr2].
{ exact(YgBU input ctxt s0 k head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D Before After At Past On Step Live W NC Pc Fetch Ar). }
destruct Short as[Cl|Sh];[contradiction|];destruct(Sh pc b Pc Fetch)as(NE&NS).
destruct Copy as[Cl|Cp];[contradiction|];specialize(Cp pc b Pc Fetch).
destruct Out as[Cl|Out];[contradiction|];destruct Store as[Cl|Store];[contradiction|].
apply Rest;right;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]]].
assert(In:List.In(w2n b)Yg4w).
{ apply filter_In;split.
- apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Bad.
- assert(A:existsb(N.eqb(w2n b))YfTF=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply existsb_exists in E as(v&I&Eq);apply N.eqb_eq in Eq;subst v.
clear - I N92 N53 N64 NAr NAr2;unfold YfTF in I;unfold YfX7 in NAr;unfold YfZz in NAr2;cbn[List.In]in I,NAr,NAr2;intuition congruence. }
apply N.eqb_neq in N86,N87,N81;unfold Yg4v;now rewrite N86,N87,A,N81. }
unfold w2w in Fetch.
destruct(YgBW _ In)as[I|[R|[K|[Ret|Rev]]]].
- now left.
- right;split;[exact R|].
destruct Bx as(ev&rec&_&_&_&L0&_&_&_&_&Buf0&_).
assert(Ev:YF(dec_clock x)ev)by exact(proj1(proj1 L0)).
exists ev;split;[exact Ev|].
destruct(N.eq_dec(w2n(load_table(memory(dec_clock x))ev 32)mod 32)0)as[A|A];[right|now left].
assert(Prep:forall wide,w2n b=YfN5 wide ->18446744073709551615<=w2n(load_table(memory(dec_clock x))ev 64)).
{ intros wide Code;apply N.nlt_ge;intro Low;apply(Store wide);split.
- exists pc;split;[exact Pc|now rewrite Code in Fetch].
- intros e Act;unfold YF in Act,Ev;rewrite Ev in Act;injection Act as<-.
split;[exact Buf0|unfold YMF;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.ltb_lt]]. }
destruct(N.eq_dec(w2n b)82)as[X|X];[left;split;[left;auto|exact(Prep true X)]|].
destruct(N.eq_dec(w2n b)83)as[Y|Y];[left;split;[right;left;auto|exact(Prep false Y)]|].
assert(CopyByte:List.In(w2n b)[55;57;62;94]).
{ clear - R X Y;unfold YgBV in R;cbn[List.In]in R|-*;intuition congruence. }
right;split;[exact CopyByte|apply N.nle_gt;intro G].
apply Cp;left;split;[exact CopyByte|].
intros e Act;unfold YF in Act,Ev;rewrite Ev in Act;injection Act as<-.
unfold YzO;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.leb_le].
- exfalso;apply Cp;now right.
- exfalso;apply(Out false);exists pc;split;[exact Pc|rewrite Ret in Fetch;exact Fetch].
- exfalso;apply(Out true);exists pc;split;[exact Pc|rewrite Rev in Fetch;exact Fetch].
Qed.
End QeJ.
Module Qf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb4 QeJ QbCX QbFx QTq QmM Qw4 QDb Qus.
Import ListNotations.
Definition Ylf(op:word 8):=List.In(w2n op)YfI8 \/List.In(w2n op)YfZz.
Definition YgBb:list N:=[53;64;86;87;92]++YfI8++YfZz.
Definition YgBc:=List.filter(fun n=>negb(existsb(N.eqb n)YgBb))YfTU.
Import Qbc.
Lemma YgBd(op:word 8):List.In(N.to_nat(w2n op))YBU.
Proof. apply List.in_seq;pose proof(w2n_lt op)as Small;change(dimword 8)with 256 in Small;lia. Qed.
Local Opaque YBU.
Lemma YgBe:forall n,List.In n YgBc ->n=81 \/List.In n Yg4w.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(81::Yg4w))YgBc=true).
{ unfold YgBc;rewrite remaining_bank_bytes_checked,funded_residual_bytes_checked;vm_compute;reflexivity. }
intros n I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct(List.in_inv In)as[H|H];[left;now symmetry|now right].
Qed.
Definition YIE(n:N):Prop:=List.In n Yf2 \/List.In n YgBV \/n=81 \/n=32 \/n=243 \/n=253.
Lemma YgBf {A} (f:A->bool)x xs:List.In x xs ->f x=true ->List.In x(List.filter f xs).
Proof. intros I E;apply filter_In;auto. Qed.
Lemma YgBg {A B} (f:A->B)x xs y:f y=x ->List.In y xs ->List.In x(List.map f xs).
Proof. intros<- I;now apply in_map. Qed.
Theorem YgBh {F}(s:state 64 F)(op:word 8): ~Ylf op ->w2n op<>64 ->w2n op<>92 ->~Ye6 s op ->YIE(w2n op).
Proof.
intros No B T Price.
assert(Unpriced:~YerW op)by(intro P;apply Price;now left).
assert(Bad:YrB(w2n op)=false).
{ destruct(YrB _)eqn:E;[|reflexivity].
exfalso;apply Unpriced;unfold YrB,YdCE,YdBU in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E;repeat rewrite andb_true_iff in E;repeat rewrite N.leb_le in E.
destruct E as[[A|A]|[Sw|[Push|Static]]];unfold YerW.
- right;right;right;right;right;exists false;exact A.
- right;right;right;right;right;exists true;exact A.
- right;right;now left.
- right;now left.
- now left. }
assert(In:List.In(w2n op)YgBc).
{ refine(YgBf(fun n=>negb(existsb(N.eqb n)YgBb)) (w2n op)YfTU _ _).
- unfold YfTU;refine(YgBg N.of_nat(w2n op) (List.filter(fun i=>negb(YrB(N.of_nat i)))YBU) (N.to_nat(w2n op)) (N2Nat.id _)_).
refine(YgBf(fun i=>negb(YrB(N.of_nat i))) (N.to_nat(w2n op))YBU _ _);[exact(YgBd op)|].
now rewrite N2Nat.id,Bad.
- apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exfalso.
unfold YgBb in Iv;apply in_app_iff in Iv as[Bytes|Ar].
+destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];try congruence;apply Unpriced;right;right;right.
*now left.
*right;left;exists false;now symmetry.
*right;left;exists true;now symmetry.
+apply No;now apply in_app_iff in Ar. }
destruct(YgBe _ In)as[H|H];[right;right;now left|].
destruct(YgBW _ H)as[A|[A|A]];[now left|right;now left|right;right;now right].
Qed.
End Qf3.
Module QbSs.
Import QbSd QbSe QY Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QaG QaH QJ FrameIterationWork QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF FrameIterationWork.
Import Parameters.
Import QgA QnA QeU QoP QaF Qb4.
Import Qiq QbEY QbFw QbFx QbCX Qlh Qlb Qae QtD QbSc QbCg QbCW.
Import SourceSemantics.
Import Qf3.
Section Arithmetic.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Ym3 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Yff x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (Yvr(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YgBi(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Y11 head a b ->~Yev3 a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Y11 head a b ->RH a -> (~Ylf op ->w2n op<>64 ->w2n op<>92 ->~Ydf7 a op ->~Ye6 a op ->YIE(w2n op) -> (forall ev,YF a ev ->Ybw a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->~Yf6n a op ->~Ye6 a op ->YIE(w2n op) ->W b)).
Lemma arithmetic_reads input ctxt s0 k s t op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ylf op ->eval s Yar=Some(ValWord(w2w op)) ->RH s ->evaluate(Yz,s)=(None,t) ->RH t.
Proof.
intros D start Site Check Fetch(I&Warm)Call.
split.
- destruct Warm as(ev&rec&a&b&Fr&Lo&Gap&St&Tables&_).
destruct(Y99 input ctxt s0 k s D Site)as(block&ws&B&Wk&Fit).
pose proof Tables as(hp&old&fresh&warm&H&Al&Max&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
assert(Keep:(forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+exact(proj2(YfSs input ctxt s0 k s t ev rec _ ws D Site(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C)Fetch Fr Lo Gap St Wk Call)).
+exact(proj2(YfZv input ctxt s0 k s t ev rec _ ws D Site(proj1(Yfa0 _ C))Fetch Fr Lo Gap St Wk Call)). }
destruct Keep as(Keys&Mem).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(YfZc s t bs pl rows n bo arr tx log builder msg fence first hp hp I H).
+unfold Yn;rewrite Keys by(cbn;auto);exact H.
+exact Al.
+exact(conj(N.le_refl _)Max).
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+exact Dom.
+exact Byte.
+intros p A Z;apply Mem;change(w2n hp<=scratchStart)in Max;lia.
- destruct Check as[C|[C|[C|[]]]].
+exact(YfIA input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site C Fetch Warm Call).
+exact(QbSc.leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site(eq_sym C)Fetch Warm Call).
+exact(QbSc.leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site(eq_sym C)Fetch Warm Call).
Qed.
Theorem YgBj input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YgBi head lower ->Yg9t bs pl rows n bo arr tx log builder msg fence first head lower.
Proof.
intros D start Root(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(Ylf op))as[Ar|No].
- destruct(arithmetic_reads input ctxt s0 k a b op D Site Ar Fetch Live Run)as(I&A).
split;intros;assumption.
- destruct(Other a b op At Fetch Run Time Origin Live)as(Index&Next).
destruct(N.eq_dec(w2n op)64)as[H|N64].
+split.
*intros;refine(YgAp input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _(proj1 Live) (proj2 Live)Run).
unfold w2w in Fetch;now rewrite H in Fetch.
*intros;exact(QbSc.leaf64 input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch(proj2 Live)Run).
+destruct(N.eq_dec(w2n op)92)as[H|N92].
*split.
-- intros;refine(YgAq input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _(proj1 Live) (proj2 Live)Run).
unfold w2w in Fetch;now rewrite H in Fetch.
-- intros;exact(YfIW input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch(proj2 Live)Run).
*split.
-- intros NI NP;exact(Index No N64 N92 NI NP(YgBh a op No N64 N92 NP)).
-- intros Ib NW NP;exact(Next Ib No N64 N92 NW NP(YgBh a op No N64 N92 NP)).
Qed.
End Arithmetic.
End QbSs.
Module Qeb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeJ Qas Qa3 QaP QaH Qbp Qb7.
Open Scope N_scope.
Import Qgm Qfy Qa2 QE2 QRX FrameIterationWork QaG Qco Qee QZ Qbv BBCopy Qku Qab.
Local Opaque evaluate guestAst.
  Definition YEA {F}(s:state 64 F)base credit:Prop:=Yfx s credit/\exists ev rec,YF s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YdU s ev/\chain_aligned s base rec ev/\ Yl s base 16=panSem.Word(n2w 0).
Definition YlF {F}(s:state 64 F):Prop:=exists base credit,YEA s base credit/\credit<=30000002.
Lemma YgBk {F}(head:state 64 F): (exists n,YBo 1 head=Some n/\n<=30000002) -> (forall ev,YF head ev ->YdU head ev) ->YlF(Ydf head).
Proof.
intros(n&Pot&Limit)Al.
destruct(YdYU head n Pot)as(ev&rec&E&C&Kind).
assert(G:Yfx head n)by(apply Y2b;exists 1%nat;exact Pot).
exists rec,n;split;[split;[exact(YMr head(Ydf head)n eq_refl eq_refl G)|]|exact Limit].
exists ev,rec;split;[exact E|split;[exact C|split;[exact(Al ev E)|split;[constructor|exact Kind]]]].
Qed.
Definition YgBl {F}(x y:state 64 F):Prop:=forall base credit,YEA x base credit ->credit<=30000002 ->exists next,YEA y base next/\next<=credit.
Definition meter_steps {F}(head:state 64 F)cut:Prop:=forall x y,driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->YgBl x y.
Lemma YgBm {F}(head:state 64 F)cut:YlF(Ydf head) ->meter_steps head cut ->forall x,driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YlF x.
Proof.
intros Entry Next x Past;induction Past as[|x y Past IH On Step];[intros;exact Entry|].
intros Active Time.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
destruct(IH On ltac:(lia))as(base&n&Live&Limit).
destruct(Next x y Past On Step Active Time base n Live Limit)as(m&P&Bound).
exists base,m;split;[exact P|lia].
Qed.
Lemma Ysc {F}(x s:state 64 F):YlF x ->Yj s=Yj x ->YeD s/\(forall ev,YF s ev ->YMF(memory s)ev=true) /\ (forall op,~YgBX s op).
Proof.
intros(base&credit& (Gas&ev&rec&Act&C&Al&_) &Limit)Frame.
destruct(Yayk x credit Gas)as(e&rc&tail&E&R&_&Weight).
unfold YF in Act;rewrite Act in E;injection E as<-.
assert(Cap:w2n(load_table(memory x)ev 64)<=30000002).
{ assert(L:Ybw x ev 64<=credit).
{ rewrite Weight;change(Ybw x ev 64<=Ybw x ev 64+Ybw x ev 192+1+YgL x ev rc+Yhk x tail);lia. }
unfold Ybw in L;rewrite Ybx in L;change(w2n(load_table(memory x)ev 64)<=credit)in L;lia. }
assert(Actual:forall v,YF s v ->v=ev).
{ intros v A;unfold YF in A;rewrite(f_equal(@globals 64 _)Frame:globals s=globals x),Act in A;now injection A. }
assert(Mem:memory s=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Len:w2n(load_table(memory x)ev 32)mod 32=0).
{ destruct Al as(w&Word&Al);rewrite Ybx in Word;injection Word as<-;exact Al. }
split;[|split].
- intros v A;rewrite(Actual v A),Mem;unfold YzO;apply andb_true_iff;split;[now apply N.eqb_eq|apply N.leb_le;lia].
- intros v A;rewrite(Actual v A),Mem;apply Ye2n;[exact Al|lia].
- intros op(v&A&Bad);rewrite(Actual v A),Mem in Bad;intuition lia.
Qed.
End Qeb.
Module QlL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QaG QJ Qeb Qa2 Qee QZ QPT QBl QaK5 Qbr QarF QxL QxN Q87 Qxo QeG FrameIterationWork Qa3 Qbp QaH Qcj QcE QQ QG QY Qar Qcc Qai Qab Qac QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YDk {F}(s:state 64 F)base:Prop:=exists ev rec,YF s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YdU s ev/\chain_aligned s base rec ev/\Yl s base 16=panSem.Word(n2w 0).
  Definition YGX {F}(x y:state 64 F)credit:Prop:=forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->exists next,Yfx y next/\next<=credit.
Lemma YgBn {F}(start x y:state 64 F)credit:mapped x ->YZ x ->Yb4 start x ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->YGX x y credit ->exists next,Yfx y next/\next<=credit.
Proof.
intros M Arena(ev&rec&tail&root&stack&Stack&Nest&Ch&_)Run Gas Other.
assert(Head:YdzY x)by(exists ev,rec,tail,root,stack;auto).
assert(Geo:Yaz4 x).
{ intros a b rest Current;destruct(YcCj _ _ _ _ Current)as(d&I).
apply YcCa;exact(proj1(YdzZ x d a b rest Head I)). }
assert(Operands:Ybu2 x).
{ intros a b rest Current;destruct(YcCj _ _ _ _ Current)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Order).
exact(YcCe x a b rest hp fp sp Ptr Order(proj2(proj2(YdzZ x d a b rest Head I)hp fp sp Ptr))). }
destruct(classical_dec(exists next,Yfx y next/\next<=credit))as[Done|No];[exact Done|].
destruct(YdzX x y credit M(proj1(proj2(proj2(proj1 Stack))))Geo(fun _ _ _=>Operands) (fun _ _ _=>conj Operands Arena) (fun e E Need Push Imm _=>False_rect _(No(Other e E Need Push Imm)))Run Gas)as(m&P&Bound).
exists m;split;[exact P|lia].
Qed.
Definition YgBo {F}(start head:state 64 F)cut:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->YDk y base/\YGX x y credit.
Theorem YgBp {F}(start head:state 64 F)lower cut:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Yb4 start x) ->YgBo start head cut ->meter_steps head cut.
Proof.
intros M B Root U P Le Earlier Steps x y Prefix On Run Next Time base credit Live Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(Yme start x Yce lower M B U P eq_refl At ltac:(lia))as Ar.
pose proof(Earlier x Prefix On ltac:(lia))as Head.
destruct(Steps x y Prefix On Run Next Time Head Ar base credit Live Cap)as(Al&Other).
destruct(YgBn start x y credit(path_mapped _ _ _ _ M At)Ar Head Run(proj1 Live)Other)as(m&Gas&Bound).
exists m;exact(conj(conj Gas Al)Bound).
Qed.
End QlL.
Module QbSt.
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
Import lemmas.
Import alignment.
Import QrV Q3J QO8 QBV QZ QT Ql5 QrZ QU Qb1 Qi9 Qco Qaa Qap QbD QAb Qbo QTR QQ QbDD Qnf QbEn QbDE Qzo Qbe Qf2 Qbc Qfx Qhq Qac Qaq QJ QbK Qaj Qbv QY QN QG QdU QJU QHv Qmc Qae Qak Qqb Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgBq {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yjk mark(effect_function YZR 5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAS f=true \/f=strlit "charge_gas") ->YJ site f args ->YcR body e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydm u ->mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->Ykx e x ev rec ->evaluate(q,x)=(r,z) ->YaX r ->globals z=globals x/\Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) -> (forall x z,globals z=globals x ->Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->Yad x ev ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaX o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YFs e x z ev rec D Bx))).
refine(proj1(YCA body e Q T _(Yqm _ _ Q T YZR _ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YZR in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma YgBr {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAS f=true \/f=strlit "charge_gas") ->YJ site f args ->YcR Yxo e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydm u ->mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn e hp0 ->w2n hp0<=scratchStart ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yxo,e)=(o,y) ->YaX o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec/\Yn x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YFs e x z ev rec D Bx)|unfold Yn in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YCA Yxo e Q T _(Yqm _ _ Q T YfUJ _ M 5)M YfK2 _ Yxo mcopy_rule_checked e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfUJ,YZR in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Vx(Ybx _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfK3 in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfUI x z r Cx Body Fl)as ->.
destruct(YfUH x z hp0 Cx Hx Body)as(Hz&Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yn in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk&Bf&Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb&cc&tp&_&_&Tp&Tr&_).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside&Closed&RootS).
pose proof(YMt _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybx _ _ _)(Ybx _ _ _)L(Ybx _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
End QbSt.
Module QbSu.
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
Import Qzk QbIW QbIV QZ QT QU QfQ QgH QK5 Qb1 QaF Qap QbD QaV Qx8 Qbo QQ Qbc Qhq QfW Qay Qbr QJ Qab QN QG Qao Qa2 Qge Qvx Qc9 Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import ListNotations.
Lemma YgBs {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaE x ev rec ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap((Ev&Cur& (empty&Empty) &_) &_)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Yfl x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybw;rewrite R,S.
exact(YayP x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Theorem YgBt {F}(s t:state 64 F)ev rec(op:word 64)f body: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,evaluate(body,set_locals FEMPTY(dec_clock(Ya2 s op)))=(o,y) ->YaX o ->YaE y ev rec/\spendable y ev<=spendable s ev) ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yz,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros Route Fn Keep Fetch M Fr Gap Call.
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaE z ev rec/\spendable z ev<=spendable s ev).
{ intros z r Run Good.
apply(YAT en z _ _ _(fun x=>YaE x ev rec/\spendable x ev<=spendable s ev)r Route(Yx4 _ _ Fn)eq_refl M);[| |exact Run|exact Good].
- intros x y D(W&B);split;[exact(YeG x y ev rec D W)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst D:memory y=memory x);exact B.
- intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&B);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(spendable(Yj t)ev<=spendable s ev);rewrite End.
exact(N.le_trans _ _ _(YgBs entry u ev rec err v Mz Fr Gap Lz Arg Body)B).
Qed.
Theorem YgBu {F}(start s t:state 64 F)(rev:bool)ev rec:mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w(YN4 rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Yad s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(Yffj start s t _ _ _(output_nullary rev) (output_code rev)Root Fetch M Call)as Hit.
refine(YgBt s t ev rec _ _ _(output_nullary rev)(output_code rev)_ Fetch M Fr Gap Call).
intros o y Body Flow;split.
- exact(proj1(Yffi start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow)).
- exact(Yffm start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena(proj1 Live)Body Flow).
Qed.
End QbSu.
Module QbSv.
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
Import lemmas.
Import alignment.
Import Qfa QrV Q3J QO8 Qhi QBV QT Qa4 Ql5 QU Qb1 Qi9 Qan Qaa Qap QbD QAb QCw Qbo QQ Qzo Qbc Qfx Qhq Qac Qaq QJ QbK Qaj QY QN QG QdU QJU QHv Qae Qak Qqb Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgBv {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAS f=true \/f=strlit "charge_gas") ->YJ site f args ->YcR YsX e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydm u ->mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->Yn e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(YsX,e)=(o,y) ->YaX o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YFs e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YCA YsX e Q T _(Yqm _ _ Q T YfNo _ M 5)M YfOi _ YsX YfP6 e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNo in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfP7 x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli YsX e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfP7 x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli YsX e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfP8 x z args Ydm ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfOj in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Ykx e y' ev rec)by(apply(Y96 e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YUp YsX e Q(strlit "stack_push")).
{ unfold YUp;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(Yli YsX e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfPA y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbM(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YFr y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(YdcL(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfP9(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YSB(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YUp YsX e Q(strlit "pc_add")).
{ unfold YUp;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfP7 y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(Yli YsX e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(YjP y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YIR y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfP5 x z r Q YsX e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End QbSv.
Module QgZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1E QbFx QbFw QbEY QMI QAx QbCW QbDe QOs QVS QZ QdX QmM Qb1 QaF Qaa Qap Qlh QVL Qx8 Qfp QQ Qbc Qac QJ Q6B QN QG Qkh QVr QbEZ.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Import ListNotations.
Definition YgBw:list N:=[86;87;92;53;64;4;5;6;7;9;8;74].
Definition YgBx {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Lemma YgBy input ctxt s0 k s t ev rec b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w b)) ->List.In b YgBw ->YgBx s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\Yl t ev 32=Yl s ev 32.
Proof.
intros D start M0 At Fetch Byte(bs&Bs&Fit)Fr Gap Live Call.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:Yna ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YvG s ev(ev+n2w 32)%w).
{ intros bank c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
set(addr:=(ev+n2w 32)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;pose proof(proj1 Fr);lia).
assert(Hand:Yfq ev rec addr).
{ unfold addr;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
- cbn in I;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cell:cellP s ev rec addr(memory s addr))by(exact(conj Live(conj Apart eq_refl))).
assert(Jump:forall c,b=YHN c ->YdX s t ev rec/\Yl t ev 32=Yl s ev 32).
{ intros c ->;split;[exact(YfKC c s t ev rec Fetch M Fr Gap Live Call)|].
exact(YfLJ c s t ev rec addr Fetch M Fr Gap Class(proj2 Class 0(or_introl eq_refl))Hand Cell Call). }
destruct Byte as[<-|[<-|[<-|[<-|[<-|Ar]]]]].
- exact(Jump false eq_refl).
- exact(Jump true eq_refl).
- split;[exact(YfSw input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
exact(YfT0 input ctxt s0 k s t ev rec addr D At Fetch M Fr Gap Class Hand High Cell Call).
- split;[exact(YfLC input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
destruct calldata_nullary_route as(R&Fn).
exact(YfLh input ctxt s0 k s t ev rec _ _ _ addr D R Fn(YfLg input ctxt s0 k ev rec addr(memory s addr)D Fr Gap Class High)At Fetch M Fr Gap Hand Cell Call).
- split.
+exact(YWI input ctxt s0 k s t ev rec(n2w 64)D At ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call).
+exact(YfM5 start s t ev rec addr bs _ M0 At ancestor_byte_checked Fetch Fr Gap Class Hand Bs Fit ltac:(right;lia)Cell Call).
- destruct(Y99 input ctxt s0 k s D At)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
change(List.In b(YfX7++YfZz))in Ar.
apply in_app_iff in Ar as[A|A].
+assert(C:YfI4(n2w b)=true/\Y1V(n2w b)=true).
{ destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YWI input ctxt s0 k s t ev rec _ D At(proj2 C)Fetch M Fr Gap Live Call)|].
exact(YfSo input ctxt s0 k s t ev rec addr ws _ D At(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
+destruct(Yfa0 b A)as(C&Pr).
split;[exact(YWI input ctxt s0 k s t ev rec _ D At Pr Fetch M Fr Gap Live Call)|].
exact(YfZr input ctxt s0 k s t ev rec addr ws _ D At C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
Qed.
End QgZ.
