From Candidate Require Import ProofBatch0074 ProofBatch0075 ProofBatch0078 ProofBatch0077 ProofBatch0035 ProofBatch0007 ProofBatch0054 ProofBatch0021 ProofBatch0000 ProofBatch0012 ProofBatch0024 ProofBatch0067 ProofBatch0056 ProofBatch0023 ProofBatch0019 ProofBatch0006 ProofBatch0014 ProofBatch0018 ProofBatch0065 ProofBatch0025 ProofBatch0022 ProofBatch0057 ProofBatch0064 ProofBatch0011 ProofBatch0003 ProofBatch0002 ProofBatch0029 ProofBatch0010 ProofBatch0055 ProofBatch0043 ProofBatch0073 ProofBatch0084 ProofBatch0045 ProofBatch0059 ProofBatch0013 ProofBatch0001 ProofBatch0088 ProofBatch0036 ProofBatch0063 ProofBatch0062 ProofBatch0058 ProofBatch0081 ProofBatch0004 ProofBatch0047 ProofBatch0087 ProofBatch0086 ProofBatch0040 ProofBatch0034 ProofBatch0071 ProofBatch0060 ProofBatch0044 ProofBatch0051 ProofBatch0026 ProofBatch0046 ProofBatch0009 ProofBatch0042 ProofBatch0053 ProofBatch0076 ProofBatch0039 ProofBatch0005 ProofBatch0082 ProofBatch0066 ProofBatch0028 ProofBatch0041 ProofBatch0069 ProofBatch0038 ProofBatch0083 ProofBatch0061 ProofBatch0020 ProofBatch0049 ProofBatch0032 ProofBatch0037 ProofBatch0050 ProofBatch0052 ProofBatch0072 ProofBatch0008 ProofBatch0068 ProofBatch0030 ProofBatch0070 ProofBatch0031 ProofBatch0033 ProofBatch0079 ProofBatch0080 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module QSA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QSu Q2V QRp QN QT QJ ProtectedGlobal QcK Qaq Qas Qab Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qca QcK Q2V QJ.
  Import SiteTracker QtL QDq.
Import lemmas.
  Import Qaq.
  Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b|Seq a b|If _ a b=>lsub a++lsub b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h|_=>[]end.
Lemma Yfsc:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
Proof.
fix IH 1;intros root p I r J.
destruct root as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[lsub]in I|-*;destruct I as[<-|I];try exact J;right;try contradiction.
- exact(IH b p I r J).
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- exact(IH b p I r J).
- destruct o as[[d[[t[k h]]|]]|];try contradiction;exact(IH h p I r J).
- exact(IH b p I r J).
Qed.
Lemma Yfsd p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F)q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;first[exact(Yfsd _)|apply in_or_app;left;exact(Yfsd _)|apply in_or_app;right;exact(Yfsd _) |destruct(negb _);apply in_or_app;[left|right];exact(Yfsd _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F)q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(Yfsc root p IH q(lchild_sub p s q u L)).
Qed.
Definition Yfse(p:prog 64):bool:=match p with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(Yfse p))(lsub(Yh guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfsf {F}(fin u:state 64 F)q args:lreach(Yh guestFn_finish_child)fin q u ->YJ q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[YJ]in H;try contradiction;destruct H as[->_];cbn[Yfse]in All;rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End QSA.
Module QUo.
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
Import QP2 Qtl QSN QSA SiteTracker QF4 Qe0 QFr QeS QtL QjO QzB QvD QAJ Qmt QZ Que Qap QaG Qaq Qes QQ Qct Qae QN QT QJ Qtb QU Qac Qdd Qbv QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Fixpoint psize(p:prog 64):N:=match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b|Seq a b|If _ a b=>1+psize a+psize b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h|_=>1 end.
Lemma Yfsg:forall p r,List.In r(lsub p) ->psize r<=psize p.
Proof.
fix IH 1;intros p r I.
destruct p as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[lsub]in I;destruct I as[<-|I];try lia;try contradiction.
- pose proof(IH b r I);cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
- destruct o as[[d[[t[k h]]|]]|];try contradiction;pose proof(IH h r I);cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
Qed.
Lemma Yfsh {F} X(s u:state 64 F)q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(Yfsg X q(lreach_sub X s u q R));lia. Qed.
Ltac szdiff E:=apply(f_equal psize)in E;vm_compute in E;discriminate E.
Ltac dstep P R1 R2:=let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let v:=fresh "v" in let v':=fresh "v" in let E:=fresh "E" in let E':=fresh "E" in let Hv:=fresh "Hv" in destruct(tdecl _ _ _ _ _ _ _ _ _ P R1)as[(E&_)|(v&E&P1&Ra)];[exfalso;szdiff E|];destruct(tdecl _ _ _ _ _ _ _ _ _ P R2)as[(E' &_)|(v' &E' &_&Rb)];[exfalso;szdiff E'|];rewrite E in E';injection E' as Hv;subst v';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Ltac sstep P R1 R2:=let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let w:=fresh "w" in let w':=fresh "w" in let E:=fresh "E" in let E':=fresh "E" in let Rl:=fresh "Rl" in let Hw:=fresh "Hw" in destruct(tseq _ _ _ _ _ _ _ P R1)as[(E&_)|[Rl|(w&E&P1&Ra)]]; [exfalso;szdiff E|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|];destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' &_)|[Rl|(w' &E' &_&Rb)]]; [exfalso;szdiff E'|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|];rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Theorem Yfsi {F}(e d1 d2:state 64 F):lreach(Yh guestFn_finish_child)e YeJ d1 ->lreach(Yh guestFn_finish_child)e YeJ d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.
  Lemma Yfsj {F}(e s:state 64 F)q args:lreach(Yh guestFn_finish_child)e q s ->YJ q(strlit "min")args ->exists ds,lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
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
{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Yl4(strlit "kind")YcH eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfsQ sn mid gwz Test Message Create)as Same end.
destruct(YfsW _ _ _ _ SetRec)as((cv&Cv&Cc) &Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(YgT _ _ _ Cv)as(cw& ->);exists cw;exact Cc.
Qed.
Corollary Yfsk {F}(e s:state 64 F):lreach(Yh guestFn_finish_child)e YtP s ->exists ds,lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(Yfsj e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.
  Theorem Yfsl {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yl fin rec0 0=panSem.Word parent0 ->YH parent0 ->Yhs fin parent0 ->Yss fin parent0 prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent0) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent0/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->forall ds arm s len parent rec,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(Yfsk fin s Scope)as(d&Pd&_&EvF&Kf&cw&Cw).
pose proof(Yfsi fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YF in A;rewrite Ev0 in A;injection A as<-.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Dispatch))as Ms.
assert(Pds:Yhs ds parent0)by(apply(YfsZ fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yss ds parent0 prev)by exact(YfSg fin ds parent0 prev Mem Room).
assert(St:Ya9 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YfSe ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap(fun a Ra=>Roll ds a Dispatch Mem Ra)Run 24 ltac:(unfold Yn8;auto)).
- exact(YfSf ds s parent0 cw prev Ms Fr St Roomd Low Gap(fun a Ra=>Merge ds a Dispatch Mem Ra)Run 24 ltac:(unfold Yn8;auto)).
Qed.
Theorem Yfsm {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yl fin rec0 0=panSem.Word parent0 ->YH parent0 ->Yhs fin parent0 ->Yss fin parent0 prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent0) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent0/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->forall ds arm s len parent rec,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(Yfsk fin s Scope)as(d&Pd&_&EvF&Kf&cw&Cw).
pose proof(Yfsi fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YF in A;rewrite Ev0 in A;injection A as<-.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Dispatch))as Ms.
assert(Pds:Yhs ds parent0)by(apply(YfsZ fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yss ds parent0 prev)by exact(YfSg fin ds parent0 prev Mem Room).
assert(St:Ya9 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YfSe ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold Yn8;auto)).
- exact(YfSf ds s parent0 cw prev Ms Fr St Roomd Low Gap(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold Yn8;auto)).
Qed.
End QUo.
Module QhD.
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
Import QP2 Qtl QSA SiteTracker QF4 Qe0 QFr QtL QjO QvD QAJ QZ Qap QaG QQ QN QT QJ Qtb QU Qac.
Open Scope N_scope.
Import QUo QjU QCR QGb Qao Qay Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0&_)|(v&E&P1&R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in destruct(tseq _ _ _ _ _ _ _ P R)as[(E0&_)|[Rl|(w&E&P1&R1)]]; [exfalso;szdiff E0|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma YW2 {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e YeJ ds ->FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y3n _ _ _ _ SetRec)as(_&Lrec);destruct(Y3n _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(Yl4(strlit "child")YcH eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
  Definition YqF {F}(s:state 64 F)(child:word 64):= (YKQ(memory s)child 168 264/\YKQ(memory s)child 176 272) \/exists hp a b,YfF s hp child a b/\w2n hp<=w2n child.
Lemma Yfsn {F}(s t:state 64 F)(child parent:word 64):mapped s ->Ya s(strlit "child")child ->YH child ->YH parent ->w2n child<=w2n parent ->YqF s child ->evaluate(YiJ,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A&B)|(hp&a&b& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)]E.
- destruct(Yaz YA YiJ s)as(k&W).
destruct(YeX5 s t child k M Ch A B E W)as(_&Mem&_).
intros i _;unfold Yl;apply Mem.
- exact(YfSG s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma Yfso {F}(s t:state 64 F)child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YqF s child ->YqF t child.
Proof.
intros Mem Dom Byte[(A&B)|(hp&a&b&R&Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(YdDW s t hp child a b Mem Dom Byte R)Floor).
Qed.
  Import SourceSemantics.
Import Quw Qab QAz.
  Lemma Yfsp {F}(fin:state 64 F)(ev parent:word 64):mapped fin ->YF fin ev ->YH ev ->YH parent ->w2n ev<=w2n parent ->YqF fin ev ->forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ D))as Md.
assert(Ch:Ya ds(strlit "child")ev)by(unfold Ya;rewrite(YW2 fin ds D);exact Ev).
assert(Rd:YqF ds ev).
{ apply(Yfso fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Y8 _ _ _ _ D))|exact Ready]. }
exact(Yfsn ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.
  Definition YOG:=match drop_declarations 11(Yh guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma Yfsq {F} X(s u:state 64 F)q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma Yfsr {F} p(s:state 64 F)r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma Yfss {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_& ->)|(r&w&L&R')];[reflexivity|exfalso].
destruct(Yfsr _ _ _ _ L)as[(g&b&E)|Lt];[exact(NW g b E)|].
pose proof(Yfsg r p(lreach_sub r w u p R'));lia.
Qed.
Lemma Yfst {F}(e sn mid:state 64 F):lreach(Yh guestFn_finish_child)e YcH sn ->evaluate(YcH,sn)=(None,mid) ->lreach(Yh guestFn_finish_child)e YOG mid.
Proof.
intros R Run.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcH<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfss _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(Yfsq _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
  Lemma Yfsu {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e YeJ ds ->exists sn mid,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ memory ds=memory mid/\locals ds=locals mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec);destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Yl4(strlit "parent")YcH eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
  Lemma Yfsv {F}(fin:state 64 F)(rec ev parent:word 64):mapped fin ->YF fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->YH ev ->YH parent ->w2n ev<=w2n parent -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid ev) ->forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(Yfsu fin ds D)as(sn&mid&Lsn&Frame&Ch&Cr&Mem&Loc&_).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:Ya(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YW2 fin ds D);exact Ev. }
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Frame;exact(proj1 M)).
assert(Rx:YqF(set_var(strlit "empty")v ds)ev).
{ apply(Yfso mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yj sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YI _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Y8 _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(Yj sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(Yfsn _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End QhD.
Module QbMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ3 QbIi Q4I QbJ4 QbIh QyN Qcq QbJ6 Qbf Qae QnC QG QY QJ SiteTracker Qe0 QU QF4 QFr Qb1Z QQ QT Qac Qaw Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJB QaEj QhD QZ Qaa Qab QRz Qlc.
Definition Yfsw {F}(en:state 64 F):=exists msg key hp,eval en Yfhy=Some(ValWord msg) /\Yn en hp/\w2n msg+176<=w2n hp/\ sourceBase<=w2n key/\w2n key+27<=w2n hp/\Yl en msg 32=Word key.
Lemma Yfsx {F}(s:state 64 F)msg key value:Ya s(strlit "msg")msg ->Yl s msg 32=Word key ->eval s YfiA=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(Ybj _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as<-;reflexivity.
Qed.
Theorem Yfsy input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->Yfsw en ->YfiK en.
Proof.
intros D start Root(msg&key&hp&Read&Hp&Room&Low&High&Slot)u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 YcL en)as P.
rewrite written_prefix_shape in R.
change(lreach YcL en(Dec(strlit "msg")One Yfhy(Dec(strlit "te")One(Yfhz 8)(Dec(strlit "benv")One(Yfhz 0) (DecCall(strlit "written")One(strlit "htab_new")Yfgw Yfhx))))en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad&_)|(v&V&P1&R1)];[discriminate Bad|rewrite Read in V;injection V as<-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad&_)|(te&T&P2&R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(ben&Bn&P3&R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in*.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|(body&ls&rt&rv&fin&Enter&Run&_&P4&R4)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W&I&F).
destruct(YdbN start caller Yfht(DecCall(strlit "written")One(strlit "htab_new")Yfgw Yfhx)M(Yaa _ _ _ D)W I eq_refl eq_refl F eq_refl At)as(h&Ptr&Base&Limit&Align).
change(Yn en h)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(Yfgx caller body ls rt(proj1 Me)Enter)as(-> &KL&Cap).
destruct(Y6v(set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align ltac:(vm_compute;reflexivity)KL Cap Run)as(-> &stop&New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in*.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
pose proof(Ybo2(set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:Ya gate(strlit "written")hp)by apply Yrf.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad&_)|[Inside|(z&Insert&P5&R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad&_)|(? & ? &L&_)];[discriminate Bad|inversion L].
- destruct(Yfgu _ _ _ _ _(path_mapped _ _ _ _ Me(Y8 _ _ _ _ P4))Written New Insert)as(_&Loc&_&_&Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad&_)|(rd&rl&rr&val&mid&Call&Zero&_&P6&R6)];[discriminate Bad|].
pose proof(Yfss(Seq YfiB YfiC)_ _ ltac:(intros;discriminate)R6)as ->.
destruct Call as(vs&Args&Look&_);rewrite(Ydb _ _ _ _(proj1 Me)P5)in Look.
pose proof(Yb3 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(Ydb _ _ _ _(proj1 Me)P5)Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in*.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold Ya in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as<-.
assert(Msg:Ya cond(strlit "msg")msg).
{ unfold Ya;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:Yl cond msg 32=Yl z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:Yl gate msg 32=Yl en msg 32)by exact Kept.
assert(Final:Yl cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans(Old _(or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(Yfsx cond msg key value Msg Final Actual)(conj Low High)).
Qed.
End QbMb.
Module QbMc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJO QbJ5 QyN QbJD QcK Qq3 SiteEm SiteTracker Qca QJ Qaf QT QN QnC.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJQ Qaxr QcT Qak Qh0.
Definition delete_call(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel") |_=>false end.
Example delegated_destroy_check:forallb(fun p=>negb(delete_call p))(subs YcL)=true/\ forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(delete_call p))(subs(bodyof g)))YSi=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfsz {F} mark(en s:state 64 F)site:forallb(fun p=>negb(mark p))(subs YcL)=true ->forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(mark p))(subs(bodyof g)))YSi=true ->code en=Yi ->reached YcL en site s ->mark site=true ->exists u,reached YcL en(Yh guestFn_destroy_storage)u/\ lreach(Yh guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A&B&_).
pose(YfjD:=fun f I=>YsY f YSi(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YsY f YSi(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YOu _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YSi).
{ destruct(YdiV YcL en YSi C YfjD child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfjD g(YK4 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YK4 _ _ _ _ Ip Here)). }
pose proof(Ybz _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;subst g;exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
Theorem Yft0 {F}(en s:state 64 F)site:code en=Yi ->reached YcL en site s ->delete_call site=true ->exists u,reached YcL en(Yh guestFn_destroy_storage)u/\ lreach(Yh guestFn_destroy_storage)u site s.
Proof. exact(Yfsz delete_call en s site(proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.
Theorem Yft1 {F}(en z:state 64 F):code en=Yi ->reached YcL en(YN0 true)z ->exists writer,reached YcL en(Yh guestFn_destroy_storage)writer/\ reached(Yh guestFn_destroy_storage)writer(YN0 true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names&Parents&_).
destruct(Ygm YeKE(fun _=>false)Qaxr.journal_name Names Parents YcL en z(YN0 true)C eq_refl eq_refl At eq_refl)as(p&s&Prior&_& [Bad|(f&xs&ls&rt&N&Here&Enter& ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold Qaxr.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yft0 en s p C Prior D)as(w&W&L).
exists w;split;[exact W|exact(YeF _ w p s _ xs _ ls rt(Y8 _ _ _ _ L)Here Enter)].
Qed.
End QbMc.
Module QbMd.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QU QaQ QJ Qm5 Qbh QaJ QN Qat Qa9 Qad.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yft2 {F}(s t:state 64 F)hp row ret a:Ybl s hp row ->w2n hp<=w2n Yy ->code s=Yi ->Ya s(strlit "t")(Yo row) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(Ywu s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base&Width&Stride&Arrays).
intros(b&n&Segment&Cell&CellEnd).
destruct(YcE s hp _ _ _ _ Arrays Base Stride b n Segment)as(_&_&End).
change scratchStart with(w2n Yy)in Above;lia.
Qed.
End QbMd.
Module QbMe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QT QUm Qb0t QaE QQ Qac Qab QJ QDU Qb0k QaJ QbMd QWB Qat QaT Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation table_del:= (Yh guestFn_htab_del).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem Yft3 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&_).
destruct(Y2V en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;exact(YOh s t hp row key(n2w 1)ret Ready Hp Hi(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.
Theorem Yft4 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(YZP en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(YebT clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:Yl inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(YAZ inside bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(Yft2 inside last hp row v a Ready Hi(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End QbMe.
Module QbMf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD QZ QT QUm Qb0t QaE QQ Qac Qab QJ Qm5 Qs2 Qb0k QaJ QJw QWB Qau Qat QaT Qae Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Local Lemma Yft5(msg fence first a:word 64):w2n fence<=w2n msg ->w2n msg+176<=w2n first ->YD msg 176 a ->YD fence(w2n first-w2n fence)a.
Proof. unfold YD;lia. Qed.
Theorem Yft6 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->YD msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y2V en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Low:88<=w2n fence)by(exact(proj1(Bounds _ _ Own))).
exact(Ylk s t h row key(n2w 1)ret Ready Ptr Hi(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a Low ltac:(lia)ltac:(lia)((proj1(YfV _ _))Apart _ _ Own) (Yft5 msg fence first a Fence Msg Cell)).
Qed.
Theorem Yft7 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YD msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_).
destruct(YZP en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(YebS clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&hp&stop&Heap&Stop&Align&Span&BsG&TxG&Domain&Byte&Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yl inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(YAZ inside bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Disjoint:Yau(fun b len=>b=fence/\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(Ywu inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a(Yd3h row fence(w2n first-w2n fence)a Disjoint(Yft5 msg fence first a Fence Msg Cell))).
unfold YD in Cell;apply Writes;[left;lia|lia].
Qed.
End QbMf.
Module QbMg.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QaL QQ Qhl Qec Qab Qs2 Qbh QaJ QOB Qau Qat QaT Qy6 Qae Qa9 QcU Qad.
Open Scope N_scope.
Theorem Yft8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yl s(owner_record owner bs tx msg)(record_offset spec)=Word(Yo selected) ->YaT s hp selected ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YO7 s hp selected key ->Yb0 s bs tx -> (forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yo row) ->YaT s hp row ->Yau owns row ->Yau(YV row)selected) ->mapped s ->Ya s(strlit "t")(Yo selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(YeWu s t bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)as(stop&target&Next&Span&Addr&Width&Done&Tables&Keep).
split;[exact Tables|].
pose proof R as(h&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yl;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents B Wide b len Seg)as(Low&Len&Top).
exact(Ylk s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run b len cell Low Len Top((proj1(YfV _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.
Theorem Yft9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yl s(owner_record owner bs tx msg)(record_offset spec)=Word(Yo selected) ->YaT s hp selected ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH(Yo selected)(array_order(table_arrays_at selected)) (Yde(table_arrays_at selected))key hp(Yaw selected) ->Yb0 s bs tx -> (forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yo row) ->YaT s hp row ->Yau owns row ->Yau(YV row)selected) ->mapped s ->Ya s(strlit "t")(Yo selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(Yft8 s t bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret R Member Field Selected Heap Al Limit(or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End QbMg.
Module QbMh.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import Qbm QZ QaL Qbi QcF QaJ Qat QaT Qae Qa0 QcU.
Open Scope N_scope.
Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:List.Forall2 P xs ys ->List.In x xs ->exists i y,List.nth_error xs i=Some x/\List.nth_error ys i=Some y/\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros[<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i&y&Left&Right&Good);exists(S i),y;auto.
Qed.
Theorem YftA {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec changed:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->List.In spec tx_rows ->record_offset spec<>8 ->Yl s tx(record_offset spec)=Word(Yo changed) ->Ybl s hp changed ->forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yo row) ->YaT s hp row ->Yau(YV row)changed.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Heap Member Different Field Ready base off row Read Slot Live.
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
set(members:=(old++fresh)++warm)in*.
assert(Chosen:forall base spec row,YaU s base spec row ->List.In row members ->forall expected,Ybl s hp expected ->Yl s base(record_offset spec)=Word(Yo expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_&Value) &_&_).
apply(Yba s hp hp item Expected(proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i&selected&AtSpec&AtSel&Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(Yo changed)(map Yo fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map Yo fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj(map Yo old) (map Yo fresh)Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ YaL Block MemberBlock)as(j&peer&_&AtPeer&Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs YaL peer Bind InPeer row(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between(Yo row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite<-Eq].
- destruct(row_at_index _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(j&peer&AtRead&AtPeer&Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx(Build_record_table 8 20 24 32)peer Bind InPeer row(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map Yo fresh)i=Some(Yo changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map Yo fresh)j=Some(Yo row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map Yo fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End QbMh.
Module QbMi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qio QZ QT Qb0t QU Qeu Qaa QQ Qba Qhl Qac Qec QJ QaJ QbMg Qaj5 QWB QbMh QN Qau Qat Qaz Qbz QaT Qy6 Qae Qa9 Qa0 QcU.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem YftB {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->reached clear_storage en table_set s -> (forall hp row key,Yn s hp ->Yl s tx 24=Word(Yo row) ->Ybl s hp row ->Ya s(strlit "key")key ->YaT s hp row/\ YMH(Yo row)(array_order(table_arrays_at row)) (Yde(table_arrays_at row))key hp(Yaw row)) ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&_&_&_&_&_&_&_&Ts&_).
destruct(Y2V en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables Member Field)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row&Query).
refine(Yft9 s t bs pl rows n bo arr tx log builder msg fence first transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(YftA s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.
Theorem YftC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->R s ->Yb0 s bs tx ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx.
Proof.
intros R Code Key(Before&After)Tables Reads Run.
set(buf:=YE bs)in*.
destruct(YjU s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split.
- exact(YdaF s t bs pl rows n bo arr tx log builder msg fence first Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
refine(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Reads Ptr Stop(N.le_refl _)Domain Byte _ _ _).
+unfold Yl;apply Words;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold Yl;apply Words;left;rewrite Yq by(pose proof(w2n_lt buf);lia);lia.
+intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold YU in Away;unfold YD in Cell.
apply Words;lia.
Qed.
End QbMi.
Module QbMj.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qav QcT Qeh Qaf Qaq QJ Qdk QN QIJ Qak QFq.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Local Definition storage_mark(p:prog 64):bool:=match p with Call(Some(None,None))f[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&bool_decide(k=strlit "k") &&bool_decide(v=n2w 1) |_=>false end.
Local Definition YftD(p:prog 64):bool:=match p with|Seq a b=>storage_mark a&&negb(storage_mark b) |DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make") |_=>false end.
Local Definition YftE(p:prog 64):bool:=match p with Seq a _=>storage_mark a|_=>false end.
Local Definition YftF:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))YftF.
Local Definition YftG(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p) |_=>false end.
Local Example storage_mark_checked:YBi storage_mark YftD Ymx/\ excludes_site(Yiw storage_mark YftD)(fun _=>true)clear_storage=true/\ forallb(YaD YftG in_clear)(functions guestAst)=true/\ excludes_site YftG in_clear clear_storage=true/\ forallb(YaD YftE in_clear)(functions guestAst)=true/\ excludes_site YftE in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_key_decl:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu9,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[in_clear].
Local Lemma YftH {F}(en caller:state 64 F)site args:code en=Yi ->reached clear_storage en site caller ->YJ site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_&_&Sites&Safe&_).
pose proof(YaR _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];cbn[YftG]in Good;apply Bool.negb_false_iff;exact Good.
Qed.
Theorem YftI {F}(en caller:state 64 F)site args buf:code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->YJ site(strlit "htab_set")args ->Ya caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl&Parents) &Root&_&_&Local&Scope).
pose proof(YftH en caller site args Code At Call)as Mark.
destruct(Ygm storage_mark YftD Ymx Decl Parents clear_storage en caller site Code Root eq_refl At Mark)as(p&s&Visit&Edge& [Parent|(f&xs&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(YaR _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(YN _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1&&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[YftD]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_=>pose proof Entry as(vs&Operands&Lookup&Tick);pose proof(Yal s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->end.
discriminate Mark.
+match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_=>pose proof Entry as(vs&Operands&Lookup&Tick);pose proof(Yal s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->end.
assert(ReachedKey:reached clear_storage en Yu9(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(Ym2 en _ _ _(or_intror(or_introl eq_refl))Code ReachedKey); [exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(Yu9,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_=>pose proof(YGf(set_locals ls(dec_clock s))_ buf ret Cs Global Fit KeyRun)as ->end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Lemma YftJ p args:storage_mark p=true ->YJ p(strlit "htab_set")args ->exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]end;try discriminate Mark.
cbn[YJ]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.
Local Example storage_mark_decl:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YftK {F}(en caller:state 64 F)site args buf ls rt:code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->YJ site(strlit "htab_set")args ->QJ.entry_call caller(strlit "htab_set")args(Yh guestFn_htab_set)ls rt ->Ya(set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(YftI en caller site args buf Code Buf Fit At Call)as Key.
destruct(YftJ site args(YftH en caller site args Code At Call)Call)as(field&value& ->).
destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbMj.
Module QbMk.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QlN QT QU Qaa QQ Qhl Qs2 Qbh QaJ QOB Qb3n Qau Qat QaT Qy6 Qae Qa9 Qkg Qa0 Qfu QcU Qad.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YftL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YO7 s hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygp s tx peer) ->Ygp t tx peer) /\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(YeWu s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(stop&target&Stop&Span&Address&Size&New&Tables&Keep).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(YrR t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yfc s t hp other Row Domain Byte).
assert(Apart:Yau(YV other)r).
{ exact(YenD s bs pl rows n bo arr tx log builder msg fence first hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ylk s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run b len a Low Len Top((proj1(YfV _ _))Apart b len Seg)Cell).
Qed.
Theorem YftM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YO7 s hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygp s tx peer) ->Ygp t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(YftL s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(Tables&Cells&Links&Regions).
exact(conj Tables(conj Cells Links)).
Qed.
Theorem YftN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygp s tx peer) ->Ygp t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(YftM s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret Layout Member Slot Linked Ptr Align Limit(or_introl Key)Map T K V Run).
Qed.
End QbMk.
Module QbMl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZ QT QaD Qio QbMe QbMf QbMi Qb0t QU Qav Qeu QajN QQ Qba Qhl Qeh Qf2 QP9 Qac QdF QEa Qec Qaj QcF Qaf Qaq Qaci QJ QbMj QaJ QWB QbMk QN Qau Qat Qaz Qbz QaT Qy6 Qae Qa9 QdB Qak Qkg Qa0 QFq QcU.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaD clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu9,One)) /\ YeU(strlit "htab_set")=true/\YeU(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YSZ {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->R caller/\Yb0 caller bs tx/\Yb7 caller tx/\ (forall spec,List.In spec tx_rows ->Ygp caller tx spec) /\ (forall off,off+8<=72 ->Yl caller tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\ (forall a,YD msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s/\Yb0 s bs tx/\Yb7 s tx/\ (forall spec,List.In spec tx_rows ->Ygp s tx spec) /\ (forall off,off+8<=72 ->Yl s tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YD msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YxO s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yl t tx off=Yl s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yic s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBQ s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdbD clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en site caller _ _ Closed Prefix(reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdJ _(@Yb3 F 10)p Good s t r(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb3 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(YftK en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yl z tx 24=Word(Yo row) ->Ybl z hp row ->YaT z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yl z tx 24=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yl z tx 24=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->YaT z hp row/\ YMH(Yo row)(array_order(table_arrays_at row)) (Yde(table_arrays_at row))key hp(Yaw row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yo row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Yba z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(Ydb1 z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(YftB en z t bs pl rows n bo arr tx log builder msg fence first ret Map Tables Indexes Entered Supported Run)as(Next&ReadNext).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y2V en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(YftN z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&RecordCell&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yic z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
*split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(Yft3 en z t bs pl rows n bo arr tx log builder msg fence first ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(Yft6 en z t bs pl rows n bo arr tx log builder msg fence first ret a Map Tables Entered Run Cell).
exact(Message a Cell).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu9 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yu9(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YftC z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjU z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(YV2 z t bs pl rows n bo arr tx log builder msg fence first hp hp(YE bs)64 Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)as(Keep&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yic z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
*split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold YD in Cell;pose proof(proj2 Order);lia.
Qed.
Theorem YftO {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->R caller/\Yb0 caller bs tx/\Yb7 caller tx/\ (forall spec,List.In spec tx_rows ->Ygp caller tx spec) /\ (forall off,off+8<=72 ->Yl caller tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(YSZ en caller site f args bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End QbMl.
Module Q2l.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaD Qas QZ Qaa QaE QiN QbO Qec QJr Qbh QaJ Qau Qat Qae Qad.
Open Scope N_scope.
Theorem YftP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log ->Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(YeVf s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
refine(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Read Ptr Stop(proj1 Span)Domain Byte _ _ _).
+unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents B Wide b len Seg)as(_&_&Top).
specialize(Away log YP b len J Seg).
unfold YD in Cell;unfold YU in Away;apply Write;lia.
Qed.
End Q2l.
Module QbMm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaD QZ QT QJX QU QaE QiN QaL QQ Qhl QP9 Qac QbO Qec QgY Qab Qaj QcF QJ QlH Q2l QaJ QbMg QOB QWB QbMh QbMk Qat QaT Qae Qa9 QdB Qkg Qa0 QcU.
Import Qau.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YftQ {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached commit en jset s -> (forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ forall a,YD msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzr en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEM jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb0 z bs tx).
{ apply(YftP s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(YV2 s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yaw row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yo row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaT z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan z base off(Yo q) ->YaT z stop q ->Yau(YS bs pl rows n bo arr tx log builder fence first)q ->Yau(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YftA z bs pl rows n bo arr tx log builder msg fence first stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Yft8 z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(YftL z last bs pl rows n bo arr tx log builder msg fence first stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycu last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(Yek last t bs tx End ReadsLast)|split;[|split]].
- apply(Yic s t tx Floor);intros spec MemberSpec.
change(Yl(Yj t)tx(record_offset spec)=Yl s tx(record_offset spec)).
rewrite End;change(Yl last tx(record_offset spec)=Yl s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YBQ last t tx spec(f_equal(@Yx F)End) (f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End) (LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Within:YD fence(w2n first-w2n fence)a)by(unfold YD in*;lia).
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YD in Cell;apply Write;[left;lia|lia].
Qed.
End QbMm.
Module QbMn.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QaQ Qsd QQ Qhl Qbi Qec QcF Qm5 QgR QqV QaJ QbMh Qau Qat QaT Qae Qa9 Qa0 QcU.
Open Scope N_scope.
Theorem YftR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->Yb0 s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->Yl s tx(record_offset spec)=Word(Yo selected) ->YaT s hp selected ->Yn s hp ->mapped s ->Ya s(strlit "t")(Yo selected) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yn s frontier ->YaU s tx spec row ->Ybl s frontier row ->Y0I t frontier(Yo row)(Yaw row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=selected)by(apply(Yba s hp hp row selected Ready(proj1 Row));congruence).
subst row;exact(proj1(Yd4j s t hp selected ret(proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(Yd3k s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec(Yo selected)ret Tables Member Field Map Tab Run Contents)as(TablesT&Keep&High).
split;[exact TablesT|].
pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(PtrT:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Reads Ptr PtrT(N.le_refl _)Domain Byte _ _ _).
- unfold Yl;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(YftA s bs pl rows n bo arr tx log builder msg fence first hp spec selected Tables Ptr Member Different Field(proj1 Row)base off q Which Slot Live)as ApartRows.
apply(Ywu s t selected hp ret(proj1 Row)Code Tab Run).
intros(addr&size&Target&CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YD in*;lia.
Qed.
End QbMn.
Module QbMo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qaa Qsd QQ Qhl Qbi QcF QgR Qm5 QqV QaJ Qb3n Qau Qat QaT Qae Qkg Qa0 Qfu QcU.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YftS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yo r) ->YaT s hp r ->Yn s hp ->mapped s ->Ya s(strlit "t")(Yo r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygp s tx peer) ->Ygp t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(Yd4j s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted&Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yn s frontier ->YaU s tx spec row ->Ybl s frontier row ->Y0I t frontier(Yo row)(Yaw row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=r)by(apply(Yba s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Yd3k s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec(Yo r)ret Layout Member Slot Map T Run Contents)as(Tables&Keep&High).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yfc s t hp other Row Domain Byte).
assert(Apart:Yau(YV other)r).
{ exact(YenD s bs pl rows n bo arr tx log builder msg fence first hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell;apply(Ywu s t r hp ret(proj1 Linked)Code T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YD in*;lia.
Qed.
End QbMo.
Module QbMp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QUm QaE QiN QQ QP9 Qac QbO QEa Qec Qab Qaj QcF QJ QbMn Qb0k Q2l QaJ QbMo QWB Qat QaT Qae QdB Qkg Qa0 QcU.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YftT {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Reads&Ordered&Link);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Link spec Member)). }
destruct(YZP en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(YebS clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:Yy8 s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(YftP s z bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_&ReadsZ).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(YV2 s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Ordered:Yb7 z tx).
{ apply(Yic s z tx Floor);intros spec Member;exact(Old _(transaction_field_fits spec Member)). }
assert(Slot:Yl z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaT z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 32=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(YftR z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot Selected Stop M T Eval)as(TablesLast&ReadsLast).
destruct(YftS z last bs pl rows n bo arr tx log builder msg fence first stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_&CellsLast&LinkedLast).
apply(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+apply(Yic z last tx Ordered);intros spec MemberSpec;exact(CellsLast _(transaction_field_fits spec MemberSpec)).
+intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End QbMp.
Module QbMq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QaB QcA Qji QT Qbl QaM Qab Qaj Qaf QJ QN Qdi QaA.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Definition Y6F:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition YJx:=Call(Some(None,None))(strlit "jdel")Y6F.
Local Definition YftU:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition YftV:=Seq YJx YftU.
Local Definition after_lookup:=match clear_storage with Dec _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition YftW:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=match p with Seq(If _(panLang.Return _)Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition YftX(p:prog 64):=match p with Seq(Call _ f _)(panLang.Return _) =>bool_decide(f=strlit "jdel")|_=>false end.
Local Example clear_prefix_checked:prefix_target lookup_mark[]clear_storage=Some after_lookup/\ prefix_target YftX[]on_hit=Some YftV/\ arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true/\ arithmetic_read_only(arithmetic_reader 10)YftW=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example after_lookup_shape:after_lookup=Seq YftW on_hit.
Proof. reflexivity. Qed.
Local Example journal_delete_decl:FLOOKUP Yi(strlit "jdel")=Some( [(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YftY {F}(s t:state 64 F)ret:code s=Yi ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists caller en last value,reached clear_storage s YJx caller/\ reached clear_storage s journal_del en/\Yj en=Yj caller/\ evaluate(journal_del,en)=(Some(panSem.Return value),last) /\Yj t=Yj last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup&Delete&Pure&Guard).
destruct(Yhh _ _ _ _ Lookup _ _ _ _ _(reached_root _ _)Run)as(u&result&Path&At&_&Suffix).
destruct(Ykq _ _ _ _ _ Path _ _ Suffix)as(v&Full&Frame).
rewrite Run in Full;injection Full as<-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(YftW,u))as[[out|]z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(YfS _ _ _ _ _ Path)as(mid&Prefix&Entry).
pose proof(YdJ _(@Yb3 F 10)_ Pure s mid None Code Prefix)as Begin.
pose proof(YdJ _(@Yb3 F 10)_ Guard u result(Some(panSem.Return ret)) (YN _ _ Code _ _ At)Gate)as End.
change(Yx(Yj t)=Yx s).
rewrite Frame;change(Yx result=Yx s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(Yhh _ _ _ _ Delete _ _ _ _ _ Hit Suffix)as(caller&stop&Cut&Tail&_&Exec).
destruct(Ykq _ _ _ _ _ Cut _ _ Exec)as(w&Whole&Same).
rewrite Suffix in Whole;injection Whole as<-.
destruct(YaG YJx YftU caller stop ret eq_refl Exec)as(after&Call&Return).
unfold YftU in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as<- <-.
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Seen.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&body&ls&rt&value&last&Args&Look&Body&_& ->).
assert(Entered:entry_call caller(strlit "jdel")Y6F body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Call]]. }
pose proof(YN _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+now rewrite Frame,Same.
Qed.
End QbMq.
Module QbMr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QZ QT QbMp QbMe QbMf QbMl QaE QQ Qba QEa Qec Qab Qaj QaJ Qau Qaz QbMq Qbz QaT QdB Qkg Qa0 QFq.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Theorem Y4e {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YD msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(YftY en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live&Indexes&Ordered&Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(YSZ en caller(YJx)(strlit "jdel")Y6F bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yl z tx 32=Yl en tx 32).
{ change(Yl(Yj z)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym2 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (YftT en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))as(Live&IndexesLast&OrderedLast&LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+intros a High;change(memory(Yj t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yft4 en z last bs pl rows n bo arr tx log builder msg fence first value a Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(Yj z)a=memory en a);rewrite Entry;exact(Scratch a High).
+intros a Cell;change(memory(Yj t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yft7 en z last bs pl rows n bo arr tx log builder msg fence first value a Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(Yj z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.
Theorem YftZ {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(Y4e en t bs pl rows n bo arr tx log builder msg fence first ret Map Ready Reads Floor Links Order Key Before After Log Cap Run)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbMr.
Module QbMs.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZ QT QbLy QbMm QU QaE QQ Qba Qac QEa Qec Qab Qaj Qaf QJ Qfc QbMr QaJ QOB QN Qat Qaz Qbz QaT Qae Qa9 QdB Qkg Qa0 QFq.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=commit_writer f||arithmetic_reader 10 f||match fuel with|O=>false|S k=>match FLOOKUP Yi f with|Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p|None=>false end end.
Local Example commit_control:checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import Qau.
Theorem Y0H {F}(en t:state 64 F)ret(P:state 64 F->Prop):code en=Yi -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->Yyp commit en P commit_writer ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,Yyp commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;cbn[indexed_commit_callee]in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[pose proof(YN _ _ Code _ _ Visit)as C;destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same(Yj u)(Yj v) (@Yb3 F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
exact(YNH commit en P Code(fun _=>false)(indexed_commit_callee fuel)IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same(Yj t)t eq_refl eq_refl eq_refl).
exact(YNH commit en P Code(fun _=>false)(indexed_commit_callee 4) (Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _(reached_root _ _)Run Logic.I(Same en(Yj en)eq_refl eq_refl eq_refl Seed)).
Qed.
Theorem Yfta {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YD msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ (forall a,scratchStart<=w2n a ->memory st a=memory en a) /\ (forall a,YD msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Scratch&Message);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YftQ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(Yfr5 en u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.
Theorem Yftb {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(Yfta en t bs pl rows n bo arr tx log builder msg fence first ret Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbMs.
Module QDz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT QJs QU QaE QQ Qba Qec QbMs QaJ Qat Qaz Qbz QdB Qkg Qa0 Qad.
Open Scope N_scope.
Definition Ynu tx(key:word 64):=w2n key+27<=w2n(tx:word 64)+72 \/(w2n Yy<=w2n key/\w2n key+20<=dimword 64).
Theorem Yftc {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")address ->Ynu tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yftb en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yzb en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QDz.
Module QbMt.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QRy Qagq QT Qtt QQ Qec QaJ Qae Qby QdB Qkg Qa0 Qad.
Open Scope N_scope.
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Theorem Yftd {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->table_heap_frame s t hp(Yac hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(YdUI s t hp ret Map Ptr Hi Run)as(_&Span&G&Keep).
set(next:=Yac hp(n2w 56))in*.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite YcQf by(try exact Al;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
constructor.
- exact Ptr.
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.
Theorem Yfte {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_).
exact(Yq1 s t bs pl rows n bo arr tx log builder msg fence first hp(Yac hp(n2w 56))Layout Indexes Floor Links(Yftd s t hp ret Map Ptr Align Hi Run)).
Qed.
End QbMt.
Module QbMu.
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
Import QT QU QNL Qav QcT Qeh Qaf Qaq QJ Qdk QN Qa9u.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation Yftf:= (strlit "modify_state_commit").
Local Definition Yftg(p:prog 64):bool:=match p with Seq a(DecCall _ _ f _(Seq(If _ _ _) (panLang.Return _))) =>invokes_name(strlit "set_account")a&&bool_decide(f=strlit "acct_is_empty") |_=>false end.
Local Definition Yfth key account(p:prog 64):bool:=match p with panLang.Call(Some(None,None))f[Var Local k;Var Local v] =>bool_decide(f=Yftf) &&bool_decide(k=key) &&bool_decide(v=account) |_=>false end.
Local Definition Yfti:=Yfth(strlit "sender")(strlit "s").
Local Definition Yftj:=Yfth(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qeh.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name Yftf p&&negb(Yfti p||Yftj p).
Local Definition Yftk mark(p:prog 64):bool:=match p with Seq a b=>mark a&&negb(mark b)|_=>false end.
Local Example commit_origins_checked:YBi Yftg Ymx(fun f=>bool_decide(f=Yftf)) /\ excludes_site(Yiw Yftg Ymx)(fun _=>true)move=true/\ forallb(YaD other_commit transfer_callee)(functions guestAst)=true/\ excludes_site other_commit transfer_callee move=true/\ YBi Yfti(Yftk Yfti)Ymx/\ excludes_site(Yiw Yfti(Yftk Yfti))(fun _=>true)move=true/\ forallb(YaD(Yftk Yfti)transfer_callee)(functions guestAst)=true/\ scoped_slot(strlit "sender")(Yftk Yfti)transfer_callee move=true/\ YBi Yftj(Yftk Yftj)Ymx/\ excludes_site(Yiw Yftj(Yftk Yftj))(fun _=>true)move=true/\ forallb(YaD(Yftk Yftj)transfer_callee)(functions guestAst)=true/\ scoped_slot(strlit "recipient")(Yftk Yftj)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example commit_decl:FLOOKUP Yi Yftf=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].
Local Lemma Yftl key account site args:Yfth key account site=true ->YJ site Yftf args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold Yfth in Mark.
repeat match type of Mark with|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]end;try discriminate Mark.
cbn[YJ]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.
Local Lemma Yftm {F}(s:state 64 F)operand account key ls rt:code s=Yi ->Ya s operand key ->QJ.entry_call s Yftf[Var Local operand;Var Local account]commit ls rt ->Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as<-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Local Lemma Yftn {F}(en caller:state 64 F)mark site:YBi mark(Yftk mark)Ymx ->excludes_site(Yiw mark(Yftk mark))(fun _=>true)move=true ->mark move=false ->code en=Yi ->reached move en site caller ->mark site=true ->exists p,reached move en p caller/\Yftk mark p=true.
Proof.
intros(Decl&Parents)Root Off Code At Mark.
destruct(Ygm mark(Yftk mark)Ymx Decl Parents move en caller site Code Root Off At Mark)as(p&s&Visit&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yftk]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold Yftk;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Theorem YId {F}(en seen:state 64 F)sender recipient:code en=Yi ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->reached move en commit seen ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl&Parents) &Root&Only&InRoot&SenderOrigin&SenderRoot&StableSender&ScopedSender&RecipientOrigin&RecipientRoot&StableRecipient&ScopedRecipient).
destruct(Ygm Yftg Ymx(fun f=>bool_decide(f=Yftf))Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)as(site&caller&At&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name Yftf site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(YaR _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=Yi)by exact(YN _ _ Code _ _ At).
destruct(Yfti site)eqn:From.
- rewrite(Yftl _ _ _ _ From Call)in Entry.
left;refine(Yftm caller(strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(Yftn en caller Yfti site SenderOrigin SenderRoot eq_refl Code At From)as(p&P&Mark).
unfold Ya;rewrite(YbRJ(strlit "sender")(Yftk Yfti)transfer_callee StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:Yftj site=true)by(destruct(Yftj site);[reflexivity|discriminate Safe]).
rewrite(Yftl _ _ _ _ To Call)in Entry.
right;refine(Yftm caller(strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(Yftn en caller Yftj site RecipientOrigin RecipientRoot eq_refl Code At To)as(p&P&Mark).
unfold Ya;rewrite(YbRJ(strlit "recipient")(Yftk Yftj)transfer_callee StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End QbMu.
Module Q6h.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QDz QU QbMt QaE QQ Qba Qf2 Qac QdF Q2T Qaq QJ QbK QN Qc5 Qaz Qbz Qak QFq QbMu.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Example transfer_writers_checked:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeU(strlit "acct_copy")=true/\YeU(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yfto {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ynu tx sender ->Ynu tx recipient ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym2 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\Ynu tx address).
{ destruct(YId en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(Yftc z t bs pl rows n bo arr tx log builder msg fence first ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)as(New&NewIndexes&NewFloor&NewLinks&High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))High).
Qed.
Theorem Yftp {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ynu tx sender ->Ynu tx recipient ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(Yfto en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.
Theorem Yftq {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ynu tx sender ->Ynu tx recipient ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) -> (forall p args,YJ p(strlit "get_account")args ->YcR move_body en R p(strlit "get_account")args) ->reached move_body en site caller ->YQc site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(YdbM en caller site R Map Ready _(fun p Good=>Ydbt en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)_ At Mark).
- intros s t;exact(Yd0 s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcD s t(strlit "acct_copy")args body ls rt r(proj1 Ms) (proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
destruct(Yd0 s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)as(Layout&Indexes&Floor&Links).
exact(Yfte z t bs pl rows n bo arr tx log builder msg fence first ret Ms Layout Indexes Floor Links Run).
+apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcD s t(strlit "modify_state_commit")args body ls rt r(proj1 Ms) (proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(Yftp en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret Map(Yd0 s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Q6h.
Module QbMv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QajO QfV QaB QT QU QQ QaWh Qac Qab Qaj Qaf QJ Qbj QN Qa2a Qae Qby Qak QajP QaA Qad.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Y7f(strlit "r")) (Seq add_amount(Seq(YdbT(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yftr {F}(s t:state 64 F)(R:state 64 F->Prop)ret: (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->mapped s ->R s -> (forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) -> (forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YTq _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaG(Y7f(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbW before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaG add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Ydh copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YN _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Yt3 F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yj sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUD copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaG(YdbT(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YdbY sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yn;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(YdbU sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaG commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Yqg in Return;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yal updated _ _ _ _ _ _ _ _(YN _ _(proj1 Map)_ _ AtCommit) (proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End QbMv.
Module Q9Z.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbMv Q6h QaM Q2T Qaq QJ QN.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target YdbE[]move=Some receiver_balance_suffix/\ YdbE receiver_balance_suffix=true/\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
End Q9Z.
Module QbMw.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QeO QaD QZ QT QU QajL QUw QaL QQ QgY Qab Qaj QcF QaJ QOB QWB QbMk Qc5 Qau Qat QaT Qae Qa9 QdB Qkg Q4W Qa0 QcU.
Open Scope N_scope.
Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yfts {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygp s tx account_reads ->Y3C s tx.
Proof.
intros Tables(hp&row&Ptr&Field&Linked).
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first account_reads(Yo row)Tables read_row Field)as(h&actual&Heap&_&Address& (Slot&Width&_) &Ready&_).
assert(Eq:actual=row)by(exact(Yba s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.
Theorem Yftt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yan s tx 8(Yo row) ->YaT s hp row ->Yaw row=20 ->YO7 s hp row addr) ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Ymj s t 8 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yl en tx(record_offset account_reads)=Word(Yo row)).
{ change(Yl(Yj en)tx 8=Word(Yo row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Safe:YO7 en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(Ydax s en hp row addr Entry Resident). }
destruct(YftL en fin bs pl rows n bo arr tx log builder msg fence first hp account_reads row addr(n2w 1)ret TablesE read_row Field(YiZ s en hp row Entry Linked)PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yak t bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycu fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->Ygp t tx spec).
{ intros spec Member;exact(YBQ fin t tx spec(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(Yfts t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Ydar s t bs pl rows n bo arr tx log builder msg fence first account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(Yic en t tx OrderE);intros spec Member.
change(Yl(Yj t)tx(record_offset spec)=Yl en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End QbMw.
Module QbMx.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QaD Qbm QZ QlN QT QU Qrz Qaa QajL Qgo QbMw QaL QQ Qhl Qab Qaj QcF Qs2 Qbh QaJ QOB Qau Qc5 Qat QaT Qae Qa9 QdB QbE Qkg Qa0 Qfu QcU.
Open Scope N_scope.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp item spec peer:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yl s bs 72=Word(Yo item) ->Ybl s hp item ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yo peer) ->Ybl s hp peer ->Yau(YV peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Hp Fld BlockItem Member Slot TxItem.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block MemberBlock)as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybv s tx _ fresh spec Tx Member)as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yl s bs 72=Word(Yo selected))in Cell.
assert(First:selected=item).
{ apply(Yba s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Yba s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yo old)(map Yo fresh)Unique(Yo item) (in_map Yo old item Selected)ltac:(rewrite Equal;exact(in_map Yo fresh peer Kept))).
Qed.
Theorem Yftu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yan s bs 72(Yo row) ->YaT s hp row ->Yaw row=20 ->YO7 s hp row addr) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Yp7 s t bs(Yo row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yl en bs 72=Word(Yo row)).
{ change(Yl(Yj en)bs 72=Word(Yo row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaT en hp row)by(exact(YiZ s en hp row Entry Linked)).
assert(MemberBlock:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
assert(Safe:YO7 en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(Ydax s en hp row addr Entry Resident). }
destruct(YeWu en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaL row hp addr(n2w 1)value TablesE MemberBlock Field RowE PtrE Align Hi Safe Me T K V Body)as(stop&target&Next&Span&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yl fin tx off=Yl en tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->Ygp fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yn in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(YrR fin hp stop peer(proj1 Span)).
apply(Yfc en fin hp peer Row Domain Byte).
assert(Apart:Yau(YV peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(YcE en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ylk en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body b len a Low Len Top((proj1(YfV _ _))Apart b len Seg)Cell). }
assert(BlockF:YcB fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yl;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yd0 fin t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (conj TablesF(conj(conj(Yfts fin bs pl rows n bo arr tx log builder msg fence first TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF) (conj(Yic en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QbMx.
Module QbMy.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QaD QaB Qc7 Qas QT QU QbMx QbMw QaL QQ Qnz QO5 Qac Qab Qaj Qkt QJ QOB Qau Qc5 Qat Qae Qa9 QcU.
Open Scope N_scope.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation block_mark:= (Yh guestFn_record_pre_state_read).
Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R:= (fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Local Lemma Yftv(s t:state 64 F):Yj t=Yj s ->R s ->R t.
Proof.
intro Frame;exact(Yd0 s t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
Qed.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yn s hp ->Yan s tx 8(Yo row) ->YaT s hp row ->Yaw row=20 ->YO7 s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->Yn s hp ->Yan s bs 72(Yo row) ->YaT s hp row ->Yaw row=20 ->YO7 s hp row addr.
Hypothesis Owned:forall(s:state 64 F),R s ->forall a,tracked a ->exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\YD b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Local Lemma Yftw(s t:state 64 F):R s ->(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a) ->forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b&len&Region&Cell).
exact(Frame b len a Region Cell).
Qed.
Local Lemma Yftx(s t:state 64 F):Yj t=Yj s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.
Local Lemma Yfty s t ret:reached root start block_lookup_tail s ->R s ->Ya s(strlit "addr")addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(YqK root start s t addr ret At(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark&marked&before&last&value&AtMark&Entry&Key&Write&ReadEntry&_&AtRead&Read&Exit)].
- exact(conj(Yftv s t Same Live)(Yftx s t Same)).
- pose proof(Yftv s mark Entry Live)as Rm.
destruct(Yftu mark marked bs pl rows n bo arr tx log builder msg fence first addr value(path_mapped _ _ _ _ Map AtMark)Rm Key(fun hp row=>BlockKey mark hp row AtMark Rm)Write)as(Updated&KeepMark).
destruct(Witness before last ret AtRead(Yftv marked before ReadEntry Updated)Read)as(Rlast&KeepRead).
split;[exact(Yftv last t Exit Rlast)|].
intros a Track.
rewrite(Yftx last t Exit a Track), (KeepRead a Track), (Yftx marked before ReadEntry a Track), (Yftw mark marked Rm KeepMark a Track).
exact(Yftx s mark Entry a Track).
Qed.
Theorem Yftz s t ret:reached root start optional s ->R s ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(YaG(Yep 8 "addr") (Yoe optional)s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yftt s u bs pl rows n bo arr tx log builder msg fence first addr Ms Live Ptr(fun hp row=>TxKey s hp row Live)Mark)as(Ru&KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u addr Ptr Mark)as Au.
destruct(YzX _ _ u t addr ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- split;[exact(Yftv u t Same Ru)|].
intros a Track;rewrite(Yftx u t Same a Track).
exact(Yftw s u Live KeepFirst a Track).
- pose proof(Yftv u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(Yj mark));rewrite Entry;exact Mu. }
destruct(Yftt mark marked bs pl rows n bo arr tx log builder msg fence first addr Mm Rm AddrM(fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked&KeepSecond).
destruct(Yfty marked last value AtBlock Rmarked(YFZ mark marked addr AddrM MarkM)Read)as(Rlast&KeepRead).
split;[exact(Yftv last t Exit Rlast)|].
intros a Track;rewrite(Yftx last t Exit a Track), (KeepRead a Track), (Yftw mark marked Rm KeepSecond a Track), (Yftx u mark Entry a Track).
exact(Yftw s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.
Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R:= (fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yn s hp ->Yan s tx 8(Yo row) ->YaT s hp row ->Yaw row=20 ->YO7 s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->Yn s hp ->Yan s bs 72(Yo row) ->YaT s hp row ->Yaw row=20 ->YO7 s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.
Theorem Yfu0 s t ret:reached root start optional s ->R s ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(Yftz root start bs pl rows n bo arr tx log builder msg fence first addr(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a[].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a[]].
Qed.
End OptionalAccount.
End QbMy.
Module QmG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qc7 Qbm QZ QT QDz QU Qan Qah QbMy QS3 QaL QQ QbF Qac Qai QbO QcF QJ QY QaJ QOB QQ6 Qau Qc5 Qat QG QaT Qae Qa9 QbE QcU Qad.
Open Scope N_scope.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Definition Ycv(bs addr:word 64):=w2n addr+27<=w2n bs+80 \/(w2n Yy<=w2n addr/\w2n addr+20<=dimword 64).
Local Lemma block_read_table_after_record {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp row:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yan s bs 72(Yo row) ->YaT s hp row ->w2n bs+80<=w2n(Yo row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)Heap Slot Linked.
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Member)as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Yba s hp hp chosen row Ready(proj1 Linked));change(Yl s bs 72=Word(Yo chosen))in Cell;pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Head:YV row(Yo row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YU in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.
Theorem Yfu1 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start optional s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Ycv bs addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(TxRange:Ynu tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(Yfu0 optional s bs pl rows n bo arr tx log builder msg fence first addr Ms _ _ _ s t ret(reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32) (Yo row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(Ydbw input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
Import QaL QOB Qau.
Theorem Yfu2 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start optional s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr -> (forall u hp row,R u ->Yn u hp ->Yan u tx 8(Yo row) ->YaT u hp row ->Yaw row=20 ->YO7 u hp row addr) -> (forall u hp row,reached optional s(Yh guestFn_record_pre_state_read)u ->R u ->Yn u hp ->Yan u bs 72(Yo row) ->YaT u hp row ->Yaw row=20 ->YO7 u hp row addr) ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YD msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(Yftz optional s bs pl rows n bo arr tx log builder msg fence first addr(YD msg 176)Ms TxKey BlockKey _ _ s t ret(reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold YD in*;lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(Ydbv input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End QmG.
Module QbMz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QNL Qav QcT Qbs QbN Qeh Qab Qaf Qaq QJ Qdk QN Qak.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation account:= (Yh guestFn_get_account).
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").
Local Definition read_site f b key(p:prog 64):bool:=match p with DecCall x One n[Var Local k]_=>bool_decide(x=b) &&bool_decide(n=f) &&bool_decide(k=key) |_=>false end.
Local Definition sender_site:=read_site get(strlit "s") (strlit "sender").
Local Definition recipient_site:=read_site get(strlit "r") (strlit "recipient").
Local Definition Yfu3(p:prog 64):bool:=read_site get_optional(strlit "a") (strlit "addr")p&&match p with DecCall _ _ _ _(Seq(If _ call _) (panLang.Return _)) =>invokes_name(strlit "acct_empty")call|_=>false end.
Local Definition Yfu4(p:prog 64):bool:=match p with Seq(panLang.Call _ f[panLang.Load One(Op asm.Add[Var Global x;Const off]);Var Local k;Const one]) (DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global y;Const next]);_]_) =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(y=strlit "ts") &&bool_decide(next=n2w 16) &&bool_decide(x=strlit "ts") &&bool_decide(off=n2w 8) &&bool_decide(k=strlit "addr") &&bool_decide(one=n2w 1) |_=>false end.
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qeh.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition Yfu5 p:= (invokes_name get_optional p&&negb(Yfu3 p)) || (invokes_name get p&&negb(sender_site p||recipient_site p)).
Local Definition sender_tail:=match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Local Example read_origins_checked:YBi Yfu4 Ymx(fun f=>bool_decide(f=get_optional)) /\ YBi Yfu3 Ymx(fun f=>bool_decide(f=get)) /\ excludes_site(Yiw Yfu4 Ymx)(fun _=>true)move=true/\ excludes_site(Yiw Yfu3 Ymx)(fun _=>true)move=true/\ forallb(YaD Yfu5 transfer_callee)(functions guestAst)=true/\ excludes_site Yfu5 transfer_callee move=true/\ forallb(YaD sender_site transfer_callee)(functions guestAst)=true/\ excludes_site sender_site transfer_callee sender_tail=true/\ transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].
Local Lemma Yfu6 f site args:YJ site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[YJ];try contradiction;intros[->_];apply bool_decide_spec;reflexivity.
Qed.
Local Lemma Yfu7 f b key p args:read_site f b key p=true ->YJ p f args ->exists tail,p=DecCall b One f[Var Local key]tail/\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[read_site YJ];intros Pass[-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.
Local Lemma Yfu8 {F}(en caller:state 64 F)site:code en=Yi ->reached move en site caller ->sender_site site=true ->site=move/\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_&_&_&_&_&_&Closed&Tail&Get).
destruct(Ya3 _ _ _ _ Visit)as[(-> & ->)|(? & ? &Step&Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:QJ.entry_call en get _ _ _ _|-_=>pose proof(YeI _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe end.
pose proof(YaR _ _ Closed _ _ _ _(YfE _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(YaR _ _ Closed _ _ _ _(YfE _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.
Theorem Yfu9 {F}(en on:state 64 F)p:code en=Yi ->reached move en p on ->Yfu3 p=true ->exists site caller args ls rt,reached move en site caller/\YJ site get args/\ QJ.entry_call caller get args account ls rt/\p=account/\on=set_locals ls(dec_clock caller) /\ ((caller=en/\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_& (DeclGet&ParentsGet) &_&RootGet&NoBad&NoRootBad&_).
destruct(Ygm Yfu3 Ymx(fun f=>bool_decide(f=get))DeclGet ParentsGet move en on p Code RootGet eq_refl AtOp Wrapper)as(site&caller&AtRead&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&E&Lookup&Tick).
pose proof(Yal caller _ _ _ _ _ _ _ _(YN _ _ Code _ _ AtRead)Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(YaR _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold Yfu5 in Safe;rewrite(Yfu6 _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(Yfu8 en caller site Code AtRead Sender)as(_& ->).
destruct(Yfu7 _ _ _ _ _ Sender Call)as(_&_& ->);left;auto.
- assert(Recipient:recipient_site site=true)by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(Yfu7 _ _ _ _ _ Recipient Call).
Qed.
Theorem YfuA {F}(en seen:state 64 F):code en=Yi ->reached move en optional seen ->exists site caller args ls rt op_ls op_rt,reached move en site caller/\ YJ site get args/\ QJ.entry_call caller get args account ls rt/\ QJ.entry_call(set_locals ls(dec_clock caller))get_optional[Var Local(strlit "addr")]optional op_ls op_rt/\ seen=set_locals op_ls(dec_clock(set_locals ls(dec_clock caller))) /\ ((caller=en/\ args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\ args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp&ParentsOp) & (DeclGet&ParentsGet) &RootOp&RootGet&NoBad&NoRootBad&_).
destruct(Ygm Yfu4 Ymx(fun f=>bool_decide(f=get_optional))DeclOp ParentsOp move en seen optional Code RootOp eq_refl Visit eq_refl)as(p&on&AtOp&_& [Off|(f&xs&ols&ort&Name&CallOp&EnterOp& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(YaR _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold Yfu5 in Form;rewrite(Yfu6 _ _ _ CallOp)in Form.
assert(Wrapper:Yfu3 p=true).
{ destruct(Yfu3 p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:read_site get_optional(strlit "a")(strlit "addr")p=true).
{ unfold Yfu3 in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(Yfu7 _ _ _ _ _ Mark CallOp)as(_&_&Args);exact Args.
}
subst xs.
destruct(Yfu9 en on p Code AtOp Wrapper)as(site&caller&args&ls&rt&AtRead&Call&Entry& -> & -> &Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End QbMz.
Module QbN0.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qf2 QJ QN.
Open Scope N_scope.
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Example copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\ YeU(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbN0.
Module QbN1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QTX QT QU Qav Qeh QJ Q2T QN Qa9u QajR.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation account_body:= (Yh guestFn_get_account).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Definition YfuB:=Eval vm_compute in call_closure 5000[](Qeh.callees move_body).
Local Definition YfuC f:=existsb(fun k=>bool_decide(k=f))YfuB.
Local Example recipient_binding_checked:forallb(YaD YdbE YfuC)(functions guestAst)=true/\ scoped_slot(strlit "recipient")YdbE YfuC move_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfuD {F}(en caller:state 64 F)site key:code en=Yi ->reached move_body en site caller ->YdbE site=true ->Ya en(strlit "recipient")key ->Ya caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold Ya.
rewrite(YbRJ(strlit "recipient")YdbE YfuC(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.
Local Opaque evaluate.
End QbN1.
Module Q1B.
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
Import QT QU Qnz Qab Qaf QJ QgY QRI QUw QaJ QN QbMz QbN1.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation account:= (Yh guestFn_get_account).
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").
Local Example read_declarations:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\ FLOOKUP Yi get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YfuE {F}(s:state 64 F)f body read_key key ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body,One)) ->Ya s read_key key ->QJ.entry_call s f[Var Local read_key]body ls rt ->Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem YfuF {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:let R:=fun s=>Yak s bs pl rows n bo arr tx log builder msg fence first in code en=Yi ->reached move en optional seen ->Ya en(strlit "sender")sender ->R en ->account_key_phase true en tx sender -> (forall caller tail,reached move en(DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->exists key,Ya caller(strlit "recipient")key/\R caller/\account_key_phase true caller tx key) ->exists key,R seen/\account_key_phase true seen tx key/\Ya seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(YfuA en seen Code Visit)as(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yi)by exact(YN _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
set(s:=set_locals op_ls(dec_clock a))in*.
assert(Same:Yj s=Yj caller)by reflexivity.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->QJ.entry_call caller get[Var Local operand]account ls rt ->R caller ->account_key_phase true caller tx key ->R s/\account_key_phase true s tx key/\Ya s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(Ycu caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+destruct Phase as[(Linked&Lo&Hi)|Heap].
*left;exact(conj(Y6S caller s tx Same Linked)(conj Lo Hi)).
*right;exact(YJS true caller s tx key Same Heap).
+exact(YfuE a get_optional optional(strlit "addr")key op_ls op_rt Ca(proj2 read_declarations) (YfuE caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- exists sender;exact(Handoff(strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key&Addr&Tables&Phase).
exists key;exact(Handoff(strlit "recipient")key Addr Entry Tables Phase).
Qed.
Theorem YLI {F}(en seen:state 64 F)sender recipient:code en=Yi ->reached move en account seen ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(Yfu9 en seen account Code Visit eq_refl)as(site&caller&args&ls&rt&At&Here&Enter&_& -> &Role).
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(YfuE en get account(strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(YfuE caller get account(strlit "recipient")recipient ls rt(YN _ _ Code _ _ At)(proj1 read_declarations) (YfuD en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.
Theorem YfuG {F}(en seen:state 64 F)sender recipient:code en=Yi ->reached move en optional seen ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YfuA en seen Code Visit)as(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yi)by exact(YN _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->QJ.entry_call caller get[Var Local operand]account ls rt ->Ya(set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(YfuE a get_optional optional(strlit "addr")key op_ls op_rt Ca(proj2 read_declarations) (YfuE caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(Handoff(strlit "sender")sender Sender Entry).
- right;apply(Handoff(strlit "recipient")recipient);[|exact Entry].
exact(YfuD en caller _ recipient Code At eq_refl Recipient).
Qed.
End Q1B.
Module QbN2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QTX QT QDz QU Qan Qah Q6h Q9Z QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Q2T Qaf Qaq QJ QbK QY QN Qc5 QG Qaz Qbz Qak Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate.
Theorem YfuH input ctxt initial k en fin outcome lower site args bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs sender ->Ycv bs recipient ->YJ site get args ->YcR move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(YcD s t get args body ls rt r Code(proj2 get_declaration)Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(Yf4T input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first D Root Entered(Yd0 s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Sponge _ Run).
intros u v value Visit Ready Read.
destruct(YfuG en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(Yfu1 input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg fence first sender D(reached_trans _ _ _ _ _ _ Root Visit)Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Visit Whole Read))Ready Sponge From SenderRange Read).
- exact(Yfu1 input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg fence first recipient D(reached_trans _ _ _ _ _ _ Root Visit)Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Visit Whole Read))Ready Sponge To RecipientRange Read).
Qed.
Theorem YfuI input ctxt initial k en fin outcome lower site caller bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs sender ->Ycv bs recipient ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached move en site caller ->YQc site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ intros addr[Older|High];[left;lia|right;exact High]. }
exact(Yftq en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient(path_mapped _ _ _ _ Map Root)Live Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap(fun p args Here=>YfuH input ctxt initial k en fin outcome lower p args bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End QbN2.
Module QbN3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Qan Qah Q9Z QmG QaE QQ QbF Qba Qai Qaf QJ QN Qc5 QG Qaz Qbz Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import QbN2 Qnz QajJ Qxy QaT Qa9 QbN1 QaJ Qat.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Lemma YfuJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ycv bs addr ->account_key_phase true s tx addr.
Proof.
intros(Layout& (Read&_) &Floor&Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
destruct Read as(hp&row&H&Slot&Ready&Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold Ydam,Ydal,YdBc;left;rewrite Width.
pose proof(Floor(Build_record_table 8 20 24 32)(Yo row) (or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem YfuK input ctxt initial k en fin outcome lower seen bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs sender ->Ycv bs recipient ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached move en(Yh guestFn_get_account_optional)seen ->exists addr,Yak seen bs pl rows n bo arr tx log builder msg fence first/\ account_key_phase true seen tx addr/\Ya seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Root)as Code.
apply(YfuF en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender(proj1 Live)(YfuJ en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(YfuD en caller _ recipient Code At eq_refl Recipient)|].
pose proof(YfuI input ctxt initial k en fin outcome lower _ caller bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(YfuJ caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End QbN3.
Module QbN4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagp QT QbMv Q6h QaM QQ Qac QdF Qaj Q2T Qaq QJ QbK QY QN Qak.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target YdbE[]move=Some receiver_balance_suffix/\ YdbE receiver_balance_suffix=true/\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeU(strlit "acct_copy")=true/\YeU(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qji Qab.
Local Opaque Yi.
Theorem YfuL {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) -> (forall p args,YJ p getter args ->YcR move en R p getter args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(Yhh _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(YdbM en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydbq en pre R M Init Same Read At)as Before.
destruct(Ydbr en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yftd u y h v Mx Ptr Al Max Body)as Frame.
destruct(Y9k u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Yftr s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(reached_trans _ _ _ _ _ _ Found At)). }
destruct(Ykq _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbN4.
Module QbN5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QDz QU Qan Qah Q6h Q9Z QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Qaf QJ QN Qc5 QG Qaz Qbz Qak Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import QbN2 QbN3 QbN4 Qtt QcK Qnz QbLB QbF Qab.
Import Parameters.
Theorem YfuM input ctxt initial k en fin value lower a bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs sender ->Ycv bs recipient ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->scratchStart<=w2n a ->YWj move en a ->R fin/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ memory x a=memory en a).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfuL en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow;split.
+exact(YfuH input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
assert(Optional:Yfp1 move en a).
{ intros u last rv Seen Read.
destruct(YfuK input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)as(key&Ready&Phase&Addr).
exact(Yf4C move en u last key rv a bs pl rows n bo arr tx log builder msg fence first M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(Yfp2 input ctxt initial k move en(set_locals ls(dec_clock x))y v a D Root Optional(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)High Run)Word).
- intros u last rv Seen(Ready&Word)Run.
destruct(Yfto en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End QbN5.
Module QyB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QT QU QQ Qac QdI Q44 Qaj Qaq QJ QN.
Local Lemma YfuN {F}(s:state 64 F)msg offset value:Ya s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->Yl s msg offset=panSem.Word value ->eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(Ybj _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold Yl in Cell;rewrite Cell;reflexivity.
Qed.
Local Example prologue_move_decl:exists amount,FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)], (Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem YXB {F}(en caller:state 64 F)site args body ls rt ev msg from dst:mapped en ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 16)%w ->Yl en msg 16=panSem.Word from ->memaddrs en(msg+n2w 32)%w ->Yl en msg 32=panSem.Word dst ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->let entry:=set_locals ls(dec_clock caller)in body=Yh guestFn_move_ether/\Yx entry=Yx en/\ Ya entry(strlit "sender")from/\Ya entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(Ydb4 en caller site args(proj1 Map)At Called)as Same.
pose proof(Ydb7 en caller site args(proj1 Map)At Called)as ->.
assert(Loc:Ya caller(strlit "msg")msg).
{ exact(YdbC en caller site _ msg(proj1 Map)At Called(Y0w _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(YfuN _ msg 16);[exact Loc|now rewrite Dom|unfold Yl;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(YfuN _ msg 32);[exact Loc|now rewrite Dom|unfold Yl;now rewrite Mem]. }
destruct Enter as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite A,B in Args.
destruct(eval caller(Var Local(strlit "v")))as[value|]in Args;[injection Args as<-|discriminate].
destruct prologue_move_decl as(amount&Decl).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end.
2:discriminate Lookup.
injection Lookup as<- <- _.
split;[reflexivity|split;[exact Same|]].
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End QyB.
Module Qy5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc7 QT QcS QiZ Qlc QQ QdI Qaf QJ QG.
Open Scope N_scope.
Import QarD.
Import Qaw QaEk Qah Qyy Qai Q7q QY.
Theorem YfuO input ctxt initial k en s t value a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start prologue en ->reached prologue en after_block_read s ->scratchStart<=w2n a ->YeK(w2n a)(globals en) ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(YN _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(Ydyu en s(w2n a)Code Order Read)as(fp&sp&Fp&Sp&Range).
destruct(Ydyv start s Map Base Visit)as(hp&Heap&_&Fit&_).
destruct nibble_global_sources as(Only&Observe&Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybok YRY 64 Small eq_refl _ _ D)as Init.
destruct(Yboj YRY 64 Small Only Observe Callees start Map Base Init after_block_read s Visit)as(buf&Buf&End).
exact(Ydyt input ctxt initial k s t value buf a hp sp lower D Visit Above Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End Qy5.
Module QbN6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaD Qbf QZ QT QUm Qb0t Qav Qeu Qaa QQ Qeh Qbe Qf2 Qac QdF Qab Qaj Qaf Qaq Qaci QJ Qs2 QaJ QWB QN Qau Qat Qaz Qbz QaT Qae Qak Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem YfuP {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret off:mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->off+8<=72 ->Yl t tx off=Yl s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Hi0&Bs&Tx&Fence&Msg&First&Block&Ts&_&_&_&_&_&Bounds).
destruct(Y2V en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low&Width&End).
subst tab;unfold Yl.
apply(Ylk s t hp row key(n2w 1)ret Ready Hp Hi(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(YfV _ _)Apart tx 72 Own).
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaD Yebb in_clear)(functions guestAst)=true/\ reached_prefix_check Yebb in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\ YeU(strlit "htab_set")=true/\YeU(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Theorem YfuQ {F}(en s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n(YE bs)+64<=w2n tx -> (forall z,reached clear_storage en table_set z ->Yak z bs pl rows n bo arr tx log builder msg fence first) -> (forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) ->reached clear_storage en journal_del s ->Yl s tx 32=Yl en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp&xs&ys&zs&Ptr&Align&Hi&Bs&Tx&Fence&Msg&First&_).
pose proof(w2n_lt hp);lia. }
destruct(Yebg en s(proj1 Map)Visit)as(site&caller&At&Mark&Entry).
set(P:=fun z:state 64 F=>Yl z tx 32=Yl en tx 32).
assert(Same:forall u v,Yx v=Yx u ->P u ->P v).
{ intros u v Data Old;unfold P,Yl in*;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed&Check).
assert(Before:P caller).
{ refine(reached_prefix_sound Yebb in_clear clear_prefix_leaf clear_prefix_call clear_storage en P Same _ _ Closed clear_storage Check en site caller(proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(YdJ _(@Yb3 F 10)p Good u v out(YN _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YN _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in*.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs&Args&Lookup&Tick).
destruct clear_prefix_decls as(SetDecl&KeyDecl&SetQuiet&KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+rewrite Code in Lookup;refine(Same u v _ Live).
exact(@Yb3 F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcD u v(strlit "htab_set")args body ls rt out Code SetQuiet Call Run Flow)as(ret& ->).
pose proof(Yal u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(YfuP en z v bs pl rows n bo arr tx log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcD u v(strlit "sk_make")args body ls rt out Code KeyQuiet Call Run Flow)as(ret& ->).
pose proof(Yal u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(YjU z v(YE bs)ret Code(Key z AtBody)ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
unfold P,Yl;rewrite Words.
*exact Live.
*right;rewrite Yq by lia;lia. }
change(Yl(Yj s)tx 32=Yl en tx 32);rewrite Entry;exact Before.
Qed.
End QbN6.
Module QbN7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfc QJ Qab Qbf Qaf QN QT.
Open Scope N_scope.
Local Definition set_body:=Yh guestFn_set_account.
Local Definition delete_storage_body:=Yh guestFn_destroy_storage.
Local Definition destroy_body:=Yh guestFn_destroy_account.
Local Definition commit_body:=Yh guestFn_modify_state_commit.
Local Definition account_writes f:bool:=bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.
Local Example commit_control_checked:checked_frame_control(fun _=>false)account_writes destroy_body=true/\ checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_leaf_declarations:FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\ FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Definition YfuR {F} root(start:state 64 F)a:Prop:=forall body s t value, (body=set_body \/body=delete_storage_body) ->reached root start body s ->evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem YfuS {F} root(start s t:state 64 F)a ret:code start=Yi ->YfuR root start a ->reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl&StorageDecl&DestroyDecl).
assert(Leaf:Yyp root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup; [rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup|injection Lookup as<- _ _|discriminate Lookup];unfold P in*;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _(or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _(or_intror eq_refl)At Eval);exact Before. }
assert(Commit:Yyp root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YNH root start P Code(fun _=>false)account_writes Leaf ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)u v _ At Eval Logic.I Before).
- pose proof(YN _ _ Code _ _ At)as Cu.
pose proof(Yb3 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in*;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(YNH root start P Code(fun _=>false)commit_calls Commit ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)s t _ Visit Run Logic.I eq_refl).
Qed.
Import SourceSemantics Parameters.
Local Transparent Yi.
End QbN7.
Module QbN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbf QT QbLy QbMe QbN6 Qeu QaE QQ Qbe Qac Qab Qaf QJ Qfc QaJ QY QN Qaz Qbz QbN7 Qad.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation set_account:= (Yh guestFn_set_account).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Definition YfuT {F}(s:state 64 F)log:Prop:=FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
Definition YfuU {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=R s/\(forall z,reached clear_storage s table_set z ->R z) /\ (forall z,reached clear_storage s Yu9 z ->FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) /\ (forall z,reached clear_storage s journal_del z ->R z/\YfuT z log).
Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition YfuV f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||YfuV f.
Local Example commit_high_control:checked_frame_control(fun _=>false)clear_callee clear_storage=true/\ checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_high_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu9,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\ FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem YfuW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:let R:=fun state=>Yak state bs pl rows n bo arr tx log builder msg fence first in mapped s ->YfuU s R bs log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n tx ->scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map(Layout&Marks&Key&Deletes)Before After Buffer High Run.
pose proof Layout as(hp&xs&ys&zs&H&Al&Hi&Bs&Tx&Fence&Msg&First&_&Ts&_).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl&KeyDecl&DeleteDecl&_).
assert(Callees:Yyp clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
pose proof(@Yb3 F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(Yft3 s u v bs pl rows n bo arr tx log builder msg fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(YjU u v(YE bs)value Code(Key u Visit)ltac:(pose proof(w2n_lt hp);lia)Eval)as(_&Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with(w2n Yy)in High;lia].
- unfold YfuV in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables&Log&Cap).
pose proof(YfuQ s u bs pl rows n bo arr tx log builder msg fence first Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(Yft4 s u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(YNH clear_storage s P(proj1 Map)(fun _=>false)clear_callee Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)s t _(reached_root _ _)Run Logic.I eq_refl).
Qed.
Definition YfuX {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:= (forall u,reached commit en journal_set u ->R u/\YfuT u log) /\ (forall u,reached commit en clear_storage u ->YfuU u R bs log).
Theorem YfuY {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:let R:=fun state=>Yak state bs pl rows n bo arr tx log builder msg fence first in mapped en ->YfuX en R bs log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n tx ->scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros R Map(Journal&Clear)Before After Buffer High Run.
refine(YfuS commit en en t a ret(proj1 Map)_(reached_root _ _)Run).
intros body u v value[->| ->]Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:Yyp set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables&Log&Cap).
change(memory z a=memory u a).
rewrite(Yfr5 en s z bs pl rows n bo arr tx log builder msg fence first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(YNH set_account u P(YN _ _(proj1 Map)_ _ Visit) (fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)u v _(reached_root _ _)Eval Logic.I eq_refl).
- exact(YfuW u v bs pl rows n bo arr tx log builder msg fence first value a(path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End QbN8.
Module Qdm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QcS QU Qah QbN8 QaE QQ QbF QbBJ Qnz Qac Qai QjF QdI Qy5 Qaf Qaq QJ QaJ Qaz QY QN QG Qak QbLB.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Definition YfuZ {F}(en:state 64 F):Prop:= (forall s t value,reached move_body en commit s ->evaluate(commit,s)=(Some(panSem.Return value),t) ->exists bs pl rows n bo arr tx log builder msg fence first,YfuX s(fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first)bs log/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n(YE bs)+64<=w2n tx) /\ (forall s t value,reached move_body en optional_body s ->evaluate(optional_body,s)=(Some(panSem.Return value),t) ->exists key bs pl rows n bo arr tx log builder msg fence first,Yak s bs pl rows n bo arr tx log builder msg fence first/\ account_key_phase true s tx key/\Ya s(strlit "addr")key).
Definition Yfua {F}(en:state 64 F):Prop:=forall move,reached prologue en move_body move ->YfuZ move.
Local Example prologue_move_decl:exists amount,FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem Yfub input ctxt initial k en r fin a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->scratchStart<=w2n a ->YeK(w2n a)(globals en) ->Yfua en ->YfBM start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(YN _ _(proj1 Map)_ _ Pro)as Code.
destruct prologue_move_decl as(amount&Decl).
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _(YN _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in*.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit&Optional).
assert(Witness:YWj move_body move a).
{ intros u v value Visit Run.
pose proof(reached_trans _ _ _ _ _ _ Within Visit)as Actual.
pose proof(Ya7 _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(YfuO input ctxt initial k en u v value a lower D Earlier Saved ltac:(lia)Pro Actual Above Order Run). }
intros fn u v value[->| ->]Visit Run.
- refine(Yfp2 input ctxt initial k move_body move u v value a D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)as(key&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Tables&Phase&Addr).
exact(Yf4C move_body move entry last key result a bs pl rows n bo arr tx log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Layout&Before&After&Buffer).
exact(YfuY u v bs pl rows n bo arr tx log builder msg fence first value a(path_mapped _ _ _ _ Mm Visit)Layout Before After Buffer Above Run).
Qed.
End Qdm.
Module Q90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qav Qam QcO Qbs Qeh QjF QdI Qaq QJ QbG QN.
Open Scope N_scope.
Local Definition move_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qeh.callees Yly).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_move_away_from_transfer_branch:forallb(YaD move_site dispatch_name)(functions guestAst)=true/\ excludes_site move_site dispatch_name Yly=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Ywq with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:Ywq=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:memaddrs en(msg+n2w 136)%w ->Yl en msg 136=Word(n2w 0) ->eval(YFh en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YFh en msg).
pose proof(Ybj s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YOd s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0)) |_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem Yfuc {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->Yl en msg 136=Word(n2w 0) ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaR move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya3 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(Y0w en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybc _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YFh en msg)in*.
destruct(Ya3 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya3 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;rewrite Off in Tested;injection Tested as<- end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaR move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaR move_site dispatch_name Closed Yly at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Q90.
Module QbN9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiK Qil QHK Q0u QyN Qap QJ QN QT.
Open Scope N_scope.
Local Example Yfud:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)).
Proof. vm_compute;reflexivity. Qed.
End QbN9.
Module Q3W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qap Qna QJ Qab.
Open Scope N_scope.
Import Qil QiK.
Import QmD QjF QcS.
Definition Yfue {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->YeK(w2n a)(globals en) ->YxS en a.
End Q3W.
Module Qls.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Q9Z QQ QbF Qac Qaq QJ QN QG Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import QbN5 QZ Qap Qbr QaG QdI QjF QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QT1 Q44.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdbC en caller site args msg(proj1 M)At Here(Y0w en ev msg E(Ycr en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydb7 en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(Ydp6 caller _ _ from(Ybj _ _ _ _ Msg)A) |exact(Ydp6 caller _ _ to(Ybj _ _ _ _ Msg)B)].
Qed.
Import Q17.
End Qls.
Module QbNA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QT Qc5.
Open Scope N_scope.
Local Opaque evaluate.
Import QJ QT Qc5 QbMc QbJO QyN QaT.
Definition Yfuf {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,Ybu en bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End QbNA.
Module QbNB.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJO QbJ5 QyN QcK Qq3 SiteEm SiteTracker Qca QJ QT QnC.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJQ.
Import QbMc QbJ2 QnC.
Definition Yfug(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24) |_=>false end|_=>false end.
Example destruction_mark_scope:forallb(fun p=>negb(Yfug p))(subs YcL)=true/\ forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(Yfug p))(subs(bodyof g)))YSi=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbNB.
Module QbNC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qsi Qcd Qa6 Qbd QaW Qdf Qag QG Qaf QJ QT QN QY Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate.
Import QyN QBo.
Example delegation_requires_initialized_tables:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR YcL=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfuh input ctxt s0 k en p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->reached YcL en p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q&st&Q&At&Path).
pose proof(Yc7 Yeg _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(YyF input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log&Lo&Hi&_).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YN _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QbNC.
Module QbND.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qe0 Qac Qbf QJ QN QT SiteTracker QsI QQJ QQ Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import Qr8 QbLm Qat QpZ QbJ2 Qaq QaR Qpl Qae QnC Qa0 QbE Qaa Qau QZ QaL Qac QaT Qby Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yfui {F}(s u:state 64 F)q args buf bs tx msg fence first owns bytes b ls rt:mapped s ->Y7 s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->lreach getcode s q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YGP(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(YfqU s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> &K&G&D&B&Write).
destruct Here as(_& <-).
destruct Tables as(hp&os&fs&ws&H&Al&Cap&_&Room&_&_&_&_&Ts&_&Tx&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec Tx I)as(pre&target&post&Where& (Slot&_)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base&Width&Wide&Live) &Away).
assert(SlotU:Yan u tx 40(Yo target)).
{ destruct Slot as(Dom&Cell);split;[now rewrite D|]. unfold Yl;rewrite Write;[exact Cell|right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
destruct(YdG u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YcQV(strlit "ts")40) (proj1 Mu)Enter Yfhs eq_refl eq_refl)as(tab&_&Rd&Tab).
rewrite(YZf u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as<-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yn u hp);unfold Yn;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold YD in Cell;unfold YU in Away;lia.
Qed.
End QbND.
Module QbNE.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QQ QT Qaq Qaz Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import QyN.
Import QbNC QbLr QbND Qac QnC Qam QaR SiteTracker.
Definition Yfuj {F}(en:state 64 F):=forall u,reached YcL en(Yh guestFn_get_code)u ->exists bs tx msg fence first owns bytes,Y7 u bs tx msg fence first owns/\ owns(YE bs)bytes/\52<=bytes.
Theorem Yfuk input ctxt s0 k en site s key value b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->Yfuj en ->reached YcL en site s ->YJ site(strlit "htab_set")[Ybc(strlit "ts")40;key;value] ->QJ.entry_call s(strlit "htab_set")[Ybc(strlit "ts")40;key;value]b ls rt ->exists hp row,YGP(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:Yfqc site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yfqd Yfqc en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)as(u&Prior&Path).
destruct(Rows u Prior)as(bs&tx&msg&fence&first&owns&len&Tables&O&Fit).
pose proof Tables as(hp&os&fs&ws&_&_&_&Pos&_&_&_&_&Bs&Ts&_).
destruct(Yfuh input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk&End).
exact(Yfui u s site _(YE bs)bs tx msg fence first owns len b ls rt(path_mapped _ _ _ _ Me Prior)Tables O Fit Sk ltac:(lia)Path Here Enter).
Qed.
End QbNE.
Module QbNF.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbMX QbKA QbJY Qam QbNA QbMc QbJV QbJQ QbJ5 QbJ7 QyN QbJD QJ Qaq QG QaR QaE QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QbNE.
Definition Yful {F}(en:state 64 F)(needs_row:exp 64->Prop):=forall site s x key value b ls rt,reached YcL en site s ->YJ site(strlit "htab_set")[x;key;value] ->YfjB site=false ->Yfi5 site=false ->YfiF site=false ->QJ.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->YfjY site=false ->x<>Ybc(strlit "ts")24 ->x<>Ybc(strlit "ev")168 ->needs_row x ->YfjT s(set_locals ls(dec_clock s))x.
Definition Yfum {F}(en:state 64 F):= (forall u,reached YcL en(YN0 false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall writer,reached YcL en(Yh guestFn_destroy_storage)writer ->Yfuf writer) /\ Yflg en/\YfsI en/\ (Yful en(fun _=>True) \/Yfuj en/\Yful en(fun x=>x<>Ybc(strlit "ts")40)).
Import SourceSemantics Parameters.
End QbNF.
Module QbNG.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qam QbMc QbJQ QyN QJ QaR QT QN.
Open Scope N_scope.
Local Opaque evaluate.
Import QbLk QbNF QbJS Qzh SiteTracker Qca.
Definition Yfun {F}(en:state 64 F):=forall g u,In g YfqL ->reached YcL en(bodyof g)u ->exists bs tx msg fence first owns,Y7 u bs tx msg fence first owns.
Theorem Yfuo {F}(en:state 64 F):code en=Yi ->Yfun en ->Yful en(fun x=>x<>Ybc(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(YfjL en s site _ C V Here Fw S R)as(y&k&v& [= <- <- <-] &Cases).
assert(Handles:x=Ybc(strlit "bs")72 \/x=Ybc(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(YfqO en s site C V Mark)as(g&Member&At).
destruct(Rows g s Member At)as(bs&tx&msg&fence&first&owns&Tables).
pose proof Tables as(hp&os&fs&ws&H&A&Cap&_).
assert(T:Y7(set_locals ls(dec_clock s))bs tx msg fence first owns).
{ apply(YHm s(set_locals ls(dec_clock s))bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End QbNG.
Module QbNH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbd QbJ5 QbJ9 QbLk QyN Qb1Z QJ QN QT Qca SiteTracker.
Import QbLl QbKA.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yflh a|_=>false end.
Example warm_gate_checks:forallb(cut_entry YfqP warm_body_mark YfqR)(functions guestAst)=true/\ YfA YfqP warm_body_mark YfqR YcL=true/\ YfA YfqP warm_body_mark YfqR(Yh guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfup {F}(en e:state 64 F):code en=Yi ->reached YcL en(Yh guestFn_warm_address)e ->exists gate,lreach YcL en YkE gate/\reached YkE gate(Yh guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad At)as(q&gate&On&Pre&Post).
destruct reader_gate_checks as(_&_&_&_&Lex&Unique).
pose proof(Yfi7 YfqP en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter YfqP(subs YcL)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbNH.
Module QbNI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QVk QyN QbLk QaD Qas QaR QJ SiteTracker QT.
Open Scope N_scope.
Import QcK Qad QaH QZ Qm6 QbJU Qaxq QaD Qat QbE Qmv Qae QaJ QaG QaT.
Lemma Yfuq {F}(e:state 64 F)bs tx msg fence first owns child:Y7 e bs tx msg fence first owns ->YdH e child msg ->exists hp row,Yn e hp/\w2n hp<=w2n Yy/\YF e child/\Yl e child 168=Word(Yo row) /\ Ybl e hp row/\Yau owns row.
Proof.
intros Cat(tab&Ev&Slot&Cell).
pose proof Cat as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybv _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre&item&post&Eq& ((Dom&Field) &_)).
change(Yl e msg 152=Word(Yo item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:YeK8 e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(YfjQ e bs tx msg fence first owns tab Cat Member)as(hp&row&H&Max& <- &Ready&Apart).
exists hp,row;auto 8.
Qed.
End QbNI.
Module QZM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv Qae QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qat Qjy.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qae Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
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
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 Qae QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QT QiN Qab.
Import QlO QCf.
Import QdO QaT Qae QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9.
Import Q0l.
Import Qat QVk.
Open Scope N_scope.
Lemma Yne {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
  End QZM.
Module QbNJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qau Qmv QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qat Qau Qjy.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qbh Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QeB QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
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
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import Qau Qby Qbh Qap.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv QbLL Qas QaT.
Import QeB QdO Qat Qa9 Qbh Qau QJ Qab QT QaQ.
Import QcC QTp QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import QMF.
Import SiteTracker ProtectedGlobal Qmv Qa9.
Import Q0l.
Import Qat QT Qa7 QmZ Qbe Qr7 QaQ QJ Qab Qha QaT.
Import Qau Qas5.
Import Qatg QdO QCf QTp QeB QbLH QcC Qbh.
Open Scope N_scope.
  Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=lo<=w2n b/\w2n b+n<=w2n hp/\(X b n \/(n=8/\exists p k,X p k/\YD p k b)).
Lemma Yfur X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_&_& [Xb|(-> &_)])W;[exact Xb|lia]. Qed.
  Lemma Yfus {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yfur X lo hp b len(DirCover b len P)).
exact(proj1(proj2(Yon t h0 dir parts records zones Dir b len P))).
Qed.
  Lemma Yfut {F}(t:state 64 F)bs tx msg owns X lo hp:Yj7 t bs tx msg owns(band_region X lo hp) ->Yj7 t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& (_&_& [Xb|(-> &p&k&Xp&Cp)]) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YD in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
  Lemma Yfuu {F}(t:state 64 F)top X lo hp:YfpC t top(band_region X lo hp) ->YfpC t top X.
Proof.
intros C ix N R b len S;apply(Yfur X lo hp b len(C ix N R b len S)).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcE t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End QbNJ.
Module QQf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO QQ Qab QT QJ Qr5 Qaz Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ QhA Qau Qat Qae Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qio Qas.
Import alignment.
Import SourceSemantics Parameters.
Import Qad Qag Qb7k Qb7l Qbv QayR Qb5.
Lemma YtX {F}(s:state 64 F)hp r b n:Ybl s hp r ->YV r b n ->w2n(Yo r)<=w2n b.
Proof.
intros(_&_&_&_&_&_&_&_&pos&z&live&slots&Lay&_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yfuv {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix -> (forall b n,YV ix b n ->w2n dir<=w2n b/\ w2n b+n<=w2n buf) ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n buf<=w2n(load_table(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo ix)) /\ YaB t top ix/\ forall b n a,YV ix b n ->YD b n a ->memory t a=memory s a.
Proof.
intros owns M Sk(Runtime&h&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Rest)P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold Yn in H,P;rewrite P in H;injection H as<-.
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&_&_&_&_&Ts&_).
unfold Yn in Ptr;rewrite P in Ptr;injection Ptr as<-.
set(spec:=Build_record_table 40 52 56 8).
destruct(Ybv s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YV q p size ->YU(YE bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply Qio.active_key_region)S);unfold YU in*;lia. }
destruct(YeyT s t hp tx _ q rv M P A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as((top&Hp&Al&Grow) &_&Keep).
assert(Addr:load_table(memory s)tx 40=Yo q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yo q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,YV ix b n ->YD b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base&Width&Wide&Live).
destruct(Yh1 _ _ _ _ _ _ Live Base Wide b n S)as(Lo&Size&End).
destruct(Span b n S)as(Left&Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(YtX s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(Yao _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- destruct Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes ix)_ Live(proj1 Grow)Width eq_refl(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words).
Qed.
End QQf.
Module QbNK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qau Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy Qbm.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QhI QbY Qab Qat QfS Qa0 Qa9 Qbi QaD QaJ Qae Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QeH QeB QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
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
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ Qbi.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby Qbh QaD Qap.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv QbLL QeR Qas Qa0 Qbi QaT Qbm Qb5.
Import Qht QeB QdO Qat Qa9 Qbh Qau Qae QJ Qad Qab QQ QT QaQ.
Import QaJ QaD QcC QTp QlO QcF.
Import pan_commonProps.
Import Qas QfS Qb5 QaD QiN.
Import QlO.
Import QaJ Qa0 Qbi QMF QeR.
Import SiteTracker ProtectedGlobal Qmv Qa9.
Import Q0l Qbm.
Import Qat QT Qa7 QmZ QQ Qae Qad Qbe Qr7 QaQ QJ Qab Qha QaT.
Import Qau Qas5.
Import Qatg QdO QCf QTp Qht QeB QbLH QcC Qbh QbNJ QZM QeH QQf QcF.
Open Scope N_scope.
  Theorem Yfuw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):mapped s ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbA s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X ->YfpC s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbA t msg/\ Yj7 t bs tx msg owns X/\YfpC t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->lo<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(Yne s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Yba s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(YtX s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(Yne s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(Ywb s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(Yon s hp dir parts records zones Dir b len P))). }
assert(CovY:Yj7 s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(Yne s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La&Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold YD;lia. }
assert(IxY:YfpC s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcE s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YD b len a ->memory t a=memory s a).
{ intros b len a(Lb&Hb&_)Ca;unfold YD in Ca;apply Band;lia. }
destruct(YfpD s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yfus t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(Yfut t bs tx msg owns X lo hp Covt).
- exact(Yfuu t top X lo hp IxCt).
Qed.
End QbNK.
Module QbNL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qau Qmv Qae QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qat Qau Qjy.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 QaJ Qae Qbh Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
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
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QaR.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby Qbh Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv QeR Qas QaT.
Import QdO Qat Qa9 Qbh Qau Qae QJ Qab QT QaQ.
Import QaR QaJ QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import QT Qa7 QmZ Qr7 QaQ QJ Qab Qha.
Import Qas5.
Import Qatg QdO QCf Qbe Qau Qat QaJ QaT Qae Qa9 Qw2 QeR Qbh QZM QaR.
Open Scope N_scope.
  Lemma Y0k {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(Yne s h hp Ptr H)as E;subst h.
unfold Yi1 in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YD in C;try lia.
destruct(proj1 G r I)as(R&Ap).
pose proof(Yerk s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcE s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
lia.
Qed.
End QbNL.
Module QbNM.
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
Import QT QN QJ Qqb QvE.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv QJ QaV Q8O QN QT.
Import lemmas.
Import QN QT Qab QJ Qat Qjy.
Import alignment.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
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
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QN QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas Qat QfS QaT QaQ QdO QT QiN Qab QJ QN Qa9 QlO QCf.
Import QrV QvE QaV.
Open Scope N_scope.
Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(Yh guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfux {F}:@YEX F(Yh guestFn_warm_address).
Proof. exact(Ylq _(YkU 11)_ warm_cannot_raise_evm). Qed.
  Lemma Yfuy {F}(s t:state 64 F)o:code s=Yi ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(Yfux s t x C E)end.
Qed.
End QbNM.
Module QbNN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QRD Qat Qa9 Qmv QaB Qae QZ QQ QJ QcU Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcU Qat Qr8 QaB Qjy QZ.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QhI QaB QbY Qab Qat QfS Qa9 Qbv QcU Qbi QaD Qae Qap QcF QRD.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ QaB Qbi.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby QaD QZ QcU Qbv Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E QRD Qas Qbi QaT.
Import QdO Qat Qa9 Qae QJ QZ Qab QQ QT QaQ.
Import QaD QcU QlO QcF.
Import pan_commonProps.
Import Qas QfS QiN Qab.
Import QlO QCf.
Import QdO QaT Qbi Qae QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l QcF.
Import Qat QVk QcU.
Import QT QQ QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Q7E QaD Qa9 Qap QZM Qbv.
Open Scope N_scope.
Lemma Yfuz {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaD.message_access_rows wl ->exists w1,List.In w1 wl/\Yl s msg 152=Word(Yo w1) /\Yaw w1=20.
Proof.
intros W;unfold QaD.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.
  Lemma Yfv0 {F}(s t:state 64 F)(child:word 64)ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,Yl s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab&_&Etab&_).
exists tab;exact(Yecr s _ child 168 tab Ev Etab).
Qed.
  Lemma Yfv1 {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yv3 s bs pl rows n bo arr tx log builder msg fence first child ->exists r,Yl s msg 152=Word(Yo r) /\Yl s child 168=Word(Yo r) /\Yaw r<=24/\ forall hp,Yn s hp ->YaT s hp r.
Proof.
intros M Ev Run(RM& (L168&_) &W152&_).
destruct(Yfv0 s t child ret M Ev Run)as(tab&Wt).
destruct W152 as(h1&r&G152&Tr1).
assert(Et:tab=Yo r).
{ unfold load_table in L168;unfold Yl in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0&old&fresh&warm&H0&_&_&_&_&_&_&_&_&_&_&_&Wl&G&_&_).
destruct(Yfuz s msg warm Wl)as(w1&Iw&Ew1&Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yo w1=Yo r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Yba s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(Yne s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End QbNN.
Module QbNO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QRD Qat Qa9 Qmv QU QaB QQ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT QQ Qab QJ Qat Qr8 QaB Qjy QU.
Import alignment.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT QU QhI QaB QbY Qab Qat QfS Qa9 Qap QRD.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ QaB.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import Qby Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv QRD Qas QaT.
Import QdO Qat Qa9 QJ Qab QQ QT QU QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN Qab.
Import QlO QCf.
Import QdO QaT QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import Qat QVk.
Import QT QU QQ QdH QoT Qa7 QmZ.
Import QkO Qf0 Qa9 Qap.
Open Scope N_scope.
  Lemma Yfv2 {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&_).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.
  End QbNO.
Module QbNP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QnC QG Qaf QJ SiteTracker Qe0 QF4 Qb1Z QQ QT.
Import extra.
Import Qmv Qat Qa9 QbJX Qdx Qab Qbo QHK QpI QeI QbKi QbKW QbKX QbKY QbKZ QbKb Qan QaS Q9z.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import QG QJ Qaf QT.
Import alignment.
Import QaX QJ7 Qb1v Qqf Qb1y Qb1r QeI Qef.
Import QT QJ Qaf SiteTracker.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QaS Q9z QG Qan Qdx QpI Qbo QbKB QEM QbKi QbKW QbKX.
Open Scope N_scope.
  Theorem Yfv3 {F}(start en:state 64 F)cell ws:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ylz en ->YaJ(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->w2n ws+640<=w2n cell -> (forall p z,reached Ylz en p z ->FLOOKUP(globals z)Yiu=Some(ValWord ws)) ->forall out t,evaluate(Ylz,en)=(out,t) ->YaX out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(YN _ _(proj1 M)_ _ Full)as C.
eapply(Yfmz start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+exact(Yfn1 en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
*exact(Yfn3 en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
*destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(Yfn5 en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++exact(Yfn7 en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++assert(Id:f=strlit "secp256k1_recover").
{ unfold Yfmy in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(YfnM start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End QbNP.
Module QbNQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaJ QaD Qb2 Qbv Qau QaR Qat QaT QZ Qa9.
Open Scope N_scope.
Theorem Yfv4 {F}(s:state 64 F)bs tx msg fence first owns child:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Ybi s child msg ->forall off,off=168 \/off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds)Low(Ac&St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with Ydn _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(Yo r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base&_) &Apart).
specialize(Apart _ _ _ _ Low(or_introl(conj eq_refl eq_refl))).
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off[->| ->];[rewrite Ac|rewrite St];unfold load_table;unfold Yl in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary Yfv5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s child msg ->forall off,off=168 \/off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros Tables Links;apply(Yfv4 s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End QbNQ.
Module QbNR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa Qab Qad Qdx QZJ Qap QZ QJ QN QT QaR QkY QcK Qb12 Qmv Qa4 Qae Qb3z Qbe.
Import Base.
Import words.
Import QaM.
Import ProtectedGlobal Qad Qab.
Import QN QT Qa4 Qae Qaa QJ.
Import alignment.
Import QRj Q9z.
Open Scope N_scope.
Example recovery_names_checked:forallb(fun key=>call_global_check key(preserves_key key 8)Ylz)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yfv6 {F}(e t:state 64 F)o:code e=Yi ->evaluate(Ylz,e)=(o,t) ->forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(YbU key _(YbM key 8)Ylz Check e t o C Run).
Qed.
Import Qaa.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import QaJ Qby QaD QZ Qaa Qg7 Qfu Qks Qap.
Import panSem.
Import Qat Qa9 Qmv Qad Qae QZ QJ Q8O QN QT.
Import extra.
Import QN QT Qad Qab QJ Qat Qjy QZ Qks Qfu QaD QaJ Qae Qaa Qap Qg7.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import QT QN Qa4 QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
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
Import Qae QZ Qef Qa4.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker Qks.
Import Qab QaD QaR Qfu.
Import QiN QTA QaQ QaT QjJ QCJ QRY QaJ Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv Qg7 Qfu Qas Qaa QaT.
Import QdO Qat Qa9 Qae QJ QZ Qad Qab QN QT QaQ.
Import QaR QaJ QaD QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import SiteTracker Qa4 ProtectedGlobal Qmv.
Import Q0l.
Import QN QT Qa7 QmZ Qr7 QaQ QZ QJ Qab Qha Qaa.
Import Qas5.
Import Qatg QdO QCf Qbe QaD Qat QaJ Qae Qa9 Qad QaR QaT QbNL QWs Qw2 Qg7.
  Lemma Yfv7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(Y7 s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first))in RM.
change(Y7 t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)).
destruct(YBr s bs tx msg fence first hp _ RM H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(Y0k s bs tx msg fence first hp _ old fresh warm RM(Ylb bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo&Hi).
exact(Band a Lo Hi).
Qed.
  Lemma Yfv8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YbO s msg 152 ->YbO s msg 160 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbO t msg 152/\YbO t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yo a))in Sa;change(Yl s msg 160=Word(Yo b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yl s msg off=Word(Yo r) ->(off=152 \/off=160) ->YbO s msg off ->YbO t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf6r s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yl in*;rewrite Keep;[exact Sr| |];rewrite Yq by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(Yfc s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(Yjz s hp r b0 len T Seg)as Hb.
pose proof(Yerk s hp r bs b0 len Ready Seg(Ap _ _ b0 len(Ylb bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End QbNR.
Module QbNS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdY Qat QbV Qa9 Qau Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy Qbm.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QhI QbY Qab Qat QfS QbV Qa0 QdY Qa9 Qbi QaD QaJ Qae Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY QbV QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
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
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ Qbi.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby QaD Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv QbLL QeR Qas QbV Qa0 Qbi QaT Qbm Qb5.
Import Qht QdO Qat Qa9 Qau Qae QJ Qad Qab QQ QT QaQ.
Import QaJ QaD QlO.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaD Qbm Qbi QaJ QeR QZM QT QJ QQ Qae Qad Qab QiP QhA QaX Qa0 Qau Qa9 QaT Qat QbNK QVk QdY QbV.
Open Scope N_scope.
  Theorem Yfv9 {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->YbA s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\ YbA t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(Yne s h hp H0 H)as E;subst h.
destruct(Yfuw s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YyO s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydw s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yo r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YD in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QbNS.
Module QbNT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag QaW Qdc Qa6 Qbd QQ Qaf QJ QY QG Qae.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QVk Qmv QyN Qsi SiteTracker Qat Qas.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Import Qa6 QQ QY QaX Qae Qaq QaT QG QZ Qan Qdf QcN QeI Qbd QaW QcY.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv Qae QZ QQ QJ QcU Q8O QN QT.
Import extra.
Import QN QT QQ QJ Qjy QZ QcN QaW Qbd QhI Qan QcY QeI QgP Qag QbY Qab Qat QfS Qa9 Qbv QcU Qae Qbh Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal Qae QY.
Import Qaq Qaf.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qan QaW Qa6 Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA Qbd QvW QFD QdO QEC QaT Qat QMa QaM QaX Qdf QcN QhI QgP QcY QeI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QnI QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QeI Qa6 QiF Qnj Qha Qkb QiP QcY.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QcY QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ Qaq QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker.
Import Qab Qa6 Qag QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby Qbh QZ QcU Qbv Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QdO Qag Qaf Qat Qa9 Qbh Qae QJ QZ QY Qab QQ QG QN QT QaQ.
Import QcU QlO.
Import pan_commonProps.
Import Qan Qas QfS QY Qaf QiN Qab.
Import QlO QCf.
Import QdO QaT Qae QaQ.
Import Q9s SiteTracker QG Qag ProtectedGlobal Qmv QJ.
Import Q0l Qbh QSw.
Import Qat QVk QcU.
Import QT QN QQ QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Q7E Qa9 Qaq Qap QZM Qbv.
Import QsI QcK QaM.
Import ProtectedGlobal.
Import Q0l QSw QyN QnC Qb1Z Qmv QbJX Qab QHK Qag QcU QaX QaW QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ Qaf Qaq QY SiteTracker Qae.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc Q9z QG Qan Qdx QpI QbKB QEM Qat QaT QZ Qa9 QbNP QbNQ Qbv QcY QcN Qdf QeI Qbd Qsi Q9s Qca Qbh QZM.
Local Opaque YfA.
Open Scope N_scope.
Example deleg_after_initialization:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR YcL=false.
Proof. Local Transparent YfA. vm_compute;reflexivity. Qed.
  Theorem YfvA input ctxt s0 k(callD:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL callD ->exists st(bs ws:word 64),reached QG.entry_call start Yev st/\reached Yev st YcL callD/\ w2n ws+640<=w2n bs/\w2n YG<=w2n bs/\ forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yiu=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q&st&Q&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcrO input ctxt s0 k st D Visit)as(bs&ws&B&W&Room).
destruct(YcU8 input ctxt s0 k st D Visit)as(hp&_&_& (bs' &tab&B' &_&Sp&_)).
rewrite B in B';injection B' as<-.
pose proof(YN _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init)_ st _ u Cs(proj2 Qdf.block_pointer_after_init)R));exact B.
- rewrite(proj2(Yaf _ _ workspace_table_checked Yev st _ u Cs eq_refl R));exact W.
Qed.
  Theorem YfvB {F}(start st s z:state 64 F)(bs ws:word 64)body1 ls1 rt1 rv bsR pl rows n bo arr tx log builder msg fence first child:mapped start ->base_addr start=n2w sourceBase ->w2n ws+640<=w2n bs ->w2n YG<=w2n bs -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yiu=Some(ValWord ws)) ->reached Yev st Yng s ->reached QG.entry_call start Yng s ->Yv3 s bsR pl rows n bo arr tx log builder msg fence first child ->QJ.entry_call s(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->forall hp r0,Yn s hp ->YaT s hp r0 ->Yl s msg 152=Word(Yo r0) ->YRc s z(Yo r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(YN _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=Ylz)in Id;subst body1.
assert(Rec:YJ Yng(strlit "recover_authority")[Yt4])by(split;reflexivity).
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM&Links&_).
pose proof RM as(h0&_&_&_&H0&_&Lim&_&_&_&_&_&Gbs&_).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(Yfv5 s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:load_table(memory s)child 168=Yo r0).
{ rewrite(proj1 Links);unfold load_table;unfold Yl in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(Yne s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi&Wi&Si&Ri).
destruct(YcE s hp _ _ _ _ Ri Bi Si(Yo r0)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
destruct Cc as(Lo&Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n YG<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(Yfv3 start(set_locals ls1(dec_clock s))c ws M Base Re1(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End QbNT.
Module QbNU.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QiB Qbe QaQ.
Import ProtectedGlobal.
Import QbIk Q8O.
Import SiteTracker QyN.
Import QT QN QJ Qdc.
Import alignment.
Import QiB QaQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qab Qdx QZJ Qap QJ QN QT QkY QcK Qb12 Qmv Qa4 Qb3z Qbe.
Import Base.
Import Qab Qa4 QRj.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import Qby Qap.
Import panSem.
Import Qa9 Qmv Q8O QN QT Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import QT QN Qa4 QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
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
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QN QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import SiteTracker Qa4 ProtectedGlobal Qmv.
Import Q0l.
Import QN QT Qa7 QmZ Qr7 QaQ QJ Qab Qha.
Import Qas5.
Import Qatg QdO QCf Qbe Qat Qa9 QaT QRj.
Open Scope N_scope.
Example witness_names_checked:forallb(fun key=>call_global_check key(preserves_key key 14)YxB)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfvC {F}(e t:state 64 F)o:code e=Yi ->evaluate(YxB,e)=(o,t) ->forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(YbU key _(YbM key 14)YxB Check e t o C Run).
Qed.
End QbNU.
Module QbNV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import QaM Qwt Qan QcB QG.
Import Qlc.
Import QJ ProtectedGlobal.
Import QY.
Import alignment.
Import Qan QcB QiB QDJ QaQ.
Import list.
Import extra.
Import QZJ.
Import panSem panProps.
Import QT QJ QiB QG QY QQ Qbe QaQ QgV QZJ QaH.
Import SourceSemantics.
Import QZJ QgV QT QG QQ QY Qdc QbIk QaQ QaMx QDJ QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas Qgk QaH QfF QhA QS7 QZJ QyN QHK QVk.
Import QaM Qdc ProtectedGlobal.
Import QY QaX QaT QG QhI Qan QbY QfS.
Import Qby.
Import Qa9 Qmv Q8O QT QQ Qab QJ Qat Qjy Qap Qk2 Qlc.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QDJ QhA Qan QcB Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import finite_map alist.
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
Import QJ QbX Qkm Qe0 Qqb.
Import QcB Qan Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QcB QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ QY Qab QQ QG QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ QY SiteTracker.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QG Qan QcB Qdx QpI QbKB QbKC QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Qlc QVk Qas QdH QoT Qa7 QmZ.
Import QkO Qf0 Qap QsI Qe0 QaM QpI Qmv Qab QcK Q0l Qat QaT Qa9.
Import ProtectedGlobal.
Import Q8O.
Import QbKC SiteTracker QyN.
Import QT QJ QG QQ QY Qdc QcB Qan QiB QaQ.
Import QbIk QDJ QgV.
Open Scope N_scope.
  Import QDJ.
  Lemma YfvD {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxB en ->forall v,reached(Yh guestFn_ws_get_account_optional)en YMO v ->Yb5 v YcZ YcY YG.
Proof.
intros M B Re v P;exact(proj2(Yflv start v QDJ.YMO M B eq_refl(reached_trans _ _ _ _ _ _ Re P))).
Qed.
End QbNV.
Module QbNW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QCr QiZ Qbf QbIk QbFi QbIc QbIz QT Qag Qav Qb9v QRA QCJ Qan QdD Qeq QAl QgJ QmA Qyy QQ Qac Qai Qcc Qf7 Qk2 Qaf QgV Qaq QJ QaU Qaj QD5 QY QN SiteTracker QG QFs Qar Qad QbKn QbNV QHL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Local Definition leaf_site:=YNX(strlit "ws_account_leaf").
Local Example leaf_excluded:forallb(YaD leaf_site Ynx)(functions guestAst)=true/\ forallb(YaD leaf_site Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example nibble_same:forallb(Qag.entry_ok YRY Yf44)(functions guestAst)=true/\ Qag.keeps_key YRY Yf44 YxB=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfvE input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YxB s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ym8 sp(globals s) ->lower<=clock t ->evaluate(YxB,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Arena:YZ s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(Yld leaf_site start s YxB lower(proj1 leaf_excluded)(proj2 leaf_excluded)eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Ycvk input ctxt s0 k sys YxB s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached YxB s p u ->FLOOKUP(globals u)YRY=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yaf _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YkB(YlB 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yy<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yy).
{ destruct(YJz input ctxt s0 k sys D Sys)as(b0&Bg&All).
destruct(All _ _ Path)as(G' &_);rewrite G in G';injection G' as<-.
rewrite Base in Bg;injection Bg as<-;exact BsBound. }
refine(Yfng s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl(YfvD start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YXh input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Yxt _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(Yld YJK start u Yw0 lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YfvF input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ym8 sp(globals s) ->lower<=clock t ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(Yxm _ s s t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YxB,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys YxB(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>pose proof(YgH _(Yb3 8)q ltac:(vm_compute;reflexivity)y last _(Ydb _ _ _ _ C L)Post)as Data;change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)end.
exact(YfvE input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.
Definition YfvG {F}(x:state 64 F)sp lower floor:=forall site y args b ls rt z v,lreach YLM x site y ->YJ site(strlit "ws_storage_trie")args ->QJ.entry_call y(strlit "ws_storage_trie")args b ls rt ->Ym8 sp(globals y) ->lower<=clock z ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->Ywx y z floor.
Theorem YfvH input ctxt s0 k sys x t sp lower v base floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YLM x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ym8 sp(globals x) ->lower<=clock t ->evaluate(YLM,x)=(Some(panSem.Return v),t) ->scratchStart<=floor ->w2n sp<=floor ->YfvG x sp lower floor ->YfhY x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(YfgM x y YLM sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Y8 _ _ _ _ At)(Qk2.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaP _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(Ydb _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(YfvF input ctxt s0 k sys _ z sp lower val base D M B Sys(reached_trans _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QbNW.
Module QbNX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiZ QbIc QbIf QT Qav QgJ QQ Qac Qai Qcc Qf7 Qk2 QJ QY QN SiteTracker QG QarI QbIZ Qae Qar Qcr QD5 QbNW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Definition YfvI {F}(h:state 64 F)(rec:word 64)lower:=forall x z v sp,reached(Yh guestFn_op_sload)h YLM x ->Ym8 sp(globals x) ->w2n sp<=w2n rec ->evaluate(YLM,x)=(Some(panSem.Return v),z) ->lower<=clock z ->YfvG x sp lower(w2n rec).
Example trie_entry_excluded:forallb(YaD Yffu Ynx)(functions guestAst)=true/\ forallb(YaD Yffu Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfvJ {F}(h:state 64 F)lower:=forall en z v,reached(Yh guestFn_op_sload)h Ywa en ->evaluate(Ywa,en)=(Some(panSem.Return v),z) ->lower<=clock z ->exists hp ws item,Yn en hp/\sourceBase<=w2n ws/\YbY en hp ws item.
Theorem YfvK {F}(start h:state 64 F)rec lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YfvJ h lower ->YfvI h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qk2.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp&ws&item&Heap&Low&Ready).
assert(A:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yn e h0)by exact(proj1 Pt).
unfold Yn in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(Yfgj e z hp fp sp ws item v(path_mapped _ _ _ _ M Path)Pt O Low Ready Body a(N.le_trans _ _ _ Bound High)).
Qed.
End QbNX.
Module QbNY.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QT QN QJ QG QQ QY Qav Qae Qad Qdc Qap Qbe Qa7 QgM.
Import ProtectedGlobal.
Import QaM Qwt Qbs Qah Qlc QiB QaQ QZJ Qai QgV QaH Qac QaT Qab QiP QhA QaX Qdx Ql1 QaCs QbX QbR Qcr Qb48 QgW QhI QbY Qat QfS Qa9 QasV Q6S QarI Qef QeQ QiF Qnj Qha Qkb QaYI QM4 Qf0 QsX Qasc Qow QmZ Qr7 Qg2 Q53 QtU Qa0Z QZH Qa0x QaBh QgI QYL Qhl QdH QaP QpE Q8B Qaa1 QiZ QaYF QayT Quj QPP QQh Q8G Qcs QaoR Qaya QbIZ QayW QavS QZ7 Qjy Q6R QfF Qqb QtK QeN Qayc Qayi Qayl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YfvL:=Eval vm_compute in grow_preparation 18(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition YfvM f:=existsb(fun k=>bool_decide(f=k))YfvL.
Example cache_free_checked:forallb(YaD Yffu YfvM)(functions guestAst)=true/\Yffu Ywa=true.
Proof. vm_compute;split;reflexivity. Qed.
  Lemma YfvN {F}p(s u:state 64 F):code s=Yi ->excludes_site Yffu YfvM p=true ->reached p s Ywa u ->False.
Proof.
intros C X R;pose proof(YaR Yffu YfvM(proj1 cache_free_checked)p s Ywa u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.
Lemma YfvO {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Local Lemma storage_get_binding:Ycy=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
  Theorem YfvP input ctxt s0 k sys before cache h lower ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy before ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn before h ->w2n h<=w2n Yy ->YbY before h ws item ->lower<=clock(snd(evaluate(Ycy,before))) ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yi)by exact Cb.
unfold YuV in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
  destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T1);first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(Yep2 input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P H(conj(N.le_refl _)Hi)Work(Yyt before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YI _ _ _ _ RootRun Me0)).
  destruct(Ya3 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T2);first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yj z2=Yj e1)by exact(YVr e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yi).
{ change(code(Yj u2)=Yi);change(code(Yj z2)=Yi);rewrite EqFr;exact Cu1. }
  destruct(Ya3 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(YfvO _ _ _ _ Skip)as Same;subst w end.
  destruct(Ya3 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T4);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yj x=Yj u2 ->Yj x=Yj z0).
{ intros x Ex;rewrite Ex;change(Yj z2=Yj z0);rewrite EqFr;reflexivity. }
destruct(Ya3 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yn ?c _/\_=>assert(F0:Yj c=Yj z0)by(apply Fr;reflexivity);exists stop;split;[change(Yn(Yj c)stop);rewrite F0;exact Hz|exact(Yyt z0 c stop ws item F0 Wz)]end.
- exfalso;unfold Ywa in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YfvN _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
  Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
End QbNY.
Module QbNZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import Qaq Qav Q6S QarI QbIZ.
Definition YfvQ(p:prog 64):=Yffu p||match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage") &&negb(bool_decide(p=Ycy)) |_=>false end.
Definition YfvR f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition YfvS:=excludes_site YfvQ YfvR.
Definition YfvT(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_get_storage")||YaD YfvQ YfvR d.
Example checked_reader_table:forallb YfvT(functions guestAst)=true.
Proof. vm_compute;match goal with|-context[?d(?a= ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.
Lemma YfvU fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb YfvT fs=true ->f<>strlit "ws_get_storage" ->YfvR f=true ->YfvS b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold YfvT,YaD in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma YfvV {F} p(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->YJ p f args ->negb(YfvQ p)=true ->YfvR f=true ->YfvS b=true \/p=Ycy.
Proof.
intros C(vs&_&L&_)Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YfvU _ _ _ _ _ D checked_reader_table N A).
Qed.
Lemma YfvW {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->YfvS p=true ->YfvS q=true \/p=Ycy.
Proof.
intros C Step;destruct Step;unfold YfvS;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(YfvV(panLang.Call kind f args)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good).
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(YfvV(DecCall key sh f args q)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YfvX {F}(h en:state 64 F):code h=Yi ->reached(Yh guestFn_op_sload)h Ywa en ->exists before,reached(Yh guestFn_op_sload)h Ycy before/\ reached Ycy before Ywa en.
Proof.
intros C R;assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->YfvS p=true \/exists before,reached(Yh guestFn_op_sload)h Ycy before/\ reached Ycy before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v&At&Within)].
- destruct(YfvW _ _ _ _(YN _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.
Import SourceSemantics Parameters.
Import QbNX QbNY QbR QQ QG Qai Qae Qad Qcr Qan QaU QY.
Definition YfvY {F}(start h:state 64 F):=forall before,reached(Yh guestFn_op_sload)h Ycy before ->exists hp ws item,Yn before hp/\w2n hp<=w2n Yy/\ Ya1 start ws/\YbY before hp ws item.
Theorem YfvZ input ctxt s0 k sys h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YfvY start h ->YfvJ h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(YfvX h en(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))Cache)as(x&Mark&Tail).
destruct(Before x Mark)as(hp&ws&item&Heap&Limit&Work&Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(YfvP input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Tail)as(next&H&R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QbNZ.
Module QbNa.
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
Import Qcf Qaq QN QT QJ Qav Ql1 SiteTracker.
Import QTR QY QCJ QbF8 Q6S QbFk Qca QgJ QbNZ Q1K QbR Qbz Qaz Qba QQ.
Definition world_mark:=YNX(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees Ygf).
Definition read_member:=Ydz read_helpers.
Definition Yfva:=Eval vm_compute in grow_preparation 20(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(Yh guestFn_op_sload))).
Definition Yfvb:=Ydz Yfva.
Example storage_scope_checks:forallb(YaD world_mark read_member)(functions guestAst)=true/\ forallb(YaD(fun _=>false)read_member)(functions guestAst)=true/\ excludes_site(fun _=>false)read_member Ygf=true/\ forallb(YaD world_mark Yfvb)(functions guestAst)=true/\ forallb(fun f=>bool_decide(f=strlit "get_storage")||Yfvb f)(callees(Yh guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfvc {F}(h y:state 64 F):code h=Yi ->reached(Yh guestFn_op_sload)h Ycy y ->exists site x args ls rt,lreach(Yh guestFn_op_sload)h site x/\ YJ site(strlit "get_storage")args/\ QJ.entry_call x(strlit "get_storage")args Ygf ls rt/\ lreach Ygf(set_locals ls(dec_clock x))Ycy y.
Proof.
intros C At.
destruct storage_scope_checks as(M&G&B&Outside&All).
destruct(YfVk _ _ _ _ At)as[L|(site&x&f&args&b&ls&rt&L&Here&En&Rest)].
{ exfalso;refine(Yjh _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(Ydb _ _ _ _ C L)as Cx.
pose proof(YK4 _ _ _ _(Qca.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YMt _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(YeI _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaR _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
Import QbNX Qai Qac QG.
Import SourceSemantics Parameters.
Definition Yfvd {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=forall site x args ls rt,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args Ygf ls rt ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) /\ exists ws item,Ya1 start ws/\YfZO ws item bs/\ YfZG ws item(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Theorem Yfve {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped h ->Yaj bs tx ->Yfvd start h bs pl rows n bo arr tx log builder msg fence first ->YfvY start h.
Proof.
intros M Order Get y At.
destruct(Yfvc h y(proj1 M)At)as(site&x&args&ls&rt&L&Call&En&Inside).
destruct(Get site x args ls rt L Call En)as(Sk&ws&item&Work&Key&Layout).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
destruct(YfZQ(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first Ycy[Var Local(strlit "addr");Var Local(strlit "key")]Mx Key Layout Sk Order Inside(conj eq_refl eq_refl))as(hp&Heap&_&Limit&_&Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.
Theorem Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yaj bs tx ->Yfvd start h bs pl rows n bo arr tx log builder msg fence first ->YfvJ h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(YfvZ input ctxt s0 k sys h lower D M Sys At Time U P(Yfve start h bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))Order Get)).
Qed.
End QbNa.
Module QbNb.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import QeO QaB Qc7 Qas QT QU Qan Q1v Qgo QnM QQ QbF Q6t QtJ Qnz QO5 QbA4 QYW Q2b Qac Qai Qkt QJ QbR QgY Qab QY QaJ QaR QQ6 QG QaT Qae Qby QzD.
Open Scope N_scope.
  Section AccountWatch.
Variable base:word 64.
Theorem Yfvg {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YhE s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhE s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(Yi7 s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf4W mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf4X mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(YfYm mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhE marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycu done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YhE done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=Yoe(Yh guestFn_get_account_optional).
Theorem Yfvh {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf4N true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(frozen_owned owns base s0 s u(Y51 s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycu u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YhE u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhE u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf4N false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(frozen_owned owns base s0 mark marked(Y51 mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yfvg root start marked last s0 key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YFZ mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycu last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YhE last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.
Lemma Yfvi {F}(u:state 64 F)bs tx msg fence first owns hp a:Y7 u bs tx msg fence first owns ->Yn u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp(_&b&len&O&C1&C2).
unfold Yn in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_&_&E);lia.
Qed.
  Lemma Yfvj input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->Ya1 start base ->owns base 40 ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YIM(Yh guestFn_get_account)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf4d input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(YjX input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfvi en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
  End AccountWatch.
End QbNb.
Module Qml.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Q1K QcD Qju QZ QT Qag QU Qav QQ Qhl QYW QaR QN Qau Qat Qo3 QaT Qy6 Qae Qa9 QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
Definition YnU ws item bs pl rows n bo arr tx log builder fence first b len:=YS bs pl rows n bo arr tx log builder fence first b len \/YoH ws item b len.
Lemma YG4 {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first(YnU ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h&Ptr&_&_&Low&C) &_&_&hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Sep).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R&A);split;[exact R|].
intros b len c k[Old|New]Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len[Old|New];[exact(Bounds b len Old)|exact(Yl7 s hp ws item Low C b len New)].
Qed.
Lemma YRo {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:Yay s ws item ->YfZO ws item bs -> (forall b len,YoH ws item b len ->YU b len kb 32) ->Y7 s bs tx msg fence first(YnU ws item bs pl rows n bo arr tx log builder fence first) ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+intros q I;destruct(Items q I)as(R&Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _(or_introl Old)Seg).
+intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I)_ _ _ _(or_intror New)Seg).
Qed.
Local Example setter_ws:keeps_key(strlit "ws")YmX(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfvk {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf4I s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)as(stop&target&Ptr& (Grow&Cap) &_&_&_&Post&Keep).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yn in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yn in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ D B _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End Qml.
Module QbNc.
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
Import Qjr QbNb Qhr Qml QcD Qju Qas QT Qag QU Qan QP6 Qah QQ QtJ Qnz Qx7 QbA4 QYW Qac Qai Qp9 Qaf QJ QbR QgY QY Qbh QaJ QaR QN QG Qae Qby QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMw input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycu u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhE u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YuI u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfvi base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yi7 s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yfvh base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Yfvl input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka(Yfvj ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sys At Work WsR Sponge P88)Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YfYp s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YuG s hp item Ready b len Seg);lia.
Qed.
End QbNc.
Module QYN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QlK Qfa QcD Qju Qas Qgu Qa4 Qap Qbo QeR QQ Qfx Qac Qct QJ Qaj Qau Qat Qdu QMy Qae Qad.
Open Scope N_scope.
Local Opaque evaluate.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfvm {F} stmt(s t:state 64 F)fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(YvW stmt s P Transport _(Yqm stmt s P Transport YcN _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbM _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.
Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YzN(s t:state 64 F): (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep((h&H&A&Cap&Low&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
assert(Ptr:forall p,Yn s p ->Yn t p)by(intros p P;unfold Yn;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(Yjd s t h h ws item R(N.le_refl _)Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(Yl7 s h ws item Low R c len Seg)as(_&_&End).
change(w2n Yy)with scratchStart in Cap;unfold YD in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Max&_).
refine(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout(Ptr hp P)Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply Keep.
exact(N.le_trans _ _ _(YuH s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.
Lemma Yfvn stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ya9 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(Yt0 stmt s t ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YzN s t _(Yfvm stmt s t fuel r Check M Run Flow)D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End QYN.
Module QD4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbFs QbNc QYN Qju QZ QT Qkq Qan Qah QrX Qf8 QaV QtB QdJ QdE QyM QQ Qba Qbu QeU Qac Qai QJ QaU QbR Qab QY QN Qkc QbFu QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Lemma YcV {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:Yj y=Yj x ->YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- intros a _;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);reflexivity.
Qed.
Theorem Yfvo input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->Ya1 start ws ->let P:=fun s=>YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YfZj body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YcV x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cc&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cc&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yet en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(Yddw en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(Yfvl input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split.
+exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QD4.
Module QbNd.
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
Import Parameters.
Import QFa Qas QT Qag QU QgH QFX Qh6 Qvo QaF Qap QaE QaV QnT QQ Qbu Qbc Qay Qct QJ Qab Qaj QtD Qgz QN Qat QJ8 Qdu Qao Qae Qb5.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YW3 {F}(x y:state 64 F):Prop:=Yj y=Yj x \/ (mapped x/\memaddrs y=memaddrs x/\be y=be x/\ (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\ FLOOKUP(globals y)(Yag true)=FLOOKUP(globals x)(Yag true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P:= (fun x:state 64 F=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yfvp(s t:state 64 F)stmt r:P s ->evaluate(stmt,s)=(r,t) -> (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YxN s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Yfvq(Q:state 64 F->Prop) (Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y) (s t:state 64 F)(op:word 64)ev rec:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->P z/\Q z/\Ya9 z ev rec) ->evaluate(Yz,s)=(None,t) ->P t/\Q t/\Ya9 t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&Qz&St).
split;[|exact(conj(Keep z(set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl)Qz)(YiU z(set_locals(locals s)z)ev rec eq_refl St))].
exact(Yc2 z(set_locals(locals s)z)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Qz&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+right;destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(conj Mz(conj(eq_trans(f_equal(@memaddrs 64 _)End)D)(conj(eq_trans(f_equal(@be 64 _)End)B)_))).
rewrite(f_equal(@globals 64 _)End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao(Yag true)allow _(YnY,entry)(proj1 Mz)_ _ _ Body);vm_compute;reflexivity.
+intros a LowA;rewrite(f_equal(@memory 64 _)End:memory t=memory u);apply Words;lia.
- exact(YiU u t ev rec(f_equal(@Yx _)End) (YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(Yc2 u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(Yfvp entry u YnY _(Yc2 z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(YnY,entry)(proj1 Mz)_ _ _ Body);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End RowsDispatch.
Lemma Yfvr {F} (Q:state 64 F->Prop) (Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let P:=fun z:state 64 F=>YbN z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->P y/\Q y/\Ya9 y ev rec) ->evaluate(Yz,a)=(None,out) ->P out/\Q out/\Ya9 out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(Yfvq bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->P x/\Q x/\Ya9 x ev rec ->P y/\Q y/\Ya9 y ev rec).
{ intros x y SF(I&Qx&St);split;[exact(Yc2 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y(or_introl SF)_ Qx);intros;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);reflexivity|].
exact(YiU x y ev rec(f_equal(@Yx _)SF)St). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en_d z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en_d z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.
Lemma Yfvs {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let P:=fun z:state 64 F=>YbN z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->P y/\Ya9 y ev rec) ->evaluate(Yz,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
intros P Body Call.
refine(proj1(Yfvr(fun _=>True) (fun _ _ _ _ I=>I)main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R&St);exact(conj R(conj Logic.I St)).
Qed.
End QbNd.
Module QbNe.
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
Import Parameters.
Import alignment.
Import QZ QT QU Qdr Qae6 Q6C Qae5 Q1V QajB Qae4 Qsd Q2S QQ Q1P Q2u QwX QajH QYv QgR QaJ QN Qhg Qat Qae Qa9 QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yfvt {F}(s:state 64 F)tab nodes next live slots:Yl s tab 72=Word(n2w 0) ->Yw2 s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_&Cell) &_&Valid&_).
destruct slots as[|a rest];[reflexivity|].
change(Yl s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as<-.
inversion Valid as[|? ? ((Lo&_) &_)_];change(0<0)in Lo;lia.
Qed.
Lemma Yfvu {F}(s:state 64 F)hp r:Ybl s hp r ->Yl s(Yo r)72=Word(n2w 0) ->YaB s hp r.
Proof.
intros(Base&W&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Bound&Idx&Shape)Zero.
rewrite(Yfvt _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> &Empty&_)|(Pos&root&tag&Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite<-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+split;[exact(conj Lay Head)|exists root,live,tag;auto].
+split;[exact Bound|].
unfold YuK in Bal;rewrite(proj2(N.eqb_neq(w2n pos)0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.
Lemma Yfvv {F}(s:state 64 F)hp r:YaB s hp r ->YEv s r ->YeB s(Yo r) \/YdaV s r.
Proof.
intros(_&_&_&C)[E|(pos&next&live&tag&slots&root&Pos&Row)];[now left|right].
pose proof Row as(_&_&Pool&_).
rewrite(Yfvt _ _ _ _ _ _(YcUX _ _ _ _ _ _ C)Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.
  Theorem Yfvw {F}(s t:state 64 F)hp r key value ret:YaB s hp r ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLv hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yl t(Yo r)72=Word(n2w 0).
Proof.
intros Fresh(Ready&Linked)Hp Al Lim Query M T K V Run.
destruct(Yfvv s hp r Fresh Linked)as[Empty|Front].
- destruct(Yd4o s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)).
- destruct(Ydah s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)as[(_&pos&next&live&tag&root&_&_&_&Pool&_)| (nodes&order&stop&_&_&_&pos&next&live&tag&root&_&_&_&Pool&_)];exact(proj2(proj1 Pool)).
Qed.
Theorem Yfvx {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YaB s hp r ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yl t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh(Ready&Shape)Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
assert(Q:YdEs tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(Qat.table_stride r)key size).
{ split;[right;auto|apply(YdEp tab(array_keys a) (array_nodes a) (array_order a) (Yde a) (Qat.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:YBZ tab(array_order a)(Yde a)key size)by(left;unfold YbZq;exact(N.le_trans _ _ _ End0(N.le_trans _ _ _ Lim High))).
destruct(Yfvv s hp r Fresh Shape)as[Empty|(pos&frontier&live&tag&root&Pos&Row)].
{ destruct(Yd4o s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)). }
set(cap:=Yde a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base&Width&Wide&Min&Ak&An&Ao&End&Rep).
pose proof(Yd4v s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YuK in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yde,a;lia).
destruct(YdEx s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)(table_lanes r)cap frontier value key ret Rdy(proj1 Nx)AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)as[Same|(ns&ord&New&_)].
+exact(proj2(proj2(proj1 Same)72 _(or_introl eq_refl))).
+exact(proj2(proj2(proj1 New)72 _(or_introl eq_refl))).
- pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier[]cap).
{ intros _;unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd5X s t r pos frontier live tag[]root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End QbNe.
Module QbNf.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdO QcH QbNe Qb9M Qmu QiL QZ QT QU QeB Qawq QQ Qb4T Qek QcF QaJ Qau Qat Qae Qa9 QcU Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Definition mark_key {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yo r=dst/\YaT s hp r/\Y13 hp r key.
Lemma Yfvy {F}(s:state 64 F)dst key hp r:mark_key s dst key ->Yn s hp ->Yo r=dst ->Ybl s hp r ->YaT s hp r/\Y13 hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Yba s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Lemma Yfvz {F}(s t:state 64 F)hp r key value ret:YaB s hp r ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Y13 hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yl t(Yo r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim[(Hi&Fit)|Q]M T K V Run.
- exact(Yfvx s t hp r key(Word value)ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(Yfvw s t hp r key(Word value)ret Fresh Row H Al Lim Q M T K V Run).
Qed.
  Definition Yfw0 {F}(s:state 64 F)hp owns r key:Prop:= (YaT s hp r/\Y13 hp r key) \/ (YaB s hp r/\Ycg(Yaw r)owns key).
Definition Yfw1 {F}(s:state 64 F)owns dst key:Prop:=forall hp r,Yn s hp ->Yo r=dst ->Ybl s hp r ->Yfw0 s hp owns r key.
Lemma Yfw2 {F}(s:state 64 F)owns dst key:mark_key s dst key ->Yfw1 s owns dst key.
Proof. intros Mk h r H T R;left;exact(Yfvy s dst key h r Mk H T R). Qed.
Lemma Yfw3 {F}(s:state 64 F)hp(small large:word 64->N->Prop)r key: (forall b n,small b n ->large b n) ->Yfw0 s hp small r key ->Yfw0 s hp large r key.
Proof.
intros Inc[L|(Strong&Fit&Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b&n&O&C);exists b,n;auto.
Qed.
Theorem Yfw4 {F}(s t:state 64 F)hp owns r rows key value ret:Yfw0 s hp owns r key ->Ydn s hp owns(r::rows) ->(forall q,List.In q rows ->Yo r<>Yo q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (Yd7 r new=r \/w2n hp<=w2n(array_keys new)) /\Ydn t stop owns(Yd7 r new::rows) /\ forall b n a,Yop owns rows b n ->YD b n a ->memory t a=memory s a.
Proof.
intros[ (R&J) | (R&Fit&Owned) ]G Ne Bounds H A Max M T K V Run.
- destruct(Yf2N s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,YcI key(Yaw r)x ->exists b n,Yop owns rows b n/\YD b n x).
{ intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C). }
destruct(YeGM s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.
Theorem Yfw5 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yo dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yfw0 s hp owns dst key ->(forall q,List.In q rows ->Yo dst<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB s hp dst ->Ydn s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YvK segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YxX segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcW t top directory more records zones/\YpJ hp segments records zones more records zones/\ YaB t top(Yd7 dst arrays) /\Ydn t top owns(Yd7 dst arrays::rows) /\ (forall r,List.In r(Yd7 dst arrays::rows) ->YvK more records zones r) /\ (forall b len a,YeW s hp directory segments records zones b len ->YD b len a ->memory t a=memory s a) /\ (forall b len a,Yop owns rows b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M T K V[(R&J)|(_&Fit&Owned)]Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(Yf2O s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)as(top&arrays&P&A&Span&_&Final&Growth&New&Gr&Away&Words&Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(Yfvu t top _(proj1 New)(Yfvz s t hp dst key value rv Strong R(proj1 Dir)Al Limit J M T K V Run)).
- refine(Yepi s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C).
Qed.
End QbNf.
Module QbNg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbm QZ QT Qbi Qat QaT QbE Qa0.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Definition Yfw6 {F}(s:state 64 F)bs tx dst:Prop:=Yl s bs 72=Word dst \/exists spec,List.In spec tx_rows/\List.In(record_offset spec)[8;24;40;56] /\ Yl s tx(record_offset spec)=Word dst.
Lemma Yfw7 {F}(s:state 64 F)bs tx dst old fresh:List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yfw6 s bs tx dst ->exists front item post,old++fresh=front++item::post/\Yo item=dst/\ (List.In item old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo item)) /\ forall a,exists old' fresh',old'++fresh'=front++Yd7 item a::post/\ (forall t:state 64 F,List.Forall2(YaU t bs)(block_rows++[YaL])old ->List.Forall2(YaU t tx)tx_rows fresh ->List.Forall2(YaU t bs)(block_rows++[YaL])old' /\ List.Forall2(YaU t tx)tx_rows fresh') /\ (forall r,List.In r old' ->r=Yd7 item a \/List.In r old).
Proof.
intros Block Tx[D|(spec&Tin&Mut&D)].
- assert(I:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;now left).
destruct(Ybv s bs _ _ _ Block I)as(pre&item&rest&E& ((_&Slot) &_)).
change(Yl s bs 72=Word(Yo item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+left;rewrite E;apply in_elt.
+intro a;exists(pre++Yd7 item a::rest),fresh;split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[apply YYc;now rewrite<-E|exact T].
*intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&rest&E& ((_&Slot) &_)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+right;exists(record_offset spec);auto.
+intro a;exists old,(pre++Yd7 item a::rest);split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[exact B|apply YYc;now rewrite<-E].
*auto.
Qed.
End QbNg.
Module QbNh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qbm Q0I Qdq QT QU QQ QBC Qbi QqA QaJ QaR Qau Qat QhP QaT QbE Qa0 QbNg QbNf.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yfw8 {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yfw6 s bs tx dst ->Yfw1 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybl s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Supported ArgD Key Val Run.
destruct(Yfw7 s bs tx dst old fresh Block Tx Slot)as(front&target&post&Rows&Di&_&Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yo target<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo front)(map Yo tail)(Yo target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yfw4 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Members&Keep).
pose proof(YDc t top owns _ _(fun r=>proj1(middle_members front tail(Yd7 target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yif s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YEl s t ret M Run)as Gl.
destruct(Replace arrays)as(os&fs&New&Bind&_).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(os++fs)++warm=front++Yd7 target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbNh.
Module QbNi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QbNf QbNh Qb8k Qbm Q0I Qb5 Qas Qmu QeX QoW Q78 Qdq QZ QT Qa4 QU Qb3 Qaa Qc2 QQ QBC Qbi QbO QcF QqA QaJ Qau Qat QhP QaT Qae Qa9 QbE Qa0 QcC QbNg.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yfw9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->Yfw6 s bs tx dst ->Yfw1 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yfw8 s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yn in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Yfw7 s bs tx dst old fresh Block Tx Slot)as(front&item&post&ListEq&Di&WhichItem&Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(Yfw3 s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yfw5 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem) (YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
destruct(Replace arrays)as(oldNew&freshNew&NewList&Bind&FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaB t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st))).
{ rewrite(YbU(Yag true)_(YbM _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(Yif t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yif t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YU in*;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeDn s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End QbNi.
Module QbNj.
Import Qb8q.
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
Import asm.
Import QeO QaD QA1 Qb9M QbNi QbNf Qup Qas QZ QT QU Qb3 Qaa Qc2 QaL QQ QnJ Qnz QbO Qab QN Qau Qat Qyq QaT Qae QdB QcU QbNg Qrz QtJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfwA {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfw6 s bs tx tab ->Yfw1 s(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Slot Target T K V Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Yfw9 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns(fun b len O=>O)M Pair Slot Target T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Ysb s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YD in*;lia].
*apply(Yic s t tx Fields).
intros q J;pose proof(Yf0H q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YD;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0l head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
Theorem YfwB {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfw6 s bs tx tab ->mark_key s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(YfwA head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot(Yfw2 s _ tab key Mark)).
Qed.
Lemma YfwC {F}phase(s:state 64 F)tx key hp:Yn s hp ->aligned 3 hp ->account_key_phase phase s tx key ->exists tab,Yan s tx 8 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];exists(Yo r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf2M phase s hp r key R Al Q).
Qed.
Theorem YfwD {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->evaluate(Yep 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct(YfwC phase s tx key hp H A Ready)as(tab&Slot&Target).
destruct(Ymj s t 8 name tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 8=Word tab)by(change(Yl(Yj en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj R(conj(YiZ s en h r Entry Row)Q)). }
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfwB head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body).
Qed.
Lemma YfwE {F}(s:state 64 F)bs key hp:Yn s hp ->aligned 3 hp ->Yfv s bs key ->exists tab,Yan s bs 72 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];exists(Yo r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf2M true s hp r key R Al Q).
Qed.
Theorem YfwF {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(YfwE s bs key hp H A Ready)as(tab&Slot&Target).
destruct(Yp7 s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj R(conj(YiZ s en h r Entry Row)Q)). }
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfwB head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_introl SlotE)TargetE T Key V Body).
Qed.
End QbNj.
Module QbNk.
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
Import asm.
Import QeO QA1 Qb9M QbNf Qup QbNj QZ QU Qul QQ Qab QN Qat QaT Qae QcU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfwG {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Ygz s tx key ->Ya s(strlit "k")key ->evaluate(Yep 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before(h&item&P&Slot&Tr&Width&Bound)K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yo item)in*.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Yf2M true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(Ymj s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 40=Word tab)by(change(Yl(Yj en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&Ptr&R&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj R(conj(YiZ s en h r Entry Row)Q)). }
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfwB head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE))))TargetE T Key V Body).
Qed.
End QbNk.
Module QbNl.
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
Import QeO QaD Qb9k Qb9Z Qas QZ QT QU Qwr Qaa QQ Qnz QgY Qab QaJ QN Qau QaT Qae QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YS bs pl rows n bo arr tx log builder fence first).
Definition YfwH(s t:state 64 F):Prop:=RM t/\memaddrs t=memaddrs s/\be t=be s/\ (forall off,List.In off[16;32;48;64] ->Yl t tx off=Yl s tx off) /\ forall hp,Yn s hp ->Yf30 s t tx hp.
Lemma YfwI(s u t:state 64 F):YfwH s u ->YfwH u t ->YfwH s t.
Proof.
intros(R&D&B&Slots&P)(T&Dt&Bt&St&Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj(fun i I=>eq_trans(St i I)(Slots i I))_)))).
pose proof R as(h&_&_&_&H&_).
intros hp Ptr;exact(Yf3s s u t bs pl rows n bo arr tx log builder msg fence first hp h(P hp Ptr)D B Slots R H(Q h H)).
Qed.
Lemma YfwJ(s t:state 64 F):RM s ->Yj t=Yj s ->YfwH s t.
Proof.
intros R E.
refine(conj(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ E R) (conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>Yl x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.
Lemma YfwK(s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall hp,Yn s hp ->Yf30 s t tx hp) ->YfwH s t.
Proof.
intros(h&_&_&_&_&_&_&_&F0&F1&F2&F3&_)R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold Yl;apply Keep;unfold YD.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
Qed.
Lemma YfwL(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YfwH s t.
Proof.
intros R T H D B Keep.
apply(YfwK s t R T D B).
- destruct R as(q&_&_&_&P&_&_&A&C&E&G&J&_).
pose proof(Ydo s hp q H P)as Eq;subst q.
intros a L;unfold YD in L;apply Keep;lia.
- intros q P;pose proof(Ydo s hp q H P)as Eq;subst q.
exact(Yf3t s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.
Lemma YfwM phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->YfwH s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T&K).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[apply(YfwK s t R T D B)|exact K].
- intro addr;exact(Y51 s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)M A Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf3p s t bs tx msg fence first owns hp(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)M A Run(or_introl eq_refl)).
Qed.
Lemma YfwN(s t:state 64 F)ret:RM s ->RM t ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YfwH s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YfwK s t R T D B).
- intro addr;exact(YfYm s t bs tx msg fence first owns ret R M Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf3q s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End QbNl.
Module QbNm.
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
Import QeO QaB QA1 QbNl Qup QbNj Qc7 Qas QT QU QQ QtJ Qnz QO5 QbA4 Qac Qkt QJ Qab QaJ QaR QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first.
Lemma Yk5(s:state 64 F):G s ->RM s.
Proof.
intros A;exact(YpV s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 A))).
Qed.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.
Lemma YfwO(s t:state 64 F)key ret:reached root start block_lookup_tail s ->G s ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(YfwF head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value Mm Start(Yi7 s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit(Witness before done_ ret AtWitness(Move marked before Next W)Read)).
Qed.
Lemma YfwP(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->G s ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(Yk5 s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Yoe(Yh guestFn_get_account_optional)).
destruct(YaG(Yep 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YfwM bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
pose proof(YfwD true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(Yk5 mark B)as Rm.
pose proof(YfwD false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as C.
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YfwO marked last key value AtBlock C BlockZ(YFZ mark marked key AddrM MarkM)Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End QbNm.
Module QbNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO Qio Qbf QaB QbNk Qb9Y QMm QbNm QA1 Qup QZ QT QU Qbg Qeu Qaa Qbk QQJ Qul QQ Qwm QcZ QnJ Qbe Qax Qac QbX Qaj Qac6 Q7M QN Qaz QdB Qak Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=YE bs.
Lemma Y1D(s t:state 64 F):mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf2z s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52 M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(right;lia)_ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(Yic s t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply W;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
Lemma YQs(s t:state 64 F):mapped s ->YlR s t ->G s ->G t.
Proof.
intros M(Eq&D&B&W).
apply(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B); [intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.
Theorem YfwQ(s t:state 64 F)ret:G s ->Ygz s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YQs s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(YQs s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:Ygz en tx kb)by(apply(Yx2 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(YQ6 entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(YjU entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Y1D entry z Me(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre)PL Lo Hi After O BA Low Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygz entry tx kb)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygz u tx kb)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfwG head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YQs mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End QbNn.
Module QbNo.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QbV QbO Qa0 Qc2 Qau QfS Qae QBX QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QaE QiN QdO Qbm QbE Qdq QoW QeH.
Theorem YfwR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:mapped s ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log ->YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YP)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcE s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YP b len Own Seg);unfold YU in Far;apply Write;lia. }
assert(Parts:forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Ywb s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Yon s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydw s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YlZ s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDn s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QbNo.
Module QbNp.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbV Qb8k Qbm Qb5 Qdq QaE QiN QbNo QQ QcF Qb3h Qbh QaJ Qau Qat Qyq Qae Qa9 QbE Qa0 QcC Qad.
Open Scope N_scope.
Import alignment.
Theorem YfwS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->owns log YP ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Ptr Stop Al Span Before After IdxLo FloorLo Own BG TG Accounts Names Dom Byte Write.
split;[exact(YZm s t bs tx msg fence first hp top owns log Rt Ptr Stop Al Span Before After Own BG TG Dom Byte Write)|].
destruct Rt as(h0&old&fresh&warm&H0&_&_&_&TxFit&FM&MF&FH&_&_&B&T&_&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H0)as E0;injection E0 as<-.
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as<-.
split;[exact(YfwR s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top M Cat Ptr Stop(proj1 Span)ltac:(lia)Before After IdxLo FloorLo Accounts(Names false)Dom Byte Write)|].
assert(Ready:forall r,List.In r(old++fresh) ->Ybl s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
pose proof(proj1(P hp old fresh st Ptr B T Ready Nx Rst))as IxLow.
assert(RstV:YaB t top st).
{ destruct Rst as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydw s hp st b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
split;[|exists top,st;rewrite Names;exact(conj Stop(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
pose proof(YlZ s t hp top owns _ Gr(proj1 Span)Dom Byte)as Frame.
assert(Rv:forall r,List.In r(old++fresh) ->Ybl t top r).
{ assert(Keep:forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r b len a I Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Far).
destruct(YcE s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YP b len Own Seg);unfold YU in Far;apply Write;lia. }
intros r I;exact(proj1(proj1(Frame Keep)r(in_or_app _ _ _(or_introl I)))). }
assert(old'=old).
{ apply(YtW t hp' top bs _ old' old B');[|intros r I;apply R';apply in_or_app;now left|intros r I;apply Rv;apply in_or_app;now left].
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(fresh'=fresh).
{ apply(YtW t hp' top tx _ fresh' fresh T');[|intros r I;apply R';apply in_or_app;now right|intros r I;apply Rv;apply in_or_app;now right].
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
subst old' fresh';exact(P hp old fresh st Ptr B T Ready Nx Rst).
Qed.
End QbNp.
Module QbNq.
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
Import asm.
Import QaD Qb8k Qbm Qb5 Qas QZ QT Qa4 QU Qb8u QsX Qb3 Qc2 Qsd QQ Qhl Qb8t Qbi QbO QcF QTb Qb8s Qm5 Qpl QgR QaJ QJw QN Qau Qat Qyq QaT Qae Qa9 QbE Qa0 QcU QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfwT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab -> (exists h row,Yn s h/\Yo row=tab/\YaT s h row) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Tables&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Spec Mut Slot(hq&row&Hq&Erow&Trunc)Arg Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s tx spec r ->Ybl s hp r ->YEv s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Yba s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf0q s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yxk s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yxk s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybv s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yo r))by(congruence).
destruct(Yf0s s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd4j s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXm s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Ymt s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Ydn t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd3i s t hp reg(old++pre)r post Group Unique Dom Byte(Ywu s t r hp ret Live(proj1 M)ArgR Run)New)). }
pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(Y6r s t bs _ old 80 Dom ltac:(lia)Yf0G);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(Y6r s t tx _ fresh 72 Dom ltac:(lia)Yf0H);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yn in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_&Protect&_).
assert(RstV:YaB t hp st).
{ destruct Rst as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(Ywu s t r hp ret Live(proj1 M)ArgR Run).
intros(c&k&Hit&Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YU,YD in*;lia. }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st))).
{ rewrite(YbU(Yag true)_(YbM _ 10)(Yh guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:Yjp t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybl t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).
assert(Eo:old'=old).
{ refine(eq_sym(YtW t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(YtW t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }
split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+exact(Yf0r s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
Qed.
End QbNq.
Module QbNr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QbNp Qb8k Qas QZ Qb3 QQq Qwr Qaa QaE QiN QnT QQ QbO Qks Qajr QN Qau Qat Qae Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfwU {F}(s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj rn tab:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in mapped s ->G s ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YvC s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yl s tx 64=Word tab ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->memaddrs en=memaddrs s ->be en=be s ->YUo s en hp top log ->G en/\Yn en top/\Yl en tx 64=Word tab/\exists r,Yo r=tab/\YaT en top r.
Proof.
intros owns G M P H Al Span Before After IdxLo FloorLo O N Slot Ge De Be Jf.
pose proof(proj1 P)as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Ydo s hp h H Ptr)as Eq;subst h.
assert(Own:owns log YP)by(left;left;left;unfold YbE;right;right;right;left;right;split;reflexivity).
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YfwS s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be(fun a Bound=>Jf a(or_introl Bound))).
+apply Keys;discriminate.
+apply Keys;discriminate.
+apply Keys;discriminate.
+intros[];apply Keys;discriminate.
- split;[exact Hen|split].
+unfold Yl;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(Y0U en hp top r);[|exact(proj1 Span)].
apply(Yfc s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjz s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YD,YU in*;lia.
Qed.
End QbNr.
Module QbNs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qb8k Qb9C QZn Qas QZ QT QU Qb3 Qaa Qc2 QQ QbO QcF QayF QaR Qau Qat Qaz QaT Qae QcU.
Open Scope N_scope.
Import alignment.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Lemma YfwV {F}(s:state 64 F)bs tx msg fence first owns tab hp r:Y7 s bs tx msg fence first owns ->owns(YE bs)64 ->Yl s tx 64=Word tab ->Yn s hp ->Yo r=tab ->YaT s hp r ->undo_key s tab(YE bs).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)Buf Slot H E Tr.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YFv _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yl s tx 64=Word(Yo q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Yba s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yaw r=52)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
set(k:=YE bs)in*.
assert(Al:aligned 3 k)by(unfold k;apply aligned_align).
assert(Adr:w2n(k+n2w 64)%w=w2n k+64)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists(k+n2w 64)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 64)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq)k 64 b len Buf Seg).
Qed.
Theorem YfwW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst value ret hp r(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->Yn s hp ->Yo r=dst ->YaT s hp r ->Yl s tx 64=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Pair Hp Addr Tr Slot T K V Run.
assert(Buf:owns(YE bs)64).
{ apply Cover;left;left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity. }
exact(Yf1n s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop(Build_record_table 64 52 56 8)dst(YE bs)value ret owns Cover M Pair ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate) (YfwV s bs tx msg fence first owns dst hp r(proj1 Pair)Buf Slot Hp Addr Tr)Slot T K V Run).
Qed.
End QbNs.
Module QbNt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QbNp Qb8k QbNq QbNr QbNs Qas QZ QT QU Qb3 Qvo QaE QQ Qac QbO QJ QbM8 QlH QN QG Qaz QaT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfwX {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rowfloor kbuf address lo L tab ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in mapped start ->G s ->YbN s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->G t.
Proof.
intros owns G Ms Pair(prior& (rn&N&_&D&_&R&O&_) &_)Before After IdxLo FloorLo Slot T K Cases.
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEM QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YfwU s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
destruct(YfwW en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab value rv next r owns(fun _ _ W=>W)(path_mapped _ _ _ _ Ms AtE)Pen Hen A Tr Se Te Ke Ve Ev)as(Pfin&_).
exact(Yf0N fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfrL QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Own:owns log YP)by(left;left;left;unfold YbE;right;right;right;left;right;split;reflexivity).
refine(YfwS s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp M Pair H _ Al(conj(N.le_refl _)Lim)Before After IdxLo FloorLo Own _ _ _ _ Dom Byte _).
*unfold Yn;rewrite Glob;exact H.
*now rewrite Glob.
*now rewrite Glob.
*now rewrite Glob.
*intros;now rewrite Glob.
*intros a _ _;now rewrite Mem.
+destruct(YfwU s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
apply(Yf0N fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft).
exact(YfwT en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 64 52 56 8)tab rv(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se(ex_intro _ next(ex_intro _ r(conj Hen(conj A Tr))))Te Ev).
Qed.
End QbNt.
Module QbNu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QU Qb3 QcM Qc2 QaE QeR QQ Qac QbO QJ QlH Qs2 Qbh QaJ QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfwY {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydn s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall b len x,owns b len ->YD b len x -> ~(w2n log<=w2n x<w2n log+YP) ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell Away.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YEM root start s t hp log(Yo r)key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YP)by(unfold owns,YS,Yai,YdP,YbE,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YV q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcE s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YV q c k ->YD c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YP c k Ol Sg)as Sp.
apply Jf;unfold YD,YU in*;lia. }
assert(Gen:Ydn en next owns G).
{ apply(YlZ s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
pose proof(Bnd b len Reg)as Bds.
pose proof(proj1(YfV _ _)(proj2(proj1 Gr r Ir))b len Reg)as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Ylk en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ apply Jf;unfold YD in Cell;lia. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
End QbNu.
Module QbNv.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qae Qab QBA QaE QnT.
Import ProtectedGlobal.
Import QKe.
Import QaT.
Import QGH QHX QaR Qa9.
Import Parameters.
Import QBA QaJ QiN Qb0v QbX.
Import list.
Import QDW QcF QaR QaJ QazJ QGH QR8 Qb0v QHX QaD.
  Lemma YfwZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp buf outer members L:YnR s tx hp log buf outer members ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L -> (forall r,List.In r members ->exists q,List.In q L/\Yo q=Yo r) ->exists owns,Y7 s bs tx msg fence first owns/\owns tx 72/\ (YS bs pl rows n bo arr tx log builder fence first log YP ->owns log YP) /\ forall r,List.In r members ->forall b len,YV r b len ->owns b len.
Proof.
intros D(h&old&fresh&warm&Layout)Ext Cover.
pose proof D as(_&_&_&_&Hp&_&_&_& (_&_&Members&_) &_).
pose proof Layout as(H&Al&Max&BsEnd&TxEnd&Before&Bound&FirstEnd&Bs&Ts&Bl&Tr&W&Group&Nodup&Bounds).
destruct(Ext h old fresh warm Layout)as(G&Ne).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/exists r,List.In r members/\YV r b len).
exists owns;split.
- exists h,old,fresh,warm;refine(conj H(conj Al(conj Max(conj BsEnd(conj TxEnd(conj Before(conj Bound(conj FirstEnd(conj Bs(conj Ts(conj Bl(conj Tr(conj W(conj _(conj Nodup _))))))))))))))).
+split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len c k[O|(r&Ir&Seg)]Piece;[exact(proj2(proj1 Group item I)b len c k O Piece)|].
destruct(Cover r Ir)as(q&Iq&Adr).
assert(Iq':List.In q(L++(old++fresh)++warm))by(apply in_or_app;now left).
pose proof(Members r Ir)as((Ready&_) &_).
assert(Eq:r=q)by(apply(Yba s hp h);[exact Ready|exact(proj1(proj1 G q Iq'))|symmetry;exact Adr]).
subst r;exact(proj2 G item q(in_or_app _ _ _(or_intror I))Iq' (fun E=>Ne q item Iq I(eq_sym E))b len c k Seg Piece).
+intros b len[B|(r&Ir&Seg)];[exact(Bounds b len B)|].
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exact(YCN s hp r b len(proj1(Members r Ir))Seg).
- split;[left;left;right;auto|split;[now left|]].
intros r I b len B;right;exists r;auto.
Qed.
  Import Qb5j.
Lemma Yfwa {F}(s t:state 64 F)bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm(alternative:Prop):Yeta s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->YS bs pl rows n bo arr tx log builder fence first log YP -> (forall hp outer members owns,Y7 s bs tx msg fence first owns ->owns tx 72 ->owns log YP -> (forall r,List.In r members ->forall b len,YV r b len ->owns b len) ->YnR s tx hp log buf outer members ->Yebs s tx hp log outer members rn -> (exists top c,w2n hp<=w2n top/\(c=rn \/w2n c=w2n rn+1) /\ YnR t tx top log buf outer members/\ Yebs t tx top log outer members c) \/alternative) -> (exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbQ/\ YRD t tx floor log buf address prior(w2n c) /\ Yuc t log(w2n c)(Yx1 t tx address prior)) \/alternative.
Proof.
intros(N&Cap&Dir&Targets&Layout&Hist&Ext&RegL)Log Update.
destruct(YeXx s tx floor log buf address prior(w2n rn)Dir)as(hp&outer&members&Reg&Grow&Id&Ds&Ptr&Keys&Inner&Width).
assert(Tables:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(YfwZ s bs pl rows n bo arr tx log builder msg fence first hp buf outer members L Ds Tables Ext)as(owns&Group&RegionTx&RegionLog&Coverage).
{ intros r I;apply RegL;apply(proj1(Reg _));exists r;auto. }
assert(History:Yebs s tx hp log outer members rn).
{ refine(conj N(conj Cap(conj _(conj Ptr(conj Keys Inner))))).
intros i I;destruct(Targets i I)as(tab&key&prev&W0&W8&W24&K).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Yx1 in*;rewrite Id;destruct K as[Off|[A|R]]; [now left|right;now left|right;right;exact(proj2(Reg _)R)]. }
destruct(Update hp outer members owns Group RegionTx(RegionLog Log)Coverage Ds History)as[(top&c&After&C&Dt&Past)|Other];[left|now right].
destruct Past as(Nt&Ct&T&P&K&I).
exists c;split;[exact C|split;[exact Nt|split;[exact Ct|split]]].
- exists top,outer,members;refine(conj Reg(conj _(conj Id(conj Dt(conj P(conj K I))))));lia.
- intros i Below;destruct(T i Below)as(tab&key&prev&W0&W8&W24&Kn).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Yx1 in*;rewrite<-Id;destruct Kn as[Off|[A|R]]; [now left|right;now left|right;right;exact(proj1(Reg _)R)].
Qed.
End QbNv.
Module QbNw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qav QcT Qd7 QJ Qab QbU Qeh QiB QaQ.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yfwb(p:prog 64):bool:=match p with|Dec k _ _(Dec s _ _(DecCall l _ f _(Seq _ _)))=>bool_decide(k=strlit "klen" /\s=strlit "stride" /\l=strlit "leaf" /\f=strlit "htab_find_leaf") |_=>false end.
Definition Yfwc f:=bool_decide(f=strlit "htab_del").
Definition Yfwd(p:prog 64):bool:=match p with|Call(Some(None,None))f[Var Local a;Var Local b]=>bool_decide(f=strlit "htab_del" /\a=strlit "t" /\b=strlit "slot") |_=>false end.
Definition Yfwe p:=Qd7.invokes_name(strlit "htab_del")p&&negb(Yfwd p).
Definition incorporation_functions:=Eval vm_compute in call_closure 5000[](Qeh.callees YaY).
Definition Yfwf f:=existsb(fun g=>bool_decide(g=f))incorporation_functions.
Example incorporation_delete_checked:forallb(Yrq Yfwb Yfwc)(functions guestAst)=true/\ forallb(YaD(Yiw Yfwb(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaD Yfwe Yfwf)(functions guestAst)=true/\ excludes_site Yfwe Yfwf YaY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi.
  End QbNw.
Module QbNx.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QT QN Qav QcT QTR Ql1 SiteTracker Qaq Qcf Qkl QbNw QCJ.
Definition journal_body(del:bool):=Yh(if del then guestFn_jdel else guestFn_jset).
Definition update_body(del:bool):=Yh(if del then guestFn_htab_del else guestFn_htab_set).
Definition Yfwg(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition Yfwh(del:bool):=if del then Yfwb else YGh.
Definition journal_helpers:=Eval vm_compute in grow_preparation 16(source_callees(journal_body true)++source_callees(journal_body false)).
Definition Yfwi:=Ydz journal_helpers.
Local Lemma Yfwj del writer:let mark:=YNX(Yfwg writer)in forallb(YaD mark Yfwi)(functions guestAst)=true/\ forallb(YaD(fun _=>false)Yfwi)(functions guestAst)=true/\ excludes_site(fun _=>false)Yfwi(journal_body del)=true.
Proof. destruct del,writer;vm_compute;repeat split;reflexivity. Qed.
Theorem Yfwk {F} del writer(s en:state 64 F):code s=Yi ->reached(journal_body del)s(update_body writer)en ->del=writer/\ exists site caller args ls rt,lreach(journal_body del)s site caller/\YJ site(Yfwg writer)args/\ QJ.entry_call caller(Yfwg writer)args(update_body writer)ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros C At.
assert(Origins:forallb(Yrq(Yfwh writer)(fun f=>bool_decide(f=Yfwg writer)))(functions guestAst)=true/\ forallb(YaD(Yiw(Yfwh writer)(fun _=>false))(fun _=>true))(functions guestAst)=true).
{ destruct writer;[exact(conj(proj1 incorporation_delete_checked)(proj1(proj2 incorporation_delete_checked)))|exact setter_incoming_checked]. }
destruct(Ygm(Yfwh writer)(fun _=>false)(fun f=>bool_decide(f=Yfwg writer)) (proj1 Origins)(proj2 Origins)(journal_body del)s en(update_body writer)C ltac:(destruct writer,del;reflexivity)ltac:(destruct writer,del;reflexivity)At ltac:(destruct writer;reflexivity))as(site&caller&Path&_& [No|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate No|].
apply bool_decide_spec in Name;subst f.
destruct(Yfwj del writer)as(Marks&Calls&Root).
assert(M:YNX(Yfwg writer)site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
pose proof(YMt _ _ _ _ _ _ Marks Calls Root C Path M)as L.
split;[|exists site,caller,args,ls,rt;auto].
destruct del,writer;try reflexivity;exfalso;refine(Yjh _ _ _ _ _ _ _ L Call);vm_compute;reflexivity.
Qed.
End QbNx.
Module QbNy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbNx QCJ QME QQq QJ QT QN QcU Qfu Qa9 Qau QR8 Qat QaJ QayG QayF Qhl QcF QnT QiN QaQ QaL QAS Qkl QUd Qbb Qaxy Qay2 SiteTracker Qae QaE QQ QZ QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfwl {F} del(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp rn off tab:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YvC s tx log ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yan s tx off tab ->Ya s(strlit "t")tab ->w2n log+YP<=w2n tab ->YCJ(QbNx.journal_body del)s log.
Proof.
intros M R Hist H N J Cap Before After Ix Slot T Floor.
destruct(Hist hp rn H N off Ix)as(r&Cell&Tr&Apart&_).
rewrite(proj2 Slot)in Cell;injection Cell as Adr.
assert(Layout:forall writer en,reached(QbNx.journal_body del)s(update_body writer)en ->if writer then YeKX en log else YeKW en log).
{ intros writer en At.
destruct(Yfwk del writer s en(proj1 M)At)as(<- &site&y&args&ls&rt&L&Call&Enter& ->).
assert(Prefix:Yak y bs pl rows n bo arr tx log builder msg fence first/\ Ya y(strlit "t")tab/\Yy8 s y hp log/\mapped y).
{ destruct del;[eapply YeVm|eapply YeVl];eassumption. }
destruct Prefix as(Ry&Ty&Frame&My).
destruct(targ(QbNx.journal_body del)s site y(Yfwg del)args ltac:(destruct del;[exact(proj2 journal_targs)|exact(proj1 journal_targs)])L Call)as(rest& ->).
pose proof(YeUH y(Yfwg del)(strlit "t")rest _ ls rt ltac:(destruct del;cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:Ya(set_locals ls(dec_clock y))(strlit "t")(Yo r)).
{ unfold Ya in*;rewrite Tc,<-Adr;exact Ty. }
destruct Ry as(top&old&fresh&warm&Lay).
pose proof Lay as(Hp&_&Max&_&BoundTx&BoundFence&BoundMsg&BoundFirst&_&_&_&TxRows&_&Gr&_).
destruct(YeL3 off Ix)as(i&spec&AtSpec&Off&_).
destruct(YFv _ _ _ i spec TxRows AtSpec)as(q&AtQ&SlotQ&_).
assert(Same:Yl y tx off=Yl s tx off).
{ rewrite<-Off;exact(YeVo s y bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ AtSpec)Frame). }
destruct SlotQ as(_&CQ);rewrite Off,Same,(proj2 Slot)in CQ;injection CQ as AQ.
assert(TrY:YaT y hp r).
{ eapply(Yfc s y hp r Tr(YbH _ _ _ _(Y8 _ _ _ _ L)) (QUd.reached_byte_order _ _ _ _(Y8 _ _ _ _ L))).
intros b len a Seg W;pose proof(YCN s hp r b len Tr Seg)as(_&_&End).
pose proof(Apart log YP b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YU in Gap;unfold YD in W;apply Frame;lia. }
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
pose proof(proj1(proj1 Gr q Member))as Ready.
assert(Eq:r=q)by(apply(Yba y hp top r q(proj1 TrY)Ready);congruence).
subst q.
assert(TrE:YaT(set_locals ls(dec_clock y))top r)by(exact(Yh6 y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready(proj2 TrY)))).
destruct del.
- exists top,r;split;[exact TrE|split;[exact Te|congruence]].
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 My)in Lookup.
destruct(Y2u vs ls rt Lookup)as(_&key&value&_&_&K&V).
exists top,r,key,value;split;[exact TrE|split;[exact Hp|split;[exact Max|split;[exact Te|]]]].
split;[exact K|split;[exact V|split;[congruence|lia]]]. }
split;[exact(Layout false)|exact(Layout true)].
Qed.
End QbNy.
Module QbNz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbNv QbNy Qb5j QaJ QaD QbME QJ QQ QG QN QT QayG Qb0z QbMD QnT QHX Qae QaL QaE Qab QU Qat Qac QKe QGH Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfwm {F} (del:bool) (start s t:state 64 F)bs pl rows n bo arr tx floor log buf address builder msg fence first ret rn prior L h old fresh warm off tab:let body:=if del then Yh guestFn_jdel else Yh guestFn_jset in mapped start ->reached QG.entry_call start body s ->Yeta s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yan s tx off tab ->Ya s(strlit "t")tab ->w2n log+YP<=w2n tab ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbQ/\ YRD t tx floor log buf address prior(w2n c) /\ Yuc t log(w2n c)(Yx1 t tx address prior).
Proof.
intros body M At Live Before End Ix Slot T Floor Run.
assert(Region:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;auto).
match goal with|- ?Goal=>enough(Choice:Goal \/False)by tauto end.
refine(Yfwa s t bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm False Live Region _).
intros hp outer members owns Group Tx Log Coverage D History.
pose proof(YeL4 s bs tx hp log buf outer members msg fence first owns off tab Group Tx Log Coverage D T Ix Slot)as Target.
assert(Good:Yx1 s tx(Yo outer)members tab hp)by(left;exists off;auto).
pose proof D as(_&_&_&_&Hp&_&J&Cap&_).
pose proof Live as(N&_&_&_&Layout&OH&_).
assert(Tables:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yfwl del s bs pl rows n bo arr tx log builder msg fence first hp rn off tab Ms Tables OH Hp N J Cap Before End Ix Slot T Floor)as Updates.
destruct(YfrR del start s(proj1 M)At)as(tab0&key&_&K&V).
pose proof Group as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Bounds tx 72 Tx)as(Low&_&Bound);destruct(Bounds log YP Log)as(LogLow&_).
left;destruct del.
- exact(YfrQ s t tx hp log buf outer members rn tab key ret Ms Bound Low LogLow End D History T K Good Target Updates Run).
- destruct(V eq_refl)as(value&Value).
destruct(Yec0 s t tx hp log buf outer members rn tab key value ret Ms Bound Low LogLow End D History T K Value Good Target Updates Run)as(stop&c&Grow&Inc&Dir&Last).
exists stop,c;exact(conj Grow(conj(or_intror Inc)(conj Dir Last))).
Qed.
End QbNz.
Module QbO0.
Import QaD Qau.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QJ QQ Qae Qad Qac QG Qau QaL QaE Qa9 Qfu QcU Qks QQq QJ2 QS1 QTA Qajr Qb07 QbNz Qb5j Qb15 Qhl QaT Qwr FirstDirectRows QME Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbh QT9 QcM QbO QaD Qb3 Qc2 QqV Qsd Qm5 Qajr QiN Qag Qb14 QcU Qvo.
Theorem Yfwn {F}(start s t:state 64 F)off tab key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->List.In off[16;48;64] ->Yan s tx off tab ->P s ->w2n log+YP<=w2n tab ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K Ioff Slot Live Floor.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yeta s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfwm true start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outerMap&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Ydo s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbQ with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yo r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y8i s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=L++(old++fresh)++warm)in*.
assert(IoG:List.In r G)by(apply in_or_app;right;exact Ir).
set(Region:=fun b len=>(b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q G/\Yo q<>Yo r/\YV q b len).
assert(Ol:owns log YP)by(unfold owns,YS,Yai,YdP,YbE,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YS,Yai,YdP,YbE;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YV q c0 k ->88<=w2n c0/\24<=k/\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcE s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YD b len x ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YP)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YS,Yai,YdP,YbE;left;left;left;split;reflexivity))as(_&_&B3).
unfold YD in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_&_&B3);unfold YD in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YS,Yai,YdP,YbE;right;split;reflexivity))as(_&_&B3).
unfold YD in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_&_&B3).
pose proof(proj2(proj1 Gr q I)log YP b len Ol Sg)as Sp.
unfold YD,YU in*;split;lia. }
assert(OutO:forall b len x,Region b len ->YD b len x ->~YE8 r x).
{ intros b len x Rg Cx(b' &n' &Sg&C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sq)]]].
- pose proof(proj2(proj1 Gr r IoG)bs 80 b' n' ltac:(unfold owns,YS,Yai,YdP,YbE;left;left;left;split;reflexivity)Sg)as Sp.
unfold YD,YU in*;lia.
- pose proof(proj2(proj1 Gr r IoG)tx 72 b' n' Otx Sg)as Sp;unfold YD,YU in*;lia.
- pose proof(proj2(proj1 Gr r IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YS,Yai,YdP,YbE;right;split;reflexivity)Sg)as Sp.
unfold YD,YU in*;lia.
- pose proof(proj2 Gr r q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YD,YU in*;lia. }
set(Q:=fun u:state 64 F=>YvC u tx log/\(forall b len x,Region b len \/(owns b len/\~(w2n log<=w2n x<w2n log+YP)) ->YD b len x ->memory u x=memory s x) /\ exists stop,Yn u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\YaT u stop r).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox&Kx&stop&Px&Ax&Sx&Trx);split;[exact(YeY9 x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yn;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(Yh6 x y stop r Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)Trw)))]]).
destruct(YecK Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)as(Ot&Kt&stop&Pt&At' &Span&Trt).
{ intros en u v Ncap OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaT en top0 r).
{ apply(Y0U en hp top0 r);[|exact(proj1 S0e)].
apply(Yfc s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(Yjz s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YD in C;lia|].
pose proof(Apl log YP b len(conj eq_refl eq_refl)Sg)as Sp;unfold YU,YD in*;lia. }
assert(Tn':Ya en(strlit "t")(Yo r))by(rewrite Ar;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YP<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbQ).
{ rewrite w2n_add_small by exact Fit1;lia. }
assert(TxCell:forall j,j+8<=72 ->Yl en tx j=Yl s tx j).
{ intros j Lo;unfold Yl.
assert(Wa:w2n(tx+n2w j)%w=w2n tx+j)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(SlotEn:Yl en tx off=Word tab).
{ rewrite TxCell;[exact(proj2 Slot)|cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
split;[|split].
- exact(proj2(YeYK en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off Ren OHen After Cc Cen Ioff ltac:(rewrite SlotEn;exact Tn)Men Run2 Cu)).
- pose proof(Ywu en u r top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x[Rg|(Owned&Away)]Cx.
+rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1&B2);exact(OldEn x B1 B2).
+rewrite(Wd x).
*apply OldEn;[pose proof(Bnd b len Owned);unfold YD in Cx;lia|exact Away].
*intros(b' &n' &Sg&C').
pose proof(proj2(proj1 Gr r IoG)b len b' n' Owned Sg)as Sp.
unfold YD,YU in*;lia.
- destruct(Yd4j en u top0 r v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct&Lt).
exists top0;split;[unfold Yn in*;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq&Wq&Wide&_);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qag.Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(destruct Dt as(_&_&_&_&_&_& (Ts2&_) &_);rewrite Ts,Ts2;reflexivity).
destruct(YeaX s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r stop Lay Gr Ne Ir Pt At' Span Gbs Gts Dom Byt(fun b len a Reg=>Kt b len a(or_introl Reg))eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt&Et).
split.
2:{ intros b len a Owned Cell Away;exact(Kt b len a(or_intror(conj Owned Away))Cell). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbO0.
Module QbO1.
Import QbNu QaD Qau.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QJ QQ Qae Qad Qac QG QaJ Qau QaL QaE Qa9 Qfu QcU Qks QcF QpN QQq QJ2 QRw QS1 QTA QZD Qajr Qb10 Qb07 QbNz Qb5j QayG Qb15 QayK Qhl QaT Qwr FirstDirectRows QME Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvo.
Theorem Yfwo {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.In off[16;48;64] ->Yan s tx off tab ->P s ->w2n log+YP<=w2n tab -> (forall hp r,Yn s hp ->Yo r=tab ->YaT s hp r ->YpU tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yde(table_arrays_at r))(table_stride r)key(Yaw r)) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yeta s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfwm false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Ydo s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbQ with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yo r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y8i s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query;rewrite<-Ar in Query.
destruct(YeYI QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia)Jl Jc N T Al At Run)as(_&_&_&_&_&_&Room&_).
set(Q:=fun u:state 64 F=>(Yak u bs pl rows n bo arr tx log builder msg fence first/\YvC u tx log) /\ exists stop r',Yn u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo r'=Yo r/\Yaw r'=Yaw r/\table_stride r'=table_stride r/\YaT u stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx&Ox) &stop&r1&Px&Ax&Sx&E1&E2&E3&Tx1&Apx).
split;[split;[exact(YgW x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(YeY9 x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(Yh6 x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold Yn;rewrite Gg;exact Px. }
destruct(YeaQ Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)as((Rt&Ot) &stop&r' &Pt&At' &Span&Ea&Eb&Es&Rd0&ApT).
{ intros en u v OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.
assert(Tre:YaT en top0 r).
{ apply(Y0U en hp top0 r);[|exact(proj1 S0e)].
apply(Yfc s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(Yjz s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YD in C;lia|].
pose proof(Apl log YP b len(conj eq_refl eq_refl)Sg)as Sp;unfold YU,YD in*;lia. }
assert(Tn':Ya en(strlit "t")(Yo r))by(rewrite Ar;exact Tn).
assert(QueryEn:YpU(Yo r)top0(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yde(table_arrays_at r))(table_stride r)key(Yaw r))by(eapply YeLO;[exact Query|exact(proj1 S0e)]).
assert(SlotEn:Yl en tx off=Word(Yo r)).
{ destruct(YeL3 off Ioff)as(i&spec&S&Off&_).
pose proof(YeVo s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ S)OldEn)as Keep.
change(Yl en tx(record_offset spec)=Yl s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=YbQ)by(rewrite w2n_add_small by exact Fit1;lia).
apply(YeY5 en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(Ydo en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(Yba en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(YeaO en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)as(stop&r1&P1&A1&S1&E1&E2&E3&T1&Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n Yy)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof Rt as(h2&o2&f2&w2&Lay2).
pose proof Lay2 as(_&_&_&_&_&_&_&_&Gb2&Gt2&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Gb1&Gt1&_).
assert(Tr:Ya s(strlit "t")(Yo r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(Yec1 QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(YeaX s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt Kt Ea Eb Es Rd ApT)as(_&Et).
split.
2:{ exact(YfwY QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbO1.
Module QbO2.
Import QaD Qau.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbO1 Qwr Qb9r QN QT QJ QQ QG QZ QU Qaz QaE Qat QaL QayF QaT QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvo.
Theorem Yfwp {F}(start s t:state 64 F)tab value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->Yan s tx 64 tab ->w2n log+YP<=w2n tab ->P s ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a).
Proof.
intros P M Before Low After At Run T K V Slot Floor Live.
refine(Yfwo start s t 64 tab(YE bs)value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M ltac:(lia)Low Before After At Run T K V ltac:(cbn;tauto)Slot Live Floor _).
intros hp r Hp Adr Tr.
destruct Live as(_& (_&_&_&_&_& (top&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
pose proof(Ydo s hp top Hp H)as Eq;subst top.
destruct(YFv _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yl s tx 64=Word(Yo q))in Val;rewrite(proj2 Slot)in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(Yba s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;rewrite<-Adr.
apply(Yf41 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Iq).
change(Yaw r=52)in Width;lia.
Qed.
End QbO2.
Module QbO3.
Import QaD Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFa QZ QT QU QME QwW Qvo QgJ QaE QaL QQ QbO0 Qk2 Qaf Qaq QbME QJ QayF QN QG Qaz QaT QbO2 QaA QanS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Lemma Yfwq {F}(u:state 64 F)f arg rest b ls rt key:code u=Yi ->f=strlit "jset" \/f=strlit "jdel" ->Ya u(strlit "k")key ->QJ.entry_call u f(arg::Var Local(strlit "k")::rest)b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "key")key.
Proof.
intros C Kind K(vs&A&L&_).
cbn[extra.OPT_MMAP]in A.
destruct(eval u arg)as[v|];[|discriminate].
unfold Ya in K;cbn[eval]in A;rewrite K in A.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in A;[|discriminate];injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(S:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
destruct Kind as[->| ->];[rewrite S in L|rewrite D in L].
all:destruct(_&&_)%bool eqn:Sh in L;[injection L as _<- _|discriminate L].
all:apply andb_true_iff in Sh as(_&R);apply bool_decide_spec in R.
all:repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
all:match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yfwr:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]).
Theorem Yfws {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let args:=Yfwr::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let P:=fun s=>YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YE bs) -> (forall tab,Yl u tx 64=Word tab ->w2n log+YP<=w2n tab) ->P u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory u a).
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVt u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfwq u f Yfwr rest b ls rt _ C Kind Key En)as K.
destruct(YFv _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&_& (Dom&_) &_).
set(en:=set_locals ls(dec_clock u))in*.
assert(SlotE:Yan en tx 64 tab)by exact(conj Dom Slot).
pose proof(Yc2 u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Back:P z ->P(empty_locals(set_locals(locals u)z)))by exact(Yc2 z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl).
assert(Post:P z/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory z a=memory en a));[|exact(conj(Back(proj1 Post))(proj2 Post))].
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qk2.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVv)as ->.
destruct(YfrR false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
exact(Yfwp start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M Before Low After Visit Body T K V SlotE(Floor tab Slot)Inp).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVw)as ->.
exact(Yfwn start en z 64 tab(YE bs)v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M ltac:(lia)Low Before After Visit Body T K ltac:(cbn;tauto)SlotE Inp(Floor tab Slot)).
Qed.
End QbO3.
Module QbO4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Qb8k QFa QbNt QbO3 Qas QU Qb3 QME QwW Qvo QgJ QaE QQ Qk2 Qaf Qaq QbME QJ QN QG Qaz QaA QanS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem Yfwt {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet stop:let args:=Yfwr::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in let owns:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=lower ->Ya u(strlit "k")(YE bs) ->YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site builder owns G M At Kind Before After IdxLo FloorLo Key Rows Pair Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVt u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfwq u f Yfwr rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yc2 u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
pose proof(Yf0N u en bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl Pair)as Pe.
apply(Yf0N z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl).
refine(YfwX start en z bs pl rows n bo arr tx log buf cell dir lower msg fence first packet stop floor kbuf address lo L tab v M Pe Inp Before After IdxLo FloorLo Slot T K _).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qk2.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVv)as ->.
destruct(YfrR false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVw)as ->.
right;exact(conj Visit Body).
Qed.
End QbO4.
Module QbO5.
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
Import Qb9k Qb9Z Qb9s Qwr QTo Qvo QaE Qbe QN Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YD2 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let buf:=YE bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros buf Low High After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(Yf42 s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia)I)as Away.
apply W;fold buf in Away;lia. }
assert(Pt:Yn t hp)by(unfold Yn;now rewrite G).
destruct(YeaU s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Ydo t hp top Pt(proj1 New))as E;subst top.
refine(Yf31 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf3r s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbO5.
Module QbO6.
Import Qb9Y QbNp QbO4 Qb8k Qas Qb3 QbO QaD Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbt Qbf QaB QFa QbO5 QbIo QbFi QbO3 QeS QZ QT QU Qyx Qeu Qwr Qvo Qaa QnC QC5 QgJ QaE QQ Qba Qax Qac QJV Qk2 QJ Qab QY QN SiteTracker QG Qaz Qbz QIJ Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet last in let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in G s ->G t.
Theorem Yfwu {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret:let P:=fun s=>YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YAC e ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) -> (forall tab,Yl e tx 64=Word tab ->w2n log+YP<=w2n tab) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->P t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory e a).
Proof.
intros P M0 At(Early&_)KeyGap After Sk Floor So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YGf(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YD2 e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e x2).
{ intros buf cell dir lower packet last ->IdxLo FloorLo owns Inv Pair.
refine(Yf2z e x2 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns(YE bs)52 M Pair R ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Early)_(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W).
exists(YE bs),64;split;[left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity|lia]. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yl x2 tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab S;apply Floor;unfold Yl in*;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>P u/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e u/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory u a=memory e a)).
assert(Move:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Eq(R0&PairX&Cells);split;[exact(Yc2 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After Eq R0)|].
split.
- intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
exact(Yf0N x y bs pl rows n bo arr tx log buf cell dir msg fence first lower owns Eq(PairX buf cell dir lower packet last E IdxLo FloorLo Pair)).
- intros b len a Rg Cell Away Gap;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);exact(Cells b len a Rg Cell Away Gap). }
lazymatch goal with|- P ?st/\ _=>change(Post st)end.
eapply(Move t2);[reflexivity|].
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- destruct(Yfws start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before Low After K2 F2 R2 Ey)as(Done&Cells).
split;[exact Done|split;[|intros b len a Rg Cell Away Gap;exact(eq_trans(Cells b len a Rg Cell Away)(W a Gap))]].
intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
exact(Yfwt start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After IdxLo FloorLo K2 R2 I2 Ey).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTd _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YxN x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yac;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,Yl x5 tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab S;apply F2;unfold Yl in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
destruct(Yfws start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before Low After K5 F5 R5 Rest)as(Done&Cells).
+split;[exact Done|split].
{ intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
assert(P2:Yn x2 h).
{ unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:Yn x5 stop)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(M2:mapped x2)by exact(path_mapped _ _ _ _ M(Y8 _ _ _ _ L2)).
assert(I5:Inv x5).
{ refine(YfwS x2 x5 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns h stop M2 I2 P2 P5 _ ltac:(lia)Before After IdxLo FloorLo _ _ _ _ _(eq_trans D5 D4') (eq_trans B5 B4) (fun a B _=>Keep a B)).
- unfold stop,Yac;apply aligned_align.
- left;left;left;unfold YbE;right;right;right;left;right;split;reflexivity.
- apply RestG;discriminate.
- apply RestG;discriminate.
- apply RestG;discriminate.
- intros[];apply RestG;discriminate. }
exact(Yfwt start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After IdxLo FloorLo K5 R5 I5 Rest). }
intros b len a Rg Cell Away Gap.
rewrite(Cells b len a Rg Cell Away),<-(W a Gap);apply Keep.
pose proof(Bnd b len Rg);unfold YD in Cell;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbO6.
Module QbO7.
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
Import Qby QQ ProtectedGlobal Qae.
Import Qaj Qdx Qbo Qbk Qaq Qac.
Import Qfz SiteTracker.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->Yhc root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem Y1j:Yfm Yqe allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaX r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\mapped u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Mu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Mu&Du&Bu&Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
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
split;[exact Mt|].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D&B);apply(Get t D B).
eapply(ProofBatch0063.Qfz.Ydgm root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;repeat split;try reflexivity;try exact Init;apply mapped_start.
- exact E.
- exact Flow.
Qed.
End effect_proof.
Import QbNp QbO6 Qb8k Qb5 QbO QaE QtD Qab.
Lemma Yfwv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros M Before After Dom Byte Keys Index Words buf cell dir floor packet stop ->IdxLo FloorLo owns G Pair.
pose proof(proj1 Pair)as(hp&_&_&_&H&A&Max&_).
refine(YfwS s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp M Pair H _ A(conj(N.le_refl _)Max)Before After IdxLo FloorLo _ _ _ _ _ Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- left;left;left;unfold YbE;right;right;right;left;right;split;reflexivity.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros[];[exact Index|apply Keys;cbn;tauto].
- intros a Bound _;apply Words;exact(N.le_trans _ _ _ Bound Max).
Qed.
Lemma Yfww {F}(x y z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let P:=beacon_pair_step bs pl rows n bo arr tx log builder msg fence first(F:=F)in P x y ->P y z ->P x z.
Proof.
intros P A B buf cell dir floor packet stop E I L owns G Pair.
exact(B buf cell dir floor packet stop E I L(A buf cell dir floor packet stop E I L Pair)).
Qed.
Lemma Yfwx {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yj y=Yj x ->beacon_pair_step bs pl rows n bo arr tx log builder msg fence first x y.
Proof.
intros Frame buf cell dir floor packet stop E I L owns G Pair.
exact(Yf0N x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Frame Pair).
Qed.
End QbO7.
Module QbO8.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QQV Qao1 QnG QT QrM QCJ QdG Qkm Qaq Qab QN SiteTracker.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.
Definition YIj f:=List.existsb(fun n=>bool_decide(f=n)) (List.map strlit["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"]).
Definition Yfwy:=YvV(strlit "v").
Definition Yfwz:=Eval vm_compute in match first_mark_before_call Yfwy(strlit "get_storage") (Yh guestFn_op_sload)with Some p=>p|None=>Skip end.
Local Example before_storage_checked:contextual_prefix_check(fun _=>false)Yfwy YIj(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfx0 {F}(h x:state 64 F)(P:state 64 F->Prop)site args:code h=Yi ->P(Yj h) ->YlE(Yh guestFn_op_sload)h P YIj ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->P(Yj x) /\site=Yfwz.
Proof.
intros C Init Calls At Here.
destruct(YsW Yfwy(strlit "get_storage") (Yh guestFn_op_sload)Yfwz h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Y70 _ h P(fun _=>false)Yfwy YIj _ _ _ _ C ltac:(intros p Bad;discriminate)Calls Prefix before_storage_checked(lr0 _ _)Init)as Ready.
unfold Yfwz in Rest.
apply Yfy in Rest;destruct Rest as[[-> ->]|(b&ls&rt&v&u&_&_&_&_&Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(Yjh _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbO8.
Module QbO9.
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
Import QaD Qb9k Qb9Z QJ2 Qwr QTo Qvo QaE QeR Qbe QbO QaJ QN Qau Qat Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfx1 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a(buf:word 64):Yak s bs pl rows n bo arr tx log builder msg fence first ->88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n buf \/w2n buf+32<=w2n a.
Proof.
intros(hp&old&fresh&warm&Layout)Low BsBuf Log Tx Fp.
change(Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&_&TxEnd&Fence&_&_&_&_&_&_&_&Group&_).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YD in*;try lia.
assert(Away:YU(n2w 88) (w2n bs+80-88)b len);[|unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- destruct(Ext h os fs ws Lay)as(G&_);exact(proj2(proj1 G r I)_ _ b len Buf Seg).
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y8i s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)_ _ b len Buf Seg).
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yo r) /\YaT s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
unfold YU;change(w2n(n2w 88:word 64))with 88;left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Y5j {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L(buf:word 64):88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)32 ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Low High Before After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(Yfx1 s bs pl rows n bo arr tx log builder msg fence first kbuf a buf RM Low High Before ltac:(lia)I)as Away.
exact(W a Away). }
assert(Pt:Yn t hp)by(unfold Yn;now rewrite G).
destruct(YeaU s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Ydo t hp top Pt(proj1 New))as E;subst top.
refine(Yf31 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf3r s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbO9.
Module QbOA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qio Qbm QZ Qaa QaL QeR Qba QtJ QcF QaJ QN Qau Qat Qaz Qae QbE Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yfx2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr(kb:word 64):Yak s bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n Yy -> (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a) ->Yfv s bs addr ->Yfv t bs addr.
Proof.
intros(h&old&fresh&warm&Layout)K88 Fit(Lo&End)Gl Dom Byte W.
pose proof Layout as(H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Keep:forall hp q,Yn s hp ->Yan s bs 72(Yo q) ->YaT s hp q ->Yn t hp/\Yan t bs 72(Yo q) /\YaT t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Yba s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yl s bs 72=Word(Yo actual))in Cell;congruence).
subst q;split;[unfold Yn;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yfc s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(YuH s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YD,YU in*;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
End QbOA.
Module QbOB.
Import QZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qju QbNn QbO9 Qb9Y QMm QbNm QA1 QbOA QbO5 Qas QZ Qvo Qaa QaE QQ Qwm Qba QnJ Qbe QtJ QN Qaz QdB Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma Yfx3(s t:state 64 F)(kb:word 64):mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)YeE=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf2z s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32 M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(left;lia)_ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(Yic s t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply W;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_[_[_[[_ Key]_]]]]];try rewrite Yq by lia;try lia.
specialize(Key kb KH);lia.
Qed.
  Lemma Yfx4(x y:state 64 F)prior kbuf address lo items(kb:word 64):let builder:=BuilderKeyBuffer buf in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped x ->G x ->R x ->FLOOKUP(globals head)YeE=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/Yeh x y(w2n kb)32 \/Yeh x y(w2n(YE bs))52) ->G y/\R y/\ (forall addr,Yfv x bs addr ->Yfv y bs addr) /\ forall ws cache,YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbV y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n Yy ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y/\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M(conj Gl(conj D(conj B H)))Gx).
- exact(YzW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After(conj Gl(conj D(conj B H)))Rx).
- exact(Yfx3 x y kb M Gx PL KH K88 ltac:(lia)Before ltac:(lia)O BA Low Gl D B H).
- exact(Y5j x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)Before After Gl D B H Rx).
- exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia)O BA Low Gl D B H).
- exact(YD2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(Yfx2 x y bs pl rows n bo arr tx log builder msg fence first addr kb(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)K88 ltac:(lia)Order Gl D B W).
- intros ws cache C;exact(YfZT x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia)Order Gl D B W).
Qed.
End Getter.
End QbOB.
Module QbOC.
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
Import QaD Qb9Z Qb90 Qbm Q0I Qae1 Qdq QZ QT QU Qwr QuP QQ QcF Qae2 Qs2 QNP Qb8x Qbh QaJ QaR QN Qau Qat QsA QaT Qy6 Qae Qa9 QbE Qa0 QcU.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
  Definition warm_binding {F}(s:state 64 F)msg r:Prop:=Yl s msg 152=Word(Yo r) \/Yl s msg 160=Word(Yo r).
Lemma Yfx5 {F}(s:state 64 F)msg r:warm_binding s msg r ->exists spec,List.In spec message_access_rows/\Yl s msg(record_offset spec)=Word(Yo r).
Proof.
intros[A|K].
- exists(Build_record_table 152 20 24 4);split;[now left|exact A].
- exists(Build_record_table 160 52 56 4);split;[right;now left|exact K].
Qed.
  Import QpN QKw.
Definition Yfx6 r hp key:=YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) \/YpU(Yo r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r)key(Yaw r).
Theorem Yfx7 {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->Yfx6 r hp key ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ Yf30 s t tx hp/\exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run.
pose proof(Ydo s hp h0 H Ptr)as E;subst h0.
destruct(Yfx5 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybv s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Yba s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Ylk s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf30 s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YY2 off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybv s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Yba s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yo r<>Yo q)by(intro Bad;exact(Yf16(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(YfV _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YqA s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,Ydn t top owns(front++Yd7 r arrays::post) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ assert(Cases:YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order)).
{ destruct Q as[Regular|Resident].
- exact(YdF1 s t hp r key(Word value)ret Row H A Max Regular M ArgD Key Val Run).
- exact(YeIx s t hp r key value ret Row H A Max Resident M ArgD Key Val Run). }
destruct Cases as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(Yd7 r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(Ysp _ _ _ _ Same(proj1 Span))as New.
exact(YdEd s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Ydo t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdEf s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YEl s t ret M Run)as Gl.
exists top,old,fresh,(pre++Yd7 r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YYc t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++Yd7 r arrays::post))with(front++Yd7 r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem Yfx8 {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ Yf30 s t tx hp/\exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros B T F0 M Tables Slot Row H Q ArgD Key Val Run.
exact(Yfx7 s t bs tx msg fence first r hp key value ret owns B T F0 M Tables Slot Row H(or_introl Q)ArgD Key Val Run).
Qed.
End QbOC.
Module QbOD.
Import Qb8q.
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
Import asm.
Import QaD QbV Qb9Y QA1 QbOC Qbm Qb5 Qas Qdq QZ QT Qa4 QU Qb3 Qwr Qaa QQ QnJ QBC Qbi QbO QcF Qs2 Qb8x Qbh QaJ QN Qau Qat Qyq Qy6 Qae Qa9 QdB QbE Qa0 QcU QcC QH0.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yfx9 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)BL DirLo IxLo TxLo Slot Tr Hs Q T K V Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yfx8 s t bs tx msg fence first r hp key value ret owns BsO TxO FenceO M(proj1 Pair)Slot Tr Hs Q T K V Run)as(Post&Words&_&top&Hst&Grow).
pose proof Pair as((h0&old&fresh&warm&Ptr&A&Lim&BsTx&TxEnd&FM&MF&FH&Bs&Ts&L1&L2&L3&GrL&ND&Bounds) &Cat&P&h&st&H&Nx&Rst&Upper).
assert(h0=hp)by exact(Ydo s hp h0 Hs Ptr);subst h0.
pose proof(w2n_lt hp)as Hdim.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Names:forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)).
{ intros flag;exact(YbU(Yag flag)_(YbM _ 10)(Yh guestFn_htab_set)ltac:(destruct flag;vm_compute;reflexivity)s t _(proj1 M)Run). }
pose proof(YbU(strlit "bal_accounts")_(YbM _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run)as Ac.
pose proof(Ylk s t hp r key value ret(proj1 Tr)Hs Lim M T K V Run)as Keep.
assert(Ir:List.In r warm).
{ destruct(Yfx5 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybv s msg _ _ spec L3 Member)as(pre&item&post&Eq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(I:List.In item warm)by(rewrite Eq;apply in_elt).
assert(item=r)by exact(Yba s hp hp item r(proj1(proj1 GrL item(in_or_app _ _ _(or_intror I))))(proj1 Tr)(eq_sym Di)).
congruence. }
assert(Early:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a).
{ pose proof(Yxf s msg warm L3(proj1 Warm0)(proj2 Warm0)r Ir)as Low.
pose proof(Bounds bs 80 BsO).
intros a L U;apply(Keep bs(w2n fence-w2n bs)a);try lia;[|unfold YD;lia].
apply(proj1(YfV(fun b len=>b=bs/\len=w2n fence-w2n bs)r));[|split;reflexivity].
intros b len c k0[-> ->]Seg;pose proof(Ymk s hp r c k0(proj1 Tr)Seg);unfold YU;lia. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybl s hp q)by(intros q I;exact(proj1(proj1 GrL q(in_or_app _ _ _(or_introl I))))).
assert(Bt:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|exact(conj Dom(fun a=>Words bs 80 a BsO))|exact L1].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|exact(conj Dom(fun a=>Words tx 72 a TxO))|exact L2].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Peers:forall q,List.In q(old++fresh) ->forall b len a,YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q I b len a Seg C.
pose proof(Yf16 _ _ q r ND I Ir)as Ne.
pose proof(proj2 GrL r q(in_or_app _ _ _(or_intror Ir))(in_or_app _ _ _(or_introl I)) (not_eq_sym Ne))as Peer.
destruct(Ready q I)as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(YfV _ _)Peer b len Seg)C). }
split.
2:{ split.
+split.
*apply(Ysb s t msg ltac:(lia));[|exact Warm0].
intros x CellX;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YD in*;lia].
*apply(Yic s t tx Fields).
intros q J;pose proof(Yf0H q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YD;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as Ppl.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0l head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
}
split;[exact Post|split].
- exact(Yf2w s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst Grow ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready Peers).
- assert(h=hp)by(unfold Yn in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:YaB t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes st)_ Live Grow W eq_refl Dom Be).
intros b len a Seg C;destruct(Ydw s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YD in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
assert(Rv:forall q,List.In q(old++fresh) ->Ybl t top q).
{ intros q I;exact(proj1(proj1(YlZ s t hp top owns(old++fresh) (YDc s hp owns _ _(fun x J=>in_or_app _ _ _(or_introl J))GrL)Grow Dom Be(fun x b len a J=>Peers x J b len a))q I)). }
assert(old'=old)by(apply(YtW t hp' top bs _ old' old B' Bt);intros q I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(YtW t hp' top tx _ fresh' fresh T' Tt);intros q I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End QbOD.
Module QbOE.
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
Import QaD Qb9V Qb9Z QbOC QT Qa4 QU Qve Qwr Qvo QaE QnT QQ Qij Qb8x QN Qau Qat Qy6 Qae Qa9 QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfxA {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yh guestFn_htab_set,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbU _ _(@Yoh F key) (Yh guestFn_htab_set)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Lemma YfxB {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:mapped s ->w2n log+YP<=w2n tx ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->Yfx6 r hp key ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yfx7 s t bs tx msg fence first r hp key value ret O BsR TxR MsgR M Tables Slot Tr H Q T K V Run)as(Own&Keep&Mutable&stop&Ptr&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Ydo t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf31 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf12 t stop _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfxA s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
Lemma YfxC {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:mapped s ->w2n log+YP<=w2n tx ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
exact(YfxB s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret M After Rows Slot Tr H(or_introl Q)T K V Run).
Qed.
End QbOE.
Module QbOF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbm QZ QT QU QRs QaL QeR QQ QtJ QcF Qb8x QaJ QN Qat QbE QajK QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfxD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r warm ->Yfv s bs addr ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfv t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Block&_&_&Gr&ND&_).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R&Apart).
assert(Peer:forall q,YaT s hp q ->Yan s bs 72(Yo q) ->Yau(YV q)r).
{ intros q Row Slot.
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;now left).
destruct(Ybv s bs _ old YaL Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yo actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(Yf16 _ _ _ _ ND Io I(eq_sym Eq)). }
destruct Key as[(Idx&Lo&Hi)|Heap].
- left;split;[|auto].
exact(Ydap s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret RM Idx H R Apart Peer M T K V Run).
- right;exact(Ydat s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Heap H R Apart Peer M T K V Run).
Qed.
End QbOF.
Module QbOG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO Qio Qbm QZ QU Qaa QRs QaL QQ Qba Qbe QtJ QgY Qab QcF QaJ QN Qau Qat Qaz QaT Qae QbE Q4W Qa0 Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YfxE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n(YE bs))52 ->Yfv s bs addr ->Yfv t bs addr.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds) (Lo&End)Gl Dom Byte W.
assert(Keep:forall hp q,Yn s hp ->Yan s bs 72(Yo q) ->YaT s hp q ->Yn t hp/\Yan t bs 72(Yo q) /\YaT t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Yba s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yl s bs 72=Word(Yo actual))in Cell;congruence).
subst q;split;[unfold Yn;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite W;[exact(proj2 Slot)|]].
left;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yfc s t hp actual Row Dom Byte).
intros b len a Seg[L U].
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YU in Away;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
Lemma YfxF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfv s bs addr ->mapped s ->Ya s(strlit "k")key ->evaluate(Yep 24 "k",s)=(None,t) ->Yfv t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct C as[(Linked&Lo&Hi)|C].
- left;split;[|auto].
exact(Ydar s t bs pl rows n bo arr tx log builder msg fence first row "k" key G Linked Member M Key Run).
- right.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row) "k" tx(Yo item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(YDU fin t _ _ Exit).
exact(Ydau en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YDU s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QbOG.
Module Q9L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QaD Qbf QaB Qml QcD QD4 QYN Qju QZ QT QU Qbg Qeu Qbk QQJ Qul QeR QQ QcZ Qba Qhl Qbe Qax Qac QbX Qab Qaj Qac6 Q7M QN Qau Qat Qaz QaT Qae Qak Qa0 QcU Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Lemma YfxG {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YbV s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq D B;refine(YzN ws row kb bs pl rows n bo arr tx log builder msg fence first s t _ _ D B _).
- intros k _;now rewrite(f_equal snd Eq:globals t=globals s).
- now rewrite(f_equal snd Eq:globals t=globals s).
- intros q _;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Y68 {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Yeh x y(w2n(YE bs))52 ->YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &Clear&Gap&hp&old&fresh&warm&Layout&Sep) (Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yjd x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YD,YU in*;apply W;lia.
- split;[exact Clear|split;[exact Gap|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yn y hp)by(unfold Yn;rewrite G;exact P).
refine(Ysg x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YD in C;try lia.
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YU in Away;lia.
Qed.
Lemma YfxH {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:YbV s ws row kb bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(Yep 40 "k",s)=(None,t) ->YbV t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp&item&Ptr&Slot&Row&Size&Older)M K Run.
pose proof Prefix as(_&_&_&h&old&fresh&warm& (H&Al&Limit&_&_&_&_&_&_&TG&_) &_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ymj s t 40 "k" tx(Yo item)buf(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx 40=Word(Yo item))by(change(Yl(Yj en)tx 40=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
refine(YcV fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(Yfvk en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret(YcV s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Member Field(YiZ s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem YfxI {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in YbV s ws row kb bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YbV t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof Prefix as(_&_&_&hp&_&_&_& (Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YfxG s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YfxG s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:Ygz en tx buf)by(apply(Yx2 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Y68 entry z ws row kb bs pl rows n bo arr tx log builder msg fence first(YcV en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre) (conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfxH u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf(YcV z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck)Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YfxG mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End Q9L.
Module QbOH.
Import QC5.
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
Import list.
Import QbNn QbNm QA1 Qup QFa QbO5 QbOD QbOE Qas QEo QjU Qb2 QZ QT QEW Qx5 Qeu FirstDirectRows QwW QFl Qvo Qap QaE QJy QQ Qba Qhl Qax QaC Qab Qbv QaJ QN Qat Qaz Qbz QIJ QaT Qy6 Qa9 QaA.
Import QbOF QbOG QbA4 QtJ Qju Qml QD4 Q9L Qs2 Qau QaD QbO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma YfxJ {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) -> (forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\ G t/\R t/\ (forall addr,Yfv c bs addr ->Yfv t bs addr) /\ forall ws cache kb,YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCn in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBt c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbP _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeXK x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yo b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yo b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y82 x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)by exact(YgW z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YWl e hp fl ev msg old fresh warm a b _ Wm Gr(Yi5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(Yc2 z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yl e msg 160=Word(Yo b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YMH(Yo b)(array_order(table_arrays_at b))(Yde(table_arrays_at b)) (YE bs)hp(Yaw b)).
{ destruct WarmOrder as(A&B).
unfold load_table in B;unfold Yl in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(Yo b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(Yj(YcX c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbE;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(memory u2 ptr=memory c ptr).
rewrite(Ylk e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top(proj1(YfV _ _)Sep _ _ Own)ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(Yfx9 head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge Before Low ltac:(lia)ltac:(lia) (or_intror Field)Tb2 Hp Q T K V Run2).
- split;[|split].
+apply(Yc2 u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(YfxC e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry(or_intror Field)Tb2 Hp Q T K V Run2).
+intros addr Key.
pose proof(YfxE c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yi7 c c1 bs addr eq_refl Key))as Kz.
apply(Yi7 u2 _ bs addr Final).
exact(YfxD e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2 Layout ltac:(rewrite Warm;right;now left) (Yi7 z1 e bs addr eq_refl Kz)Me T K V Run2).
+intros ws cache kb Prefix.
pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
apply(YcV u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(Yfvk e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp _ _ v2(YcV z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) (or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.
End QbOH.
Module QbOI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QD4 Qju QMm QA1 QbIl Qup QbO8 QbOB QbIm QFa QbIn QbOH Qas QT Qa4 Qx5 QwW QD2 Qvo Qaa Qap QgJ QaE QdG QdJ QQ Qba Qbe QtJ QbA4 Qac Qkr Qaq QJ Qab QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfxK {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YIj f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->G x ->R x ->FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y/\R y/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\ (forall addr,Yfv x bs addr ->Yfv y bs addr) /\ forall ws cache,YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbV y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YIj in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Y8S h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
destruct(YfxJ head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run)as(Warm&Gy&Ry&Key&Cache).
split.
- exact(eq_trans(YbU(strlit "ev")_(YbM _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia)Up)|split]]].
+intros addr K;exact(Key addr(Yi7 x c bs addr eq_refl K)).
+intros ws cache K;exact(Cache ws cache kb(YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/Yeh x y(w2n kb)32 \/Yeh x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YSx x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxe guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En QD2.charge_lookup)as ->.
destruct(YKq c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
destruct(Yfx4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy&Ry&Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.
Theorem YfxL {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->G h ->R h ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->G x/\R x/\YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yfv h bs addr ->Yfv x bs addr) /\site=Yfwz/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\ YbV u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yfv h bs addr ->Yfv u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(E&Gu&Ru&Sl&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(Yc2 u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[exact(YcV u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yi7 u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj(fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:YlE(Yh guestFn_op_sload)h P YIj).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Gu&Ru&Sl&Cu&K).
destruct(YfxK head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low Visit Call Allowed En Run E(All q u Visit)Gu Ru)as(Ez&Gz&Rz&Wz&Kz&Cz).
apply(Move z(Yj z)eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite(Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(Yfx0 h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Calls At Here)as(End&Shape).
destruct(Move(Yj x)x eq_refl End)as(_&Gx&Rx&Sl&Cx&Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End QbOI.
Module QbOJ.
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
Import list.
Import QC5 QVo QbO8 QbFk QeS QZ QT QU QCJ QD2 Qaa Qap QpM QQ Qkm Qaq QJ QjJ QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YfxM {F}(h x:state 64 F)ev cm target kb:mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sload)h Yfwz x ->Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(Yuu ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sload body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeW5 h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply Ymr in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YdW in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeW7 x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yl x3 ev 112=Word cm).
{ unfold Yl;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yl x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite Yq by lia;reflexivity).
unfold Yl;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply Ymr in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YfZi x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YF3=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>rewrite(YjI(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.
Lemma YfxN {F}(x:state 64 F)target args p ls rt:code x=Yi ->Ya x(strlit "target")target ->YJ Yfwz(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->p=Ygf/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_<-] (vs&A&L&_).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QbOJ.
