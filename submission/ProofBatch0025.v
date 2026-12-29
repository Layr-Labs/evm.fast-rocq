From Candidate Require Import ProofBatch0023 ProofBatch0000 ProofBatch0021 ProofBatch0007 ProofBatch0012 ProofBatch0018 ProofBatch0024 ProofBatch0002 ProofBatch0013 ProofBatch0004 ProofBatch0006 ProofBatch0003 ProofBatch0014 ProofBatch0001 ProofBatch0009 ProofBatch0005 ProofBatch0010 ProofBatch0008 ProofBatch0020 ProofBatch0019.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.

Module QqD.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qah QN QbX QT.
Open Scope N_scope.
Definition Yb2N k:=map fst(filter(fun item=>negb(keeps_key k(fun _=>true) (fst(snd(snd item))))) (functions guestAst)).
Example writer_lists:
(Yb2N(strlit "heap_ptr"),Yb2N(strlit "frame_mem_ptr"),Yb2N(strlit "scratch_ptr"))=
(map strlit["mem_init";"alloc";"heap_release"],map strlit["mem_init";"frame_mem_alloc";"frame_mem_release"],
map strlit["mem_init";"scratch_alloc";"scratch_release"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma Yb2O k f ps body rt:
FLOOKUP Yi f=Some(ps,(body,rt)) ->List.In f(Yb2N k) \/keeps_key k(fun _=>true)body=true.
Proof.
intro L;destruct(keeps_key k(fun _=>true)body)eqn:K;[right;reflexivity|left].
unfold Yb2N;apply in_map_iff;exists(f,(ps,(body,rt)));split;[reflexivity|apply filter_In;split;[|cbn[fst snd];rewrite K;reflexivity]].
unfold Yi in L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(alist.ALOOKUP _ _)as[x|]eqn:A;[|discriminate].
injection L as ->;apply alist.ALOOKUP_In in A;apply List.in_rev in A;exact A.
Qed.
End QqD.

Module Qao.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD.
Definition YN(p:prog 64)f args:=match p with
|Call _ g xs|DecCall _ _ g xs _=>g=f/\xs=args|_=>False end.
Definition Yb2P {F} p(s:state 64 F)q u:=exists f args ls sh,
List.In f Yb21/\YN p f args/\entry_call s f args q ls sh/\u=set_locals ls(dec_clock s).
Local Opaque Yi evaluate Yb2N.
Lemma Yb2Q f ps q rt:FLOOKUP Yi f=Some(ps,(q,rt)) ->
List.In f Yb21 \/YhI q=true.
Proof.
intro D;destruct(Yb2O(strlit "heap_ptr")f ps q rt D)as[Writer|Safe];[left|right;exact Safe].
pose proof(f_equal(fun z=>fst(fst z))writer_lists)as H;cbn[fst]in H;rewrite H in Writer;exact Writer.
Qed.
Lemma Yb2R {F} p(s:state 64 F)q f args ls sh:
YN p f args ->entry_call s f args q ls sh ->code s=Yi ->
YhI q=true \/Yb2P p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
destruct(Yb2Q _ _ _ _ D)as[Writer|Normal];[right;exists f,args,ls,sh;auto|auto].
Qed.
Lemma Yb2S {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->YhI p=true ->
YhI q=true \/Yb2P p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q];cbn[YhI keeps_key]in Q.
all:try solve[left;apply andb_true_iff in Q;tauto|left;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply Yb2R;[split;reflexivity|exact H|exact C].
- eapply Yb2R;[split;reflexivity|exact H|exact C].
- left;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Lemma YOE {F} root(start:state 64 F)p s:reached root start p s ->base_addr s=base_addr start.
Proof.
intro Path;induction Path;[reflexivity|];rewrite<-IHPath;destruct H;try reflexivity.
all:match goal with R:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))end.
Qed.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis C:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YTD root start lower.
Lemma Yb2T p s q u:reached root start p s ->Yb2P p s q u ->Yb26 lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here& (vs&Args&L&Clock) & ->).
pose proof(YP _ _ C _ _ Site)as Code;pose proof L as Lookup;rewrite Code in Lookup.
refine(Yb2M lower f vs q ls sh(dec_clock s)In Lookup Code(eq_trans(YOE _ _ _ _ Site)Base)_).
intros Low ->w M;refine(Releases p s args q ls sh w Site _ _ _ M).
- destruct p;exact Here.
- change(lower<=clock s-1)in Low;lia.
- exists vs;auto.
Qed.
Theorem Yv5 x:reached root start(fst x)(snd x) ->YhI(fst x)=true ->Yb26 lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YP _ _ C _ _ Site)as Code;apply(Yb2E lower p s Code Normal).
intros q u Edge;destruct(Yb2S p s q u Edge Code Normal)as[Safe|W].
- exact(IH(q,u)(YL9 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Yb2T _ _ _ _ Site W).
Qed.
End Post.
End Qao.

Module Qck.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax Qao.

Section incoming.
Variable marked:prog 64->bool.
Variable allowed_parent:prog 64->bool.
Variable allowed_call:funname->bool.
Definition YiZ(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>marked a||marked b
|Dec _ _ _ a|DecCall _ _ _ _ a=>marked a
|While _ a=>marked a||marked p
|Call(Some(_,Some(_,(_,a))))_ _=>marked a
|_=>false end.
Definition YhU(p:prog 64):=YiZ p&&negb(allowed_parent p).
Definition YqF(d:funname*(list(varname*shape)*(prog 64*shape))):=
negb(marked(fst(snd(snd d)))) ||allowed_call(fst d).
Hypothesis declarations:forallb YqF(functions guestAst)=true.
Hypothesis parents:forallb(YaG YhU(fun _=>true))(functions guestAst)=true.
Lemma Yb2U fs f ps q sh:forallb YqF fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof.
intros Checks D B;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checks;specialize(Checks _ V).
unfold YqF in Checks;cbn[fst snd]in Checks;rewrite B in Checks;exact Checks.
Qed.
Lemma Yb2V f ps q sh:FLOOKUP Yi f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof. exact(Yb2U(functions guestAst)f ps q sh declarations). Qed.
Local Opaque guestAst Yi.
Lemma Yb2W {F} (s:state 64 F)f args b ls rt:code s=Yi ->
entry_call s f args b ls rt ->marked b=true ->allowed_call f=true.
Proof.
intros C(vs&A&L&Tick)B;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yb2V f ps q sh D B).
Qed.
Local Opaque Yi.
Theorem Yf8 {F} root(start s:state 64 F)q:
code start=Yi ->excludes_site YhU(fun _=>true)root=true ->marked root=false ->
reached root start q s ->marked q=true ->
exists p u,reached root start p u/\child_run p u q s/\
(allowed_parent p=true \/exists f args ls rt,allowed_call f=true/\YN p f args/\
entry_call u f args q ls rt/\s=set_locals ls(dec_clock u)).
Proof.
intros C Good Off R M;inversion R as[|p u q' v At Edge];subst;[congruence|].
exists p,u;split;[exact At|split;[exact Edge|]].
pose proof(YaT _ _ parents root start p u C Good At)as Safe.
assert(Parent:YiZ p=true ->allowed_parent p=true).
{ intro K;unfold YhU in Safe;rewrite K in Safe;destruct(allowed_parent p);[reflexivity|discriminate Safe]. }
pose proof(YP _ _ C _ _ At)as Cu.
destruct Edge;try solve[left;apply Parent;exact M].
- left;apply Parent;cbn[YiZ];rewrite M;reflexivity.
- left;apply Parent;cbn[YiZ];rewrite M;apply orb_true_r.
- left;apply Parent;cbn[YiZ];destruct(negb _)in M;rewrite M;[reflexivity|apply orb_true_r].
- right;exists f,args,ls,rt;split;[eapply Yb2W;eassumption|split;[split;reflexivity|auto]].
- right;exists f,args,ls,rt;split;[eapply Yb2W;eassumption|split;[split;reflexivity|auto]].
- left;apply Parent;cbn[YiZ];rewrite M;reflexivity.
- left;apply Parent;cbn[YiZ];rewrite M;apply orb_true_r.
Qed.
End incoming.
End Qck.

Module Qe6.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaN QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yrs {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\Yy t=Yy last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite H0;destruct(bool_decide _)eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
destruct H0 as(vs&Args&Look&Cl).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End Qe6.

Module Qb7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaa QaL Q7k QN QT Qat QbW QbS QcV QoW QQ QaN Qbr QaB Qc2 QaE.
Open Scope N_scope.
Definition start_call:prog 64:=Call(Some(None,None))(strlit "frame_start")[].
Definition Ycg:=Seq start_call Yu8.
Example root_frame_launch_path:prefix_target(Ykz "frame_start") []prepared=Some Ycg.
Proof. reflexivity. Qed.
Definition Yb2X:=before_mark(Ykz "frame_start")prepared.







Import panProps.
Import extra.
Import option.
Import QJ Qa7 Qay Qam Qc5 Qc7 Qbi.
Local Opaque Yi evaluate source_work.







Definition returned_work {F} root(s:state 64 F)p j:=exists entry mid rv,
reached root s p entry/\mapped entry/\evaluate(p,entry)=(Some(panSem.Return rv),mid) /\source_work YI p entry=Some j.
Import Qe6 Qag.
End Qb7.

Module Qph.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Inductive arena_kind:=ScratchMark|FrameMark.
Definition Yb2Y a:=match a with ScratchMark=>strlit "scratch_mark"|FrameMark=>strlit "frame_mem_mark" end.
Definition Yb2Z a:=match a with ScratchMark=>strlit "scratch_release"|FrameMark=>strlit "frame_mem_release" end.
Definition Yb2a a(key:mlstring) (off:word 64):=let n:=w2n off in
(bool_decide(key=strlit "out") && (n=?match a with ScratchMark=>80|FrameMark=>88 end)) ||
(bool_decide(key=strlit "rec") && (n=?match a with ScratchMark=>48|FrameMark=>56 end)) ||
(bool_decide(key=strlit "child") && (n=?match a with ScratchMark=>208|FrameMark=>224 end)).
Definition Yb2b a(e:exp 64):=match e with
|panLang.Load One(Op Add[Var Local key;panLang.Const off])=>Yb2a a key off|_=>false end.
Definition Yb2c a(e:exp 64)names:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))names|_=>Yb2b a e end.
Definition Yb2d a f(args:list(exp 64))names:=
if bool_decide(f=Yb2Z a)then match args with[e]=>Yb2c a e names|_=>false end else true.
Definition Yb2e a k e names:=if Yb2b a e then k::names else erase_mark k names.
Definition Yb2f a k f(args:list(exp 64))names:=
if bool_decide(f=Yb2Y a)then match args with[]=>k::names|_=>erase_mark k names end else erase_mark k names.
Definition Yb2g k(d:option(varkind*varname)):=match d with Some(Local,x)=>negb(bool_decide(k=x))|_=>true end.
Fixpoint Ygk k(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>Ygk k a&&Ygk k b
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>Ygk k q
|panLang.Call(Some(dst,Some(_, (x,h))))_ _=>Yb2g k dst&&negb(bool_decide(k=x)) &&Ygk k h
|_=>mark_preserved k p end.
Definition Yb2h p(names:list mlstring):=filter(fun x=>Ygk x p)names.
Definition Yb2i a f:=match a with ScratchMark=>bool_decide(f=strlit "_decode_witness_node_mpt")|FrameMark=>false end.
Definition Yb2j a f(args:list(exp 64))names:=Yb2d a f args names&&
if Yb2i a f then match args with[_;_;_;e]=>Yb2c a e names|_=>false end else true.
Fixpoint arena_sources a names(p:prog 64):bool:=match p with
|Seq l r=>arena_sources a names l&&arena_sources a(Yb2h l names)r
|If _ l r=>arena_sources a names l&&arena_sources a names r
|While _ b=>arena_sources a(Yb2h b names)b
|Dec k _ e b=>arena_sources a(Yb2e a k e names)b
|DecCall k _ f args b=>Yb2j a f args names&&arena_sources a(Yb2f a k f args names)b
|panLang.Call(Some(_,Some(_, (k,b))))f args=>Yb2j a f args names&&arena_sources a(erase_mark k names)b
|panLang.Call _ f args=>Yb2j a f args names
|_=>true end.
End Qph.

Module Qpe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qph.
Local Opaque evaluate.
Lemma Yb2k {F} k dst tag x h f args(s:state 64 F):
Yb2g k dst=true ->k<>x ->@Ya7Q F k h ->
forall res t,evaluate(panLang.Call(Some(dst,Some(tag,(x,h))))f args,s)=(res,t) ->resumes res ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Dest Other Keep res t R Ok;rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(OPT_MMAP _ _);[|injection R as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection R as<- <-;contradiction].
destruct(clock s=?0);[injection R as<- <-;contradiction|];rewrite fix_clock_evaluate in R.
destruct(evaluate(b,_))as[[v|]u];[destruct v|];try solve[injection R as<- <-;contradiction].
- destruct(negb _)in R;[injection R as<- <-;contradiction|];destruct dst as[[vk key]|];[|injection R as<- <-;reflexivity].
destruct(is_valid_value _ _ _ _)in R;injection R as<- <-;[|contradiction];destruct vk;[|reflexivity].
apply Bool.negb_true_iff in Dest;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dest;discriminate|reflexivity].
- destruct(bool_decide _)in R;[|injection R as<- <-;contradiction].
destruct(FLOOKUP _ _)in R;[|injection R as<- <-;contradiction];destruct(_&&_)%bool in R;[|injection R as<- <-;contradiction].
rewrite(Keep _ _ _ R Ok);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ylt {F} key p:Ygk key p=true ->@Ya7Q F key p.
Proof.
revert p;fix Rec 1;intro p;destruct p;intro Q;try solve[apply Yb1i;exact Q|apply Ya7R,Rec,Q].
all:try lazymatch goal with|- Ya7Q _(panLang.Call ?kind _ _)=>destruct kind as[[dst[[tag[binding handler]]|]]|];try solve[apply Yb1i;exact Q];
cbn[Ygk]in Q;apply andb_true_iff in Q as[Pair H];apply andb_true_iff in Pair as[D N];
intros st t r E O;eapply(Yb2k key dst tag binding handler _ _ st);[exact D|apply Bool.negb_true_iff in N;intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|apply Rec;exact H|exact E|exact O]end.
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7S key m st u);[exact(Rec p Q _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[r1|]u]eqn:U.
+injection E as<- <-;exact(Rec p1 A _ _ _ U ok).
+rewrite(Rec p2 B _ _ _ E ok);exact(Rec p1 A _ _ _ U I).
- apply andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(Rec p1 A _ _ _ E ok)|exact(Rec p2 B _ _ _ E ok)].
- destruct(OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:U;injection E as<- <-.
eapply(Ya7S key m st z);[exact(Rec p Q _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qpe.

Module QLa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qph Qpe Qdy.
Definition Yb2l a:=match a with ScratchMark=>strlit "scratch_ptr"|FrameMark=>strlit "frame_mem_ptr" end.
Lemma mark_lookup a:FLOOKUP Yi(Yb2Y a)=Some([],(panLang.Return(Var Global(Yb2l a)),One)).
Proof. destruct a;vm_compute;reflexivity. Qed.










Local Opaque evaluate Yi.
Lemma Yb2m {F} a f args b ls sh(s u:state 64 F)v:
f=Yb2Y a ->args=[] ->code s=Yi ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->FLOOKUP(globals s)(Yb2l a)=Some v.
Proof.
intros -> ->C(vs&A&L&_)E;change(Some[]=Some vs)in A;injection A as<-.
unfold lookup_code in L;rewrite C,mark_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
rewrite evaluate_eqn in E;cbn[evaluate_body eval lookup_kvar globals set_locals set_clock dec_clock]in E.
destruct(FLOOKUP(globals s)(Yb2l a))as[w|];[|discriminate E].
destruct(_<=?_)in E;[injection E as ->_;reflexivity|discriminate].
Qed.
End QLa.

Module QK5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qph Qpe Qdy QLa Qcv.
Definition Yb2n(p:prog 64)e:=match p with
|Dec _ _ rhs _=>rhs=e|panLang.Call _ _ args|DecCall _ _ _ args _=>List.In e args|_=>False end.
Inductive arena_origin {F} a root(start:state 64 F)v:Prop:=
|origin_capture k sh q s:reached root start(DecCall k sh(Yb2Y a)[]q)s ->
FLOOKUP(globals s)(Yb2l a)=Some v ->arena_origin a root start v
|origin_record p s e:reached root start p s ->Yb2n p e ->Yb2b a e=true ->
eval s e=Some v ->arena_origin a root start v.








Lemma Yb2o {F} (s:state 64 F)x y z e b ls sh:
entry_call s(strlit "_decode_witness_node_mpt")[x;y;z;e]b ls sh ->code s=Yi ->
exists val,eval s e=Some val/\FLOOKUP ls(strlit "mark")=Some val.
Proof.
intros(vs&A&L&_)C;cbn[OPT_MMAP]in A.
destruct(eval s x),(eval s y),(eval s z),(eval s e)eqn:E;try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
eexists;split;[reflexivity|cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Local Opaque Yi evaluate.
End QK5.

Module QyX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qph Qpe Qdy QLa Qcv QK5 QG.
Local Opaque guestAst.




Local Opaque evaluate Yi.
Section Sources.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Variable Checked:arena_sources a[]root=true.
Variable Code:code start=Yi.
Let Origin:=arena_origin a root start.


Definition Yb2p(p:prog 64)f args:=match p with
|panLang.Call _ g xs|DecCall _ _ g xs _=>g=f/\xs=args|_=>False end.
Lemma Yax8 p f args names:Yb2p p f args ->arena_sources a names p=true ->Yb2d a f args names=true.
Proof.
destruct p;cbn[Yb2p];try contradiction;intros[-> ->]H;cbn[arena_sources]in H.
- destruct o as[[dst[[tag[k h]]|]]|];try apply andb_true_iff in H as[H _];unfold Yb2j in*;tauto|| (apply andb_true_iff in H;tauto).
- apply andb_true_iff in H as[A _];unfold Yb2j in A;apply andb_true_iff in A;tauto.
Qed.


End Sources.
End QyX.

Module QB7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.

Import Parameters SourceSemantics.
Import Qae Qav QQ QZ QTX Qa2d.
Open Scope N_scope.

Definition Yb2q(p:word 64) :=
sourceBase<=w2n p/\ w2n p+416<=scratchStart/\ aligned 3 p=true.
Lemma Y7f(p:word 64) :
sourceBase<=w2n p ->w2n p<scratchStart ->aligned 3 p=true ->ordinaryDomain p.
Proof.
intros Low High Align;apply aligned_iff in Align;change(w2n p mod 8=0)in Align.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n p-sourceBase)/8);split.
- change(p=(n2w sourceBase+n2w((w2n p-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n p)at 1;f_equal.
unfold sourceBase in*;lia.
- change((w2n p-2701131776)/8<3888119741);change(w2n p<2952790016)in High;lia.
Qed.
Lemma Yb2r {F} (s:state 64 F)p:mapped s ->Yb2q p ->Yyz s p.
Proof.
intros[_ Dom] (Low&Room&A)j k J K;cbn zeta.
assert(Val:w2n(p+n2w(32*j+8*k))%w=w2n p+(32*j+8*k)).
{ apply Yq;change(dimword 64)with 18446744073709551616;change(w2n p+416<=2952790016)in Room;lia. }
assert(Al:aligned 3(p+n2w(32*j+8*k))%w=true).
{ apply aligned_iff in A;apply aligned_iff;rewrite Val;change((w2n p+(32*j+8*k))mod 8=0);change(w2n p mod 8=0)in A;lia. }
split;[exact Al|rewrite Dom;apply Y7f;try rewrite Val;lia||assumption].
Qed.
Definition Y0z(hp:word 64)i:=(hp+n2w(416*i))%w.
Lemma Yb2s hp:aligned 3 hp=true ->w2n hp<=scratchStart ->
w2n(Yab hp(n2w 416))=w2n hp+416.
Proof.
intros A B;apply aligned_iff in A;change(w2n hp mod 8=0)in A;change(w2n hp<=2952790016)in B.
unfold Yab;rewrite w2n_align;change(w2n(hp+n2w 423)%w/8*8=w2n hp+416).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yb2t hp i:w2n hp+416*i<dimword 64 ->w2n(Y0z hp i)=w2n hp+416*i.
Proof. apply Yq. Qed.
Definition Yb2u(hp:word 64) :=sourceBase<=w2n hp/\ w2n hp+2496<=scratchStart/\ aligned 3 hp=true.
Lemma Yb2v hp i:Yb2u hp ->i<6 ->Yb2q(Y0z hp i).
Proof.
intros(Low&Cap&A)I;assert(Addr:w2n(Y0z hp i)=w2n hp+416*i)by(apply Yb2t;change(w2n hp+2496<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite Addr;lia|split;[rewrite Addr;lia|]];apply aligned_iff;apply aligned_iff in A;rewrite Addr;change((w2n hp+416*i)mod 8=0);change(w2n hp mod 8=0)in A;lia.
Qed.
End QB7.

Module Qa6U.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QT QN QB7 Qhq Qav Qae Qdy Qig QQ QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YPZ:=List.map strlit["r0";"r1";"s0";"s1";"q";"tmp"].
Fixpoint Yb2w names(tail:prog 64) :=
match names with[]=>tail|key::rest=>DecCall key One(strlit "alloc") [panLang.Const(n2w 416)] (Yb2w rest tail)end.
Definition Yb2x:=match Yh guestFn_fq12_inv with
|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ tail))))))=>tail
|_=>panLang.Skip end.
Example checked_allocation_prefix:Yh guestFn_fq12_inv=
DecCall(strlit "mark")One(strlit "heap_mark") [] (Yb2w YPZ Yb2x).
Proof. reflexivity. Qed.
Fixpoint bind_arrays(hp:word 64)offset names(ls:fmap decname(v 64)) :=
match names with[]=>ls|key::rest=>bind_arrays hp(offset+1)rest(ls|+ (key,ValWord(Y0z hp offset)))end.
Definition Yb2y {F} (s:state 64 F)hp:=
forall name idx,List.nth_error YPZ idx=Some name ->Ya s name(Y0z hp(N.of_nat idx)).







Lemma Yb2z {F} (s:state 64 F)hp ls:
locals s=bind_arrays hp 0 YPZ ls ->Yb2y s hp.
Proof.
intros L name idx H;unfold Ya;rewrite L;do 6(destruct idx as[|idx];[injection H as<-;cbn[YPZ List.map bind_arrays];rewrite !FLOOKUP_UPDATE;reflexivity|]).
destruct idx;discriminate H.
Qed.
End Qa6U.

Module Qa6V.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG.
Local Opaque evaluate.


Definition Yb30 i:exp 64:=if i=?0 then Var Local(strlit "r0")else Op asm.Add[Var Local(strlit "r0");Const(n2w(32*i))].
Definition Yb31 a b c d:exp 64:=panLang.RStruct[Const(n2w a);Const(n2w b);Const(n2w c);Const(n2w d)].
Definition Yb32 i a b c d:prog 64:=Store(Yb30 i)(Yb31 a b c d).
Definition Yb33:list(N*N*N*N*N):=[
(0,5544790254283102953,13698472384431417117,4628036095437277618,2762764518496934255);
(6,10102850021236865696,15026249742141879542,2169086236411634456,2710440286313254821);
(12,15230403791020821917,754611498739239741,7381016538464732716,1011752739694698287)].






Fixpoint write_modulus cs(tail:prog 64):=match cs with[]=>tail|(i,a,b,c,d)::rest=>Seq(Yb32 i a b c d)(write_modulus rest tail)end.
Definition Yb34:=match Yb2x with Seq _(Seq _(Seq _(Seq _ tail)))=>tail|_=>panLang.Skip end.
Definition Yb35:=panLang.Call(Some(None,None))(strlit "memzero")[Var Local(strlit "r0");Const(n2w 416)]:prog 64.
Example actual_modulus_setup:Yb2x=Seq Yb35(write_modulus Yb33 Yb34).
Proof. reflexivity. Qed.
End Qa6V.

Module Qa6W.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Definition Yb36:=panLang.Load Yg9(indexed_address(strlit "r1")(strlit "d1")32).
Definition Yb37:=DecCall(strlit "linv")Yg9(strlit "fq_inv") [Var Local(strlit "lead")]YKa.
Definition Yb38:=Dec(strlit "lead")Yg9 Yb36 Yb37.
Example inverse_data:arithmetic_body(arithmetic_function 9)(Yh guestFn_fq_inv)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yb39 {F} (s:state 64 F)n:=exists a b qb x y tmp lead v,
mapped s/\Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\
Ya s(strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v/\YYM s a 13 v/\
n<13/\0<lead<Yhi/\Yvm s b n lead/\YQY s a/\YQY s b/\
Yyz s a/\Yz9 a b/\Yz9 qb a/\Yz9 qb b/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YKh tmp a.
Lemma Yb3A {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->mark p=true ->s=u.
Proof. destruct 1;congruence. Qed.
Lemma Yb3B {F} (s u:state 64 F)n:
Yb39 s n ->caller_path YazN YKa u Yb38 s ->Yazx u n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Ra&Rb&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Path.
unfold Yb38 in Path;inversion Path;subst.
unfold Yb37 in H7;inversion H7;subst.
pose proof(Yb3A _ _ _ _ _ H14 eq_refl)as Same;subst u.
assert(Num:number v0 lead).
{ apply(YaUJ s(indexed_address(strlit "r1")(strlit "d1")32)b n lead v0);[rewrite(Yus _ _ _ _ _ 32 B D1);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
pose proof(proj1 M)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=Some([(strlit "a",Yg9)],(Yh guestFn_fq_inv,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s))with(code s)in Look;rewrite Code,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set(entry:=st)in H11 end.
assert(Answer:YaUG lead v1)by(apply(YaUH entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s)by(exact(f_equal fst(@YSG F _(Yta 9)_ inverse_data entry mid _ Code H11))).
set(u:=set_var(strlit "linv")v1(set_locals(locals(set_var(strlit "lead")v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u)by exact(YQ _ _ _ _ H11(M:mapped entry)).
assert(Cells:forall base,YaVX s u base).
{ intros base j k J K;unfold Ytr;change(memory u)with(memory mid);rewrite Mem;reflexivity. }
assert(Degree':YYM u a 13 v).
{ unfold YYM,YVv,YYU,Ytr in Degree|-*;change(memory u)with(memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[lia|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold YaX7;split;[exact UM|];unfold Ya;repeat first[solve[unfold Yyz;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact(Y0a s u b n lead Mem Slot)|apply(YaVY s u _(Cells _));assumption|unfold Yyz in*;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold Ya;repeat first[split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qa6W.

Module Qa6X.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W QQt Qaw QZ Qay Qa0 Qa2b QaZ.
Import alignment.
Definition Yb3C:=panLang.Call(Some(None,None))(strlit "memzero")
[Var Local(strlit "q");panLang.Const(n2w 416)]:prog 64.
Definition Yb3D:=Seq Yb3C Yb38.
Definition clear_mark(p:prog 64):=match p with Seq(panLang.Call _ f _) (Dec key _ _ _)=>
bool_decide(f=strlit "memzero") &&bool_decide(key=strlit "lead")|_=>false end.


Lemma Yb3E {F} (s t:state 64 F)qb:
code s=Yi ->Ya s(strlit "q")qb ->aligned 3 qb ->w2n qb+416<=dimword 64 ->
evaluate(Yb3C,s)=(None,t) ->locals t=locals s/\
forall base,w2n base+416<dimword 64 ->YKh qb base ->YaVX s t base.
Proof.
intros C Q Align Room E;destruct(YbC _ _ _ _ _ E Logic.I)
as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as<-.
destruct(Y4L s mid 416 qb p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look Align Room Body)as(_&Out).
split;[reflexivity|intros base Fit Sep j k J K;unfold Ytr;apply Out].
unfold Yxa,YKh in*;rewrite Yq by lia;lia.
Qed.
Lemma Yb3F {F} (s t:state 64 F)base n v:n<=13 ->YaVX s t base ->
YYM s base n v ->YYM t base n v.
Proof.
intros Bound Cells[Neg|(d&Small&V&NZ&High)];[left;split;[exact(proj1 Neg)|exact(YaVZ _ _ _ _ Cells(proj2 Neg))]|].
right;exists d;repeat split;try assumption;[|exact(YaVZ _ _ _ _ Cells High)].
intros Empty;apply NZ;intros k K;rewrite<-(Cells d k ltac:(lia)K);exact(Empty k K).
Qed.
Lemma Yb3G {F} (s t:state 64 F)n:
Yb39 s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YKh qb a/\YKh qb b) ->
evaluate(Yb3C,s)=(None,t) ->Yb39 t n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Ra&Rb&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Layout E.
destruct(Layout a b qb A B Q)as(Align&Room&Br&Sa&Sb).
destruct(Yb3E _ _ qb(proj1 M)Q Align Room E)as(Loc&Cells).
pose proof(Cells a Ar Sa)as Ca;pose proof(Cells b Br Sb)as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(YQ _ _ _ _ E M)|].
unfold Ya in*;rewrite Loc.
repeat first[assumption|exact(Yb3F s t a 13 v ltac:(lia)Ca Degree)|exact(YaUc s t b n lead(fun k K=>Cb n k N K)Slot)|exact(YaVY s t a Ca Ra)|exact(YaVY s t b Cb Rb)|
solve[unfold Yyz;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma Yb3H {F} (s u:state 64 F)n:Yb39 s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YKh qb a/\YKh qb b) ->
caller_path YazN YKa u Yb3D s ->Yazx u n.
Proof.
intros Data Layout Path;unfold Yb3D in Path;inversion Path;subst.
eapply Yb3B;[eapply Yb3G;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
End Qa6X.

Module Qa6Y.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X.
Definition Yb3I key src q:=DecCall key One(strlit "fq_poly_deg")
[Var Local src;panLang.Const(n2w 13)]q:prog 64.
Local Opaque YKa Yi Yh evaluate.
Lemma Yb3J {F} key src q(s u:state 64 F)ptr:
mapped s ->Ya s src ptr ->Yyz s ptr ->
caller_path YazN YKa u(Yb3I key src q)s ->
exists v st,caller_path YazN YKa u q st/\
YaVO s ptr v/\memory st=memory s/\memaddrs st=memaddrs s/\
locals st=locals s|+ (key,v) /\ mapped st.
Proof.
intros M Ptr Acc Path;unfold Yb3I in Path;inversion Path;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
pose proof(proj1 M)as C;unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>set(entry:=st)in H;rename H into Body end.
match goal with H:caller_path _ _ _ q ?st|-_=>exists v,st;split;[exact H|]end.
split;[exact(YaVL entry mid ptr v C eq_refl eq_refl Acc Body)|].
split;[exact(f_equal fst(@YSG F _(Yta 2) (Yh guestFn_fq_poly_deg)ltac:(vm_compute;reflexivity)entry mid _ C Body))|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|split;[reflexivity|exact(YQ _ _ _ _ Body(M:mapped entry))]].
Qed.
Definition Yb3K:prog 64:=If(Cmp asm.NotLess(Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip.
Definition Yb3L:=Yb3I(strlit "d0")(strlit "r0")Yb3D.
Example pass_scan_shape:YD6=Yb3I(strlit "d1")(strlit "r1")(Seq Yb3K Yb3L).
Proof. reflexivity. Qed.
Lemma Yb3M {F} (s t:state 64 F):
Ya s(strlit "d1")(n2w 0-n2w 1)%w ->evaluate(Yb3K,s)<>(None,t).
Proof.
intros D Run;rewrite evaluate_eqn in Run;cbn[Yb3K evaluate_body eval]in Run;rewrite D in Run.
change(evaluate(panLang.Break,s)=(None,t))in Run;rewrite evaluate_eqn in Run;discriminate Run.
Qed.
End Qa6Y.

Module Qa6Z.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Definition Yb3N {F} (s:state 64 F):=exists a b qb x y tmp,
Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
YQY s a/\YQY s b/\Yyz s a/\Yyz s b/\
aligned 3 qb/\w2n qb+416<=dimword 64/\w2n a+416<dimword 64/\w2n b+416<dimword 64/\
w2n tmp+416<dimword 64/\YKh qb a/\YKh qb b/\YKh a b/\YKh tmp a.
Local Opaque YD6 YKa Yb3D Yb3L Yi evaluate.
Lemma Yazf {F} (s u:state 64 F):
caller_path YazN YKa u(Seq Yb3K Yb3L)s ->
evaluate(Yb3K,s)=(None,s) /\caller_path YazN YKa u Yb3L s.
Proof. intros P;inversion P;subst;pose proof(YazQ Yb3K s mid eq_refl H2)as Eq;subst mid;auto. Qed.
Theorem Yb3O {F} (s u:state 64 F):
mapped s ->Yb3N s ->caller_path YazN YKa u YD6 s ->
exists n,Yazx u n.
Proof.
intros M(a&b&qb&x&y&tmp&A&B&Q&X&Y&T&Ra&Rb&Aa&Ab&Align&Rq&Ar&Br&Tr&Qa&Qb&Apart&Sep)Path.
rewrite pass_scan_shape in Path.
destruct(Yb3J _ _ _ _ _ b M B Ab Path)as(d1&s1&Guard&Deg1&Mem1&Dom1&Loc1&M1).
destruct(Yazf _ _ Guard)as(G&Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1)by(rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as[[Zero _]|(n&Small& -> &NZ&_)].
{ rewrite Zero in Have1;contradiction(Yb3M _ _ Have1 G). }
assert(A1:Ya s1(strlit "r0")a)by(unfold Ya;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:Yyz s1 a)by(unfold Yyz;rewrite Dom1;exact Aa).
destruct(Yb3J _ _ _ _ _ a M1 A1 Ac1 Tail)as(v&st&Rest&Degree&Mem&Dom&Loc&Map).
assert(Data:memory st=memory s)by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:Ya st(strlit "q")qb)by(unfold Ya;rewrite Keys by discriminate;exact Q).
assert(Ast:Ya st(strlit "r0")a)by(unfold Ya;rewrite Keys by discriminate;exact A).
assert(Bst:Ya st(strlit "r1")b)by(unfold Ya;rewrite Keys by discriminate;exact B).
exists n;eapply Yb3H;[| |exact Rest].
- destruct(Rb n Small)as(lead&Slot&L).
assert(Pos:0<lead)by(destruct(N.eq_dec lead 0);[exfalso;exact(NZ(proj2(YaVG _ _ _ _ Slot)e))|lia]).
assert(Cells:forall base,YaVX s st base)by(intros base j k J K;unfold Ytr;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(Yb3F s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold Ytr;rewrite Mem;reflexivity))Degree)|].
assert(Access:Yyz st a)by(unfold Yyz;rewrite Dom,Dom1;exact Aa).
repeat first[assumption|exact(conj Pos L)|exact(Y0a s st b n lead Data Slot)|exact(YaVY s st a(Cells a)Ra)|exact(YaVY s st b(Cells b)Rb)|
solve[apply YaUb;unfold YKh in*;lia]|solve[unfold Ya;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold Ya in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as<-;injection B' as<-;injection Q' as<-;auto.
Qed.
End Qa6Z.

Module Qa6a.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B Qbr Qc7.
Local Opaque evaluate source_work.
Lemma Yb3P {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last).
Proof.
intro Path;induction Path;intros r t E;[eauto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as ->_;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as ->_;exact(IHPath _ z eq_refl).
Qed.
Definition bypassed {F} mark p(s:state 64 F):=
evaluate(before_mark mark p,s)=evaluate(p,s) /\
source_work YI(before_mark mark p)s=source_work YI p s.
Local Ltac open_tail_evaluation:=
match goal with|- evaluate(?l,?st)=evaluate(?r,?st)=>
rewrite(evaluate_eqn l st),(evaluate_eqn r st);cbn[evaluate_body]end.
Local Ltac open_tail_work:=
match goal with|- source_work _ ?l ?st=source_work _ ?r ?st=>
rewrite(Ybb _ l st),(Ybb _ r st);cbn[work_layer]end.
Lemma Yb3Q {F} mark key p target:normal_tail mark key p=Some target ->
forall(s:state 64 F),bypassed mark p s \/exists u,caller_path mark target u p s.
Proof.
induction p;intros Q st;cbn[normal_tail]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as<-;right;exists st;apply at_mark;exact Mark];try discriminate Q.
- destruct(bool_decide _)eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn[before_mark];rewrite Mark.
destruct(eval st e)as[v|]eqn:V.
2:{ left;split;[open_tail_evaluation;rewrite V|open_tail_work;rewrite V];reflexivity. }
destruct(bool_decide(s=shape_of v))eqn:Sh.
2:{ left;split;[open_tail_evaluation;rewrite V,Sh|open_tail_work;rewrite V,Sh];reflexivity. }
destruct(IHp Q(set_var m v st))as[[E W]|(u&Path)].
+left;split;[open_tail_evaluation;rewrite V,Sh;unfold set_var in E;rewrite E|open_tail_work;rewrite V,Sh;unfold set_var in W;rewrite<-!Ybb,W];reflexivity.
+right;exists u;eapply after_dec;[exact Mark|exact V|exact(proj1(bool_decide_spec _)Sh)|exact Path].
- unfold bypassed;cbn[before_mark];rewrite Mark.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A|open_tail_work;rewrite A];reflexivity.
+destruct(IHp2 Q z)as[[E W]|(u&Path)].
*left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A;exact E|open_tail_work;rewrite A,<-!Ybb,W;reflexivity].
*right;exists u;eapply after_seq;eassumption.
- destruct(bool_decide _)eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn[before_mark];rewrite Mark.
Local Ltac bind_bypass:=left;split;[open_tail_evaluation|open_tail_work;unfold Yih];repeat first[rewrite fix_clock_evaluate|match goal with H:?x=_|- context[?x]=>rewrite H end];reflexivity.
destruct(extra.OPT_MMAP(eval st)l)as[vs|]eqn:Args;[|bind_bypass].
destruct(lookup_code(code st)m0 vs)as[[b[ls rt]]|]eqn:Look;[|bind_bypass].
destruct(clock st=?0)eqn:Clock;[bind_bypass|].
destruct(evaluate(b,set_locals ls(dec_clock st)))as[[exit|]mid]eqn:Run;[destruct exit|];try solve[bind_bypass].
destruct(bool_decide(shape_of v=s) &&bool_decide(shape_of v=rt))eqn:Shapes;[|bind_bypass].
destruct(IHp Q(set_var m v(set_locals(locals st)mid)))as[[E W]|(u&Path)].
+left;split;[open_tail_evaluation;rewrite Args,Look,Clock,!fix_clock_evaluate,Run,Shapes,E|open_tail_work;unfold Yih;rewrite Args,Look,Clock,Run,Shapes,W];reflexivity.
+right;exists u;eapply after_bind;[exact Mark|exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]|exact Run|exact(proj1(bool_decide_spec _)(proj1(proj1(Bool.andb_true_iff _ _)Shapes)))|exact(proj1(bool_decide_spec _)(proj2(proj1(Bool.andb_true_iff _ _)Shapes)))|exact Path].
Qed.
End Qa6a.

Module Qa6b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qbr QbS.


Abbreviation before_pass_quote:=(YdJ(YaX YCP)(before_mark YazN YD6)).
Definition Yafw:=12250165209153784684497018429397116824927.
Example reflected_prefix:before_pass_quote=Some Yafw.
Proof. vm_compute;reflexivity. Qed.
Import Qa6a Qa3c.
Local Opaque YD6 YKa YaX YCP source_work evaluate.


Import Qa6D.
End Qa6b.

Module Qa6c.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y.
Lemma Yb3R {F} mark target(u v:state 64 F)p s:
caller_path mark target u p s ->caller_path mark target v p s ->u=v.
Proof.
intro P;revert v;induction P;intros last Other;inversion Other;subst;try congruence;try reflexivity.
all:repeat match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & ?)end.
all:repeat match goal with H:?x=Some ?a,G:?x=Some ?b|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all:repeat match goal with H:?x=(?a,?b),G:?x=(?c,?d)|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all:eapply IHP;eassumption.
Qed.
Definition Yb3S:=List.map strlit["r0";"r1";"q";"s0";"s1";"tmp"].
Lemma Yb3T key:In key Yb3S ->
normal_tail YazN key YD6=Some YKa/\incoming_slot YazN key YD6=true.
Proof. cbn[Yb3S List.map In];intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];split;reflexivity. Qed.
Theorem Yb3U {F} (s t u last:state 64 F)key:
In key Yb3S ->caller_path YazN YKa u YD6 s ->
evaluate(YD6,s)=(None,t) ->evaluate(YKa,u)=(None,last) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key/\FLOOKUP(locals t)key=FLOOKUP(locals last)key/\memory t=memory last.
Proof.
intros In Path E Run;destruct(Yb3T _ In)as(Shape&Good);split;[exact(YazR _ key _ _ _ _ Path Good)|].
destruct(YazM _ _ _ _ Shape _ _ _ _(reached_root YD6 s)E)as(u' &last' &P&_&R&Mem&Slots).
pose proof(Yb3R _ _ _ _ _ _ Path P)as Eq;subst u';rewrite Run in R;injection R as<-;auto.
Qed.
End Qa6c.

Module Qa6d.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Definition Yb3V(a b x:word 64):=w2n x+416<dimword 64/\YKh x a/\YKh x b.
Lemma Yb3W a b x:Yb3V a b x ->Yb3V b a x.
Proof. unfold Yb3V;tauto. Qed.
Record inverse_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:Ya s(strlit "r0")a;workspace_r1:Ya s(strlit "r1")b;
workspace_q:Ya s(strlit "q")qb;workspace_s0:Ya s(strlit "s0")x;
workspace_s1:Ya s(strlit "s1")y;workspace_tmp:Ya s(strlit "tmp")tmp;
workspace_a_reduced:YQY s a;workspace_b_reduced:YQY s b;
workspace_a_read:Yyz s a;workspace_b_read:Yyz s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:YKh qb a;workspace_q_b:YKh qb b;workspace_a_b:YKh a b;
workspace_s0_layout:Yb3V a b x;workspace_s1_layout:Yb3V a b y;workspace_tmp_layout:Yb3V a b tmp}.
Definition Yb3X {F} (s:state 64 F):=exists a b qb x y tmp,inverse_workspace s a b qb x y tmp.
Lemma Yb3Y {F} (s:state 64 F):Yb3X s ->Yb3N s.
Proof.
intros(a&b&qb&x&y&tmp& [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy[Tr[Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque YD6 YKa evaluate Yi.
Lemma Yb3Z {F} (s t:state 64 F)a b qb x y tmp n:
Yazx s n ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->
Ya s(strlit "q")qb ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->
w2n b+416<dimword 64 ->YKh tmp b ->
evaluate(YKa,s)=(None,t) ->
Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "q")qb/\
Ya t(strlit "s0")y/\Ya t(strlit "s1")tmp/\Ya t(strlit "tmp")x/\
YQY t b/\YQY t a.
Proof.
intros(a' &b' &qb' &x' &y' &tmp' &lead&inv&v&N&L&Inv&AB&QA&QB&Ctx&D&Degree&X' &Y' &T' &Tr&Ar&Sa)
A B Q X Y T Br Sb Run.
destruct Ctx as(Map&A' &B' &Q' &Rest).
unfold Ya in A',B',Q',X',Y',T';rewrite A in A';rewrite B in B';rewrite Q in Q';rewrite X in X';rewrite Y in Y';rewrite T in T'.
injection A' as<-;injection B' as<-;injection Q' as<-;injection X' as<-;injection Y' as<-;injection T' as<-.
assert(Ctx:YaX7 s a b qb n lead inv)by exact(conj Map(conj A(conj B(conj Q Rest)))).
destruct(Qa0.Ya4 _ _ _ _ Run)as(mid&Div&Rot).
destruct(Yaih _ _ _ _ _ _ _ _ _ N L Inv AB QA QB Ctx D Degree Div)
as((M&A1&B1&_&_&_&_&Ra&Rb&_) &_).
assert(P:Ya mid(strlit "s0")x/\Ya mid(strlit "s1")y/\Ya mid(strlit "tmp")tmp).
{ unfold Ya;repeat split;match goal with|-FLOOKUP _ ?key=_=>rewrite(Ybk key(While YQf division_iteration)eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as(Xm&Ym&Tm).
destruct(Yain mid t a b x y tmp(proj1 M)A1 B1 Xm Ym Tm Tr Rot)as(At&Bt&Xt&Yt&Tt&Cells).
assert(Qt:Ya t(strlit "q")qb)by(unfold Ya;rewrite(Ybk(strlit "q")YKa eq_refl _ _ _ Run Logic.I);exact Q).
repeat first[assumption|exact(Yaio mid t b(Cells b Br Sb)Rb)|exact(Yaio mid t a(Cells a Ar Sa)Ra)|split].
Qed.
Theorem Yb3a {F} (s t:state 64 F)a b qb x y tmp:
mapped s ->inverse_workspace s a b qb x y tmp ->evaluate(YD6,s)=(None,t) ->
inverse_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run;assert(Arrays:Yb3N s)by(apply Yb3Y;exists a,b,qb,x,y,tmp;exact Workspace).
destruct Workspace as[A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(YazO _ _ _ _(reached_root YD6 s)Run)as(u&last&Path&_&Rot&_).
destruct(Yb3O _ _ M Arrays Path)as(n&Inputs).
assert(Registers:forall key,In key Yb3S ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key/\FLOOKUP(locals t)key=FLOOKUP(locals last)key/\memory t=memory last)
by(intros key In;exact(Yb3U s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key Yb3S ->Ya s key w ->Ya u key w)
by(intros key w In;unfold Ya;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key Yb3S ->Ya last key w ->Ya t key w)
by(intros key w In;unfold Ya;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac Yhq:=cbn[Yb3S List.map In];auto 7.
destruct(Yb3Z u last a b qb x y tmp n Inputs
(Enter(strlit "r0")_ ltac:(Yhq)A) (Enter(strlit "r1")_ ltac:(Yhq)B) (Enter(strlit "q")_ ltac:(Yhq)Q)
(Enter(strlit "s0")_ ltac:(Yhq)X) (Enter(strlit "s1")_ ltac:(Yhq)Y) (Enter(strlit "tmp")_ ltac:(Yhq)T)Br(proj2(proj2 St))Rot)
as(At&Bt&Qt&Xt&Yt&Tt&Rb' &Ra').
pose proof(proj2(proj2(Registers(strlit "r0")ltac:(Yhq))))as Mem.
assert(Cells:forall base,Yail last t base)by(intros base j k J K;unfold Ytr;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
constructor;try assumption;try solve[eapply Exit;[Yhq|assumption]].
- exact(Yaio last t b(Cells b)Rb').
- exact(Yaio last t a(Cells a)Ra').
- unfold Yyz;rewrite Dom;exact Ab.
- unfold Yyz;rewrite Dom;exact Aa.
- unfold YKh in*;tauto.
- apply Yb3W;exact Sy.
- apply Yb3W;exact St.
- apply Yb3W;exact Sx.
Qed.
End Qa6d.

Module Qa6e.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6U QB7.
Import Parameters.
Lemma Yb3b hp i j:Yb2u hp ->i<6 ->j<6 ->i<>j ->
YKh(Y0z hp i)(Y0z hp j).
Proof. intros(_&Cap&_)I J Diff;change(w2n hp+2496<=2952790016)in Cap.
unfold YKh;rewrite !Yb2t by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yb3c hp i:Yb2u hp ->i<6 ->w2n(Y0z hp i)+416<dimword 64.
Proof. intros(_&Cap&_)I;change(w2n hp+2496<=2952790016)in Cap.
rewrite Yb2t;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qa6e.

Module QSH.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B Qbr Qc7 Qa6a Qab QQ QbW.
Lemma YR6 {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall root start,reached root start p s ->reached root start target u.
Proof.
induction 1;intros root start R;[exact R|..];apply IHcaller_path;eapply reached_child;[exact R| |exact R| |exact R|].
- eapply dec_run;eassumption.
- eapply seq_right_run;eassumption.
- eapply continuation_run;eassumption.
Qed.
Lemma Yb3d {F} mark key p target prefix suffix(s:state 64 F)r t k:
normal_tail mark key p=Some target ->
@Ycm F YI(before_mark mark p)prefix ->1<=suffix ->
(forall u,caller_path mark target u p s ->mapped u ->forall r last j,
evaluate(target,u)=(r,last) ->r<>Some TimeOut ->source_work YI target u=Some j ->j<=suffix) ->
mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k+1<=prefix+suffix.
Proof.
intros Shape Prefix Positive Pay M E Good W;destruct(Yb3Q _ _ _ _ Shape s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));lia.
- destruct(Yb3P _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaN YI target u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW).
pose proof(Pay u Path(path_mapped p s target u M(YR6 _ _ _ _ _ Path p s(reached_root p s)))r last j Run Good J);lia.
Qed.
End QSH.

Module Qa6f.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6a Qbr Qa6D QbS Qc7.




Definition Yb3e(p:prog 64):=match p with Seq(While(Const _)_)_=>true|_=>false end.
Definition Yb3f:=match normal_tail Yb3e(strlit "unused")Qa6D.inverse_body with Some p=>p|None=>panLang.Skip end.
Definition Yb3g:=match Yb3f with Seq _ q=>q|_=>panLang.Skip end.
Example Yb3h:Yb3f=Seq YMk Yb3g.
Proof. reflexivity. Qed.
Example Yb3i:normal_tail Yb3e(strlit "unused")Qa6D.inverse_body=Some Yb3f.
Proof. reflexivity. Qed.
Abbreviation init_quote:=(YdJ(YaX YCP)(before_mark Yb3e Qa6D.inverse_body)).
Abbreviation Yapc:=(Ymv(YaX YCP)2 Yb3g).
Definition Yb3j:=14187748937359.
Definition Yb3k:=6125082604576892342248509215993836814691.
Example init_finish_prices:(init_quote,Yapc)=(Some Yb3j,Some Yb3k).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YMk Yb3g source_work evaluate YaX YCP.


Import QSH.
End Qa6f.

Module Qa6g.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6U QB7.
Import Parameters.
Import Qa6f Qav Qdy Qa6e QSH.
Local Opaque evaluate Yi.




Lemma Yb3l k:In k Yb3S ->incoming_slot Yb3e k Yb2x=true.
Proof. cbn[Yb3S List.map In];intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Lemma Yb3m {F} (s u:state 64 F)hp:Yb2y s hp ->
caller_path Yb3e Yb3f u Yb2x s ->Yb2y u hp.
Proof.
intros Layout Path name i Nth;unfold Ya;rewrite(YazR _ name _ _ _ _ Path).
- exact(Layout name i Nth).
- apply Yb3l;assert(H:In name YPZ)by(eapply nth_error_In;exact Nth).
cbn[YPZ Yb3S List.map In]in H|-*;tauto.
Qed.
End Qa6g.

Module QAH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa12 QQt QaK QaG Qa0 QbL QaD.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa5n QqA Qo0 Qak QZ Qay.
Definition copy_source off:exp 64:=Op Add([Var Local(strlit "src");Var Local(strlit "i")]++
if off=?0 then[]else[Const(n2w off)]).
Lemma Yb3n {F} (s:state 64 F)src x off:Ya s(strlit "src")src ->Ya s(strlit "i")(n2w x) ->
eval s(copy_source off)=Some(ValWord(src+n2w(x+off))%w).
Proof. intros S I;unfold copy_source;destruct(N.eqb_spec off 0)as[->|NZ];cbn[app eval extra.OPT_MMAP];rewrite S,I.
- change(Some(ValWord(src+(n2w x+n2w 0))%w)=Some(ValWord(src+n2w(x+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(src+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(src+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma YXB {F} (s:state 64 F)e p v:
eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some v ->
exists w,v=ValWord w/\memory s p=panSem.Word w.
Proof.
intros A V;cbn[eval]in V;rewrite A in V;destruct(is_wf_shape _ _)in V;[|discriminate V].
unfold mem_load in V;cbn[mem_load_f ValWord]in V;destruct(classical_dec(pred_set.IN p(memaddrs s)))in V;[|discriminate V].
destruct(memory s p)as[w]eqn:W;injection V as<-;exists w;auto.
Qed.
Definition copied_words {F} (origin s:state 64 F)src dst count:=
(forall k,k<48 ->memory s(src+n2w(8*k))%w=memory origin(src+n2w(8*k))%w) /\
(forall k,k<count ->memory s(dst+n2w(8*k))%w=memory origin(src+n2w(8*k))%w).


Definition Yb3o off:=copy_store false off(copy_source off).


Definition Yb3p:prog 64:=Seq(Yb3o 0)(Seq(Yb3o 8)(Seq(Yb3o 16)(Seq(Yb3o 24)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example actual_wide_copy:wide_block YBa=Yb3p.
Proof. reflexivity. Qed.






Import QaZ QfR Qdt.
Lemma Yb3q(a b c:word 64):((a||b)&&c)%w=((a&&c)||(b&&c))%w.
Proof. bitwise. Qed.
Lemma Yb3r {F} (s:state 64 F)src dst:
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->aligned 3 src ->aligned 3 dst ->
eval s(alignment_test YBa)=Some(ValWord(n2w 1)).
Proof.
intros S D As Ad;apply aligned_bitwise_and in As,Ad;cbn[alignment_test YBa Y3E guestFn_memcpy body eval extra.OPT_MMAP];rewrite S,D.
change(Some(ValWord(if bool_decide((((dst||(src||n2w 0))&&n2w 7)%w=n2w 0))then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 1))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES src))))),Yb3q.
change((src&&n2w 7)%w=n2w 0)in As;change((dst&&n2w 7)%w=n2w 0)in Ad.
rewrite Ad,As;reflexivity.
Qed.
End QAH.

Module Qa6h.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG.
Local Opaque evaluate.
Import Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qak Qa5B Qbm Qa2j.
Definition Yb3s:exp 64:=Op asm.Add[Panop Mul[Const(n2w 34000);RField 0(Var Local(strlit "qr"))];Const(n2w 45000)].
Definition Yb3t:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[Yb3s].


Definition Yb3u q:=45000+34000*q.
Definition Yb3v:=5881.


Lemma Yb3w {F} (s:state 64 F)q r:
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
eval s Yb3s=Some(ValWord(n2w(Yb3u(w2n q)))).
Proof.
intros Q;cbn[Yb3s eval extra.OPT_MMAP];rewrite Q.
change(Some(ValWord((n2w 34000*q)+(n2w 45000+n2w 0))%w)=Some(ValWord(n2w(Yb3u(w2n q))))).
rewrite(proj1 WORD_ADD_0);replace q with(n2w(w2n q):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,word_add_n2w;unfold Yb3u;rewrite N.add_comm;reflexivity.
Qed.
Theorem Yb3x {F} (s t:state 64 F)ev balance q r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(Yba(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
Yb3u(w2n q)<dimword 64 ->w2n balance<=200000000 ->evaluate(Yb3t,s)=(None,t) ->
exists left,memory t(ev+n2w 64)%w=panSem.Word left/\w2n left+Yb3u(w2n q)=w2n balance/\w2n q<=Yb3v.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Run&_& ->).
change(match eval s Yb3s with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb3w s q r QR)in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Y2w entry mid ev balance(n2w(Yb3u(w2n q)))ret Ev eq_refl Gas Run)as(left&Cell&Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold Yb3u in Eq;unfold Yb3v;lia]].
Qed.
End Qa6h.

Module Qa6i.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG.
Local Opaque evaluate.
Import Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qak Qa5B Qbm Qa2j Qa6h.
Definition YnT:=Yh guestFn_pre_alt_bn128_pairing_check.
Definition YAy:=match YnT with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition length_guard:=match YnT with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(Seq p _))))=>p|_=>panLang.Skip end.
Definition Yb3y:=match YAy with DecCall _ _ _ es _=>es|_=>[]end.




Lemma Yb3z {F} (s t:state 64 F):evaluate(length_guard,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[length_guard YnT Yh guestFn_pre_alt_bn128_pairing_check body evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]|vs|nm vs]|]end;try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? in E end;discriminate E.
- injection E as<-;reflexivity.
Qed.
Lemma Yb40 {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:
code charge=Yi ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->
eval charge(Yba(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
Yb3u(w2n q)<dimword 64 ->w2n balance<=200000000 ->evaluate(Yb3t,charge)=(None,paid) ->
evaluate(length_guard,paid)=(None,at_call) ->
entry_call at_call(strlit "bn254_pairing_check")Yb3y pc ls rt ->
pc=Yh guestFn_bn254_pairing_check/\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q/\w2n q<=Yb3v.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(Yb3z _ _ Guard);subst at_call.
destruct(Yb3x _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left&_&_&Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(Qa0.YxT _ _ _ _ E))).
destruct Entry as(vs&Args&Look&_).
change(Yb3y)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yh guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
End Qa6i.

Module Qa6j.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG.
Local Opaque evaluate.
Import Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qak Qa5B Qbm Qa2j Qa6h.
Definition Yb41:=Yh guestFn_bn254_pairing_check.
Definition pair_body:=match first_while Yb41 with Some(While _ p)=>p|_=>panLang.Skip end.
Definition pair_guard:=Cmp asm.Lower(Var Local(strlit "i")) (Var Local(strlit "n_pairs")):exp 64.
Definition pair_loop:=While pair_guard pair_body.




Abbreviation Yb42:=(YdJ(YaX YCP)pair_body).
Import Qbr Qa6a QSH.
Definition Yb43:=1309720288254072318578631282303176487215519498.
Definition Yb44(p:prog 64):=match p with Seq(While _ _)_=>true|_=>false end.
Definition Yb45:=match normal_tail Yb44(strlit "n_pairs")Yb41 with Some p=>p|None=>panLang.Skip end.
Definition Yb46:=match Yb45 with Seq _ q=>q|_=>panLang.Skip end.






Abbreviation prefix_quote:=(YdJ(YaX YCP)(before_mark Yb44 Yb41)).
Abbreviation Yapc:=(YdJ(YaX(inverse_table Qa6D.Yazw))Yb46).
Import QpD Qnn.
Definition Yb47:=5180919557135.
Definition Yb48:=7094887353231421776903066116751113958866061.


Example checked_prefix:prefix_quote=Some Yb47.
Proof. vm_compute;reflexivity. Qed.


Definition Yb49 count:=YI pair_loop+(YI pair_loop+Yb43)*count.
Definition pair_loop_cost:=Yb49 Yb3v.
Definition Yb4A count:=Yb47+Yb49 count+Yb48.
Definition Yb4B:=Yb4A Yb3v.







Local Opaque pair_body YI YaX YCP source_work Ynt.


Local Opaque pair_loop Yb46 evaluate source_work.
End Qa6j.

Module Qa6k.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG.
Local Opaque evaluate.
Import Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qak Qa5B Qbm Qa2j Qa6j Qa6h QAQ Qa5U QUJ.
Definition Yb4C:=(inverse_table Qa6D.Yazw) |+ (strlit "bn254_pairing_check",Yb4B).
Definition Yb4D:=YOW Yb4C(strlit "pre_alt_bn128_pairing_check").
Abbreviation paid_dispatch_quote:=(YarY YKN Yb4D(strlit "pre_alt_bn128_pairing_check")YNK).
Import Qa6i Qav.
Definition Yb4E:=39809379277935734712148267198675288452418250709401114605982490.










Local Opaque YaX Yi Yb4B Yb4C Yb4D Yb4E.


Import Qa5q Q09 Qa5p.
Import GasLimit.
End Qa6k.

Module QoD.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6h Qa6i Qa6k Qak QN QU QQ Qa2u.
Open Scope N_scope.

Definition Yb4F(p:prog 64) :=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "bn254_pairing_check")|_=>false end.





Lemma Yb4G {F} mark target(u s:state 64 F)a b:
mark(Seq a b)=false ->caller_path mark target u(Seq a b)s ->
exists z,evaluate(a,s)=(None,z) /\caller_path mark target u b z.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
Lemma Yb4H {F} mark p(u s:state 64 F):
mark p=true ->caller_path mark p u p s ->u=s.
Proof. intros On P;inversion P;subst;congruence. Qed.

Import Qaa Qbm.



Definition charge_inputs {F} (s:state 64 F):=exists ev balance q rem,
code s=Yi/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Yba(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
Yb3u(w2n q)<dimword 64/\w2n balance<=200000000.
End QoD.

Module Qjm.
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
Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QA7 QB0 QbL QBt Qa0 QaD QaZ.


Local Opaque evaluate.
Definition Yb4I:exp 64:=Op Or[local_arg "q";panLang.Shift ast.Lsl(Const(n2w 1)) (local_arg "i")].
Definition bit_body:=Seq(YwU(strlit "i"))Ya7T.
Definition bit_loop:=While(Ya2N(strlit "i"))bit_body.
Definition Yb4J:=match Ya7T with Seq(Assign _ _ e)_=>e|_=>Const(n2w 0)end.
Definition Yb4K:=match Ya7T with Seq _(If e _ _)=>e|_=>Const(n2w 0)end.
Definition Yb4L:=match Ya7T with Seq _(If _(Seq(Assign _ _ e)_)_)=>e|_=>Const(n2w 0)end.
Definition small_quotient(q:word 64):=w2n q<2^32.

Lemma Yb4M x y bits:0<bits ->x<2^bits ->y<2^bits ->N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0)as[->|X0];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0)as[->|Y0];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0)as[->|NZ];[lia|].
apply(proj2(N.log2_lt_pow2(N.lor x y)bits ltac:(lia)));rewrite N.log2_lor.
apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia)))|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia)))];assumption.
Qed.
Lemma Yb4N {F} (s:state 64 F)q i v:
Ya s(strlit "q")q ->Ya s(strlit "i")i ->
small_quotient q ->w2n i<32 ->eval s Yb4I=Some v ->
exists w,v=ValWord w/\ small_quotient w.
Proof.
intros Q I Low Bits E;cbn[Yb4I local_arg eval extra.OPT_MMAP]in E;rewrite Q,I in E.
cbn[ValWord wordLang.word_sh]in E.
assert(Lt:(dimindex 64<=? w2n i)=false)by(apply N.leb_gt;change(w2n i<64);lia).
unfold wordLang.word_sh in E;rewrite Lt,Bool.andb_false_r in E.
change(Some(ValWord(word_or q(word_or(word_lsl(n2w 1) (w2n i)) (n2w 0))))=Some v)in E.
injection E as<-;eexists;split;[reflexivity|]. unfold small_quotient,word_or.
rewrite word_lsl_n2w;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63(w2n i));[lia|].
rewrite N.mul_1_l;change(w2n(n2w 0:word 64))with 0;rewrite !w2n_n2w,N.lor_0_r.
assert(S:2^w2n i<2^32)by(apply N.pow_lt_mono_r;lia).
change(dimword 64)with 18446744073709551616 in*.
assert(S64:2^w2n i<18446744073709551616)by(eapply N.lt_trans;[exact S|reflexivity]).
rewrite !(N.mod_small(2^w2n i)_ S64).
assert(O:=Yb4M(w2n q) (2^w2n i)32 ltac:(lia)Low S).
rewrite N.mod_small;[exact O|eapply N.lt_trans;[exact O|reflexivity]].
Qed.

Definition Yb4O {F} (s:state 64 F) :=exists i q,
Ya s(strlit "i")i/\ Ya s(strlit "q")q/\ w2n i<=32/\ small_quotient q.
Lemma Yb4P {F} (s t:state 64 F)i q:
Ya s(strlit "i")i ->Ya s(strlit "q")q ->
0<w2n i<=32 ->small_quotient q ->evaluate(bit_body,s)=(None,t) ->Yb4O t.
Proof.
intros I Q Range Low Run.
change bit_body with(Seq(YwU(strlit "i")) (Seq(Assign Local(strlit "r")Yb4J)
(If Yb4K(Seq(Assign Local(strlit "r")Yb4L) (Assign Local(strlit "q")Yb4I))Skip)))in Run.
destruct(Ya4 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcX _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(j:=(i-n2w 1)%w);set(u:=set_var(strlit "i") (ValWord j)s)in*.
assert(J:w2n j<32)by(unfold j;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n i);lia]).
destruct(Ya4 _ _ _ _ Tail)as(z&Shift&Branch);destruct(YcX _ _ _ _ Shift)as(rv&_& ->).
set(z:=set_var(strlit "r")rv u)in*.
assert(Slots:Ya z(strlit "q")q/\ Ya z(strlit "i")j).
{ unfold z,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Slots as(ZQ&ZI).
destruct(Yqd _ _ _ _ Branch)as[(flag&_&_&Take)| ->].
- destruct(Ya4 _ _ _ _ Take)as(z' &R&WriteQ);destruct(YcX _ _ _ _ R)as(v&_& ->).
set(b:=set_var(strlit "r")v z)in*.
assert(B:Ya b(strlit "q")q/\ Ya b(strlit "i")j).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcX _ _ _ _ WriteQ)as(x&X& ->).
destruct(Yb4N b q j x(proj1 B) (proj2 B)Low J X)as(w& -> &W).
exists j,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try apply(proj2 B);auto;lia.
- exists j,q;repeat split;auto;lia.
Qed.

Fixpoint assignments_only(p:prog 64) :=match p with
|Assign _ _ _|Skip=>true|Seq a b|If _ a b=>assignments_only a&&assignments_only b|_=>false end.
Lemma Yb4Q {F} p:assignments_only p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->r=None \/r=Some Error.
Proof.
induction p;intros Check st fin r E;try discriminate Check;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- injection E as<- <-;auto.
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;auto.
- apply Bool.andb_true_iff in Check as(A&B);rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[res u]eqn:L;destruct(IHp1 A _ _ _ L)as[Normal|Bad];subst res;[exact(IHp2 B _ _ _ E)|injection E as<- <-;auto].
- apply Bool.andb_true_iff in Check as(A&B);destruct(eval st e)as[[[v]| | ]|];try solve[injection E as<- <-;auto].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
Qed.

Lemma Yb4R {F} (s t:state 64 F) :
Yb4O s ->evaluate(bit_loop,s)=(None,t) ->Yb4O t.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->Inv E;rewrite evaluate_eqn in E;cbn[bit_loop evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct Inv as(i&q&I&Q&Small&Low).
cbn[Ya2N eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
destruct(Z.ltb_spec(Zs(n2w 0:word 64)) (Zs i))as[l|neg];[|injection E as<-;exists i,q;auto].
assert(Pos:0<w2n i)by(change(0<Zs i)%Z in l;unfold Zs in l;destruct(_<=?_)in l;lia).
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(bit_body,dec_clock s))as[res u]eqn:B.
destruct(Yb4Q bit_body eq_refl _ _ _ B)as[Normal|Bad];subst res;[|discriminate E].
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
apply(IH(clock u)ltac:(lia)u eq_refl);[exact(Yb4P(dec_clock s)u i q I Q ltac:(lia)Low B)|exact E].
Qed.

Import Qhu.
Theorem Yb4S {F} (s t:state 64 F)val:
evaluate(Yh guestFn_div64by32,s)=(Some(panSem.Return val),t) ->
exists q remainder,val=panSem.RStruct[ValWord q;remainder] /\ small_quotient q.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&s1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&s2&_&B2&_).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&s3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i") (ValWord(n2w 32)) (set_var(strlit "r")r0(set_var(strlit "q") (ValWord(n2w 0))s))).
change(evaluate(Seq bit_loop Ya7U,entry)=(Some(panSem.Return val),s3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(bit_loop,entry))as[r u]eqn:L.
destruct r as[r|];[injection B3 as -> ->;exfalso;exact(YL3(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)bit_loop eq_refl _ _ _ L)|].
assert(Init:Yb4O entry).
{ exists(n2w 32),(n2w 0);unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct(Yb4R entry u Init L)as(i&q&_&Q&_&Small).
change Ya7U with(panLang.Return(panLang.RStruct[local_arg "q";local_arg "r"]))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q in B3.
destruct(FLOOKUP(locals u)(strlit "r"))as[v|];[|discriminate].
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _;exists q,v;auto|discriminate].
Qed.

Import Qat QaE Qnn Qtw.
Local Opaque Yi Yh.
Fixpoint estimate_site(p:prog 64) :option(prog 64) :=
match p with
|Seq a(Dec name _ _ b as tail) =>if bool_decide(name=aga)then Some p else
match estimate_site a with Some q=>Some q|None=>estimate_site tail end
|Seq a b|If _ a b=>match estimate_site a with Some q=>Some q|None=>estimate_site b end
|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>estimate_site b|_=>None end.
Definition Yb4T:=match estimate_site(Yh guestFn_divmnu)with Some p=>p|None=>Skip end.
Definition Yb4U:=match Yb4T with Seq a _=>a|_=>Skip end.
Definition Yb4V:=match Yb4T with Seq _(Dec _ _ _(Seq _ b))=>b|_=>Skip end.
Example estimate_region_ast:Yb4T=Seq Yb4U(Dec aga One(Const(n2w 1)) (Seq YaA8 Yb4V)).
Proof. reflexivity. Qed.
Definition Yb4W:=match Yb4U with If g _ _=>g|_=>Const(n2w 0)end.
Definition Yb4X:=match Yb4U with If _(Seq _(Assign _ _ e))_=>e|_=>Const(n2w 0)end.
Definition Yb4Y:=map local_arg["ujn";"ujn1";"vtop"].
Definition Yb4Z:=Seq(Assign Local qhat(RField 0(local_arg "qr"))) (Assign Local(strlit "rhat") (RField 1(local_arg "qr"))).
Example estimate_ast:Yb4U=If Yb4W
(Seq(Assign Local qhat(Const(n2w 4294967295))) (Assign Local(strlit "rhat")Yb4X))
(DecCall(strlit "qr") (Comb[One;One]) (strlit "div64by32")Yb4Y Yb4Z).
Proof. reflexivity. Qed.

Lemma Yb4a {F} (s t:state 64 F)e value r:
eval s e=Some(ValWord value) ->
evaluate(Seq(Assign Local qhat e) (Assign Local(strlit "rhat")r),s)=(None,t) ->
Ya t qhat value.
Proof.
intros V E;destruct(Ya4 _ _ _ _ E)as(u&A&B);destruct(YcX _ _ _ _ A)as(w&W& ->).
rewrite V in W;injection W as<-;destruct(YcX _ _ _ _ B)as(z&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yb4b {F} (s t:state 64 F)g a b:
evaluate(If g a b,s)=(None,t) ->evaluate(a,s)=(None,t) \/evaluate(b,s)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| | ]|];try discriminate.
destruct(negb _);auto.
Qed.
Lemma Yb4c {F} (s t:state 64 F) :
code s=Yi ->evaluate(Yb4U,s)=(None,t) ->exists q,Ya t qhat q/\ small_quotient q.
Proof.
intros Code E;rewrite estimate_ast in E;destruct(Yb4b _ _ _ _ _ E)as[Take|Take];clear E;rename Take into E.
- exists(n2w 4294967295);split;[eapply Yb4a;[|exact E];reflexivity|reflexivity].
- destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&_&L&Call&Body& ->).
assert(D:FLOOKUP Yi(strlit "div64by32")=Some([(strlit "hi",One);(strlit "lo",One);(strlit "d",One)],(Yh guestFn_div64by32,Comb[One;One])))by(vm_compute;reflexivity).
assert(P:pc=Yh guestFn_div64by32).
{ rewrite Code in L;exact(lookup_body _ _ _ _ _ _ _ _ D L). }
subst pc;destruct(Yb4S _ _ _ Call)as(q&rem& -> &Bound).
exists q;split;[|exact Bound]. apply YcJ;[discriminate|].
eapply Yb4a;[|exact Body];cbn[local_arg eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Example correction_coefficients:loop_prices YI YaA8=Some(4,33).
Proof. reflexivity. Qed.
Definition Yb4d:=4+33*2^32.
Theorem Yb4e {F} (s mid t:state 64 F)r k:
mapped s ->evaluate(Yb4U,s)=(None,mid) ->
let entry:=set_var aga(ValWord(n2w 1))mid in
evaluate(YaA8,entry)=(r,t) ->r<>Some TimeOut ->
source_work YI YaA8 entry=Some k ->k<=Yb4d.
Proof.
intros Map Setup entry Run NT Work.
destruct(Yb4c _ _(proj1 Map)Setup)as(q&Q&Low).
assert(Slot:Ya entry qhat q)by
(unfold entry,qhat,aga,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
pose proof(YaA9 entry t r(YQ _ _ _ _ Setup Map)Run NT)as Ticks.
unfold YaA3 in Ticks;rewrite(Yv9 _ _ _ _ Slot)in Ticks.
pose proof(YaEC _ _ _ _ entry k correction_coefficients Work)as Fine.
rewrite Run in Fine;cbn[snd]in Fine;unfold Yb4d,small_quotient in*;destruct(bool_decide _)in Ticks;lia.
Qed.

Import Qa1P Qa1O Qc9 QtP QpD QbS QbW.
Definition Yb4f:=YdJ YaIq Yb4U.
Example estimate_price_checked:Yb4f=Some 1150.
Proof. reflexivity. Qed.

Definition tail_price:=normal_quote_using(division_loop_extra 1)YaIs Yb4V.
Definition Yb4g:=option_map(fun tail=>1+(1150+(2+(1+(Yb4d+tail)))))tail_price.
Local Transparent Yh.
Lemma Yb4h {F} n:tail_price=Some n -> @Ycm F YI Yb4V n.
Proof.
apply YBe;[apply YaIt|].
unfold Yb4V,Yb4T;cbn[Yh guestFn_divmnu body estimate_site];cbn[loop_obligations];repeat split;division_obligations.
Qed.
Local Opaque tail_price Yb4T Yb4U Yb4V Yb4d YaA8.
Theorem Yb4i {F} n:Yb4g=Some n -> @Ycm F YI Yb4T n.
Proof.
unfold Yb4g;destruct tail_price as[tail|]eqn:Cost;[|discriminate];intros[= <-]s r t k Map E NT W.
rewrite estimate_region_ast in E,W.
refine(YsB s _ _ 1150 _ _ _ r t k E NT W).
- intros o u h;apply(Ye6 _ YaIr Yb4U 1150 estimate_price_checked s o u h Map).
- intros mid Setup res last h Run Good Work;refine(YqP _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v[= <-]z o j;refine(YsB(set_var aga(ValWord(n2w 1))mid)YaA8 Yb4V Yb4d tail _ _ o z j).
+intros out fin price;apply(Yb4e s mid fin out price Map Setup).
+intros u Loop out fin price;apply(Yb4h tail Cost u out fin price).
exact(YQ _ _ _ _ Loop(YQ _ _ _ _ Setup Map)).
Qed.
Example region_price_checked:Yb4g=Some 1752440687144141325498.
Proof. vm_compute;reflexivity. Qed.
End Qjm.
