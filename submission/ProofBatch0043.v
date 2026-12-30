From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0028 ProofBatch0034 ProofBatch0005 ProofBatch0023 ProofBatch0004 ProofBatch0013 ProofBatch0006 ProofBatch0030 ProofBatch0012 ProofBatch0042 ProofBatch0014 ProofBatch0016 ProofBatch0015 ProofBatch0038 ProofBatch0037 ProofBatch0011 ProofBatch0018 ProofBatch0024 ProofBatch0026 ProofBatch0009 ProofBatch0001 ProofBatch0003 ProofBatch0025 ProofBatch0033 ProofBatch0039 ProofBatch0019 ProofBatch0022 ProofBatch0029 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0035 ProofBatch0027 ProofBatch0036.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.

Module QhU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbP QdK QaS Qhp.
Definition YcUw:=map strlit["htab_find_leaf";"memeq";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"].
Definition Yjgh:=fold_left Yp4 YcUw YK9.
Example setter_heap_checked:arena_check Yjgh(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YF6 {F} low:@Y5i(YaG low)F(Yh guestFn_htab_set).
Proof.
refine(Yp8 _(Ytr low)_ _ _ setter_heap_checked).
exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)YcUw
YK9(YazF low)).
Qed.

Import alignment.
Import finite_map.
Import Qat QbL Qae Qad QiZ QQ.
Definition YEs(gs:fmap mlstring(panSem.v 64)):=
exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\aligned 3 hp.
Lemma Y6U gs k v:
YaZF Global k=true ->YEs gs ->YEs(gs |+ (k,v)).
Proof.
intros Safe(hp & H & Al);exists hp;split;[|exact Al];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma YaMd {F}:@YtB YEs F YK9.
Proof.
intros f OK vs pc ls sh L s t value M(hp & Hp & Al)E;apply bool_decide_spec in OK;subst f.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(n & _ & Arg & ->).
destruct(YdK(set_locals ls s)t n value(proj1 M)Arg E)as(p & G & Room & Fit & _ & _ & Gl).
exists(Yaa p n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|apply aligned_align].
Qed.
Theorem YYJ {F}:@Y5i YEs F(Yh guestFn_htab_set).
Proof.
refine(Yp8 _ Y6U _ _ _ setter_heap_checked).
exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)YcUw
YK9 YaMd).
Qed.
End QhU.

Module QlU.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.






Lemma YiXT {F} (s:state 64 F)tab keys nodes order size stride cap pos next:
YxL s tab keys nodes order size stride cap pos next ->YSK s tab cap ->
exists heap,Yo s heap /\aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\
w2n order+(cap+1)*8<=w2n heap.
Proof.
intros(((_ & _ & _ & _ & _ & _ & _ & [_ K] & [_ N] & _ & [_ O]) & _) & _)
(ks & ns & ord & hp & K0 & N0 & O0 & AK & AN & AO & HP & AH & L).
rewrite K in K0;rewrite N in N0;rewrite O in O0;injection K0 as <-;injection N0 as <-;injection O0 as <-.
exists hp;auto 6.
Qed.
End QlU.

Module Qfo.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Definition YWf(r:option(result 64)) : Prop :=
match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _) => True | _=>False end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition Yctq p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->YWf r ->memory t addr=memory s addr.
Definition YaKn allow := forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->
lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->memory t addr=memory s addr.
Hypothesis Code:code start=Yi.
Lemma YjOB g b:Yctq b -> Yctq(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r R E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as <- <-;first[exact(D I)|exact(D Good)]].
all:refine(eq_trans(IH(clock u)ltac:(lia)u eq_refl t r _ E Good) (D I));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma YaGb special writes allow:YaKn allow ->
(forall p,special p=true -> Yctq p) ->
(forall a e,writes a e=true -> Yctq(Store a e)) ->
forall p,effect_body special writes allow p=true -> Yctq p.
Proof.
intros Env Special Stores p;induction p;cbn[effect_body];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply YjOB,IHp,Q|exact(Stores _ _ Q)].
all:intros st t r R E Good;pose proof(YN _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B Good).
- destruct v;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as <- <-;exact(D Good)|];rewrite(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E Good);exact(D I).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good)|exact(IHp2 B _ _ _ BR E Good)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
all:destruct(clock st=?0)eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof(Env _ _ _ _ _ Q L _ _ v(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof(Env _ _ _ _ _ A L _ _ v(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as <- <-.
exact(eq_trans(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good)D).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;reflexivity];destruct(_ && _)%bool;injection E as <- <-;reflexivity.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;reflexivity.
Qed.
End NormalEffects.
End Qfo.

Module Qei.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Fixpoint checked_frame_control(special:prog 64->bool) (allow:mlstring->bool) (p:prog 64) :=
if special p then true else match p with
| Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true
| Seq a b|If _ a b=>checked_frame_control special allow a && checked_frame_control special allow b
| While _ b|Dec _ _ _ b=>checked_frame_control special allow b
| Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
| DecCall _ _ f _ b=>allow f && checked_frame_control special allow b
| _=>false end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F -> Prop).
Definition YEH p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->YWf r ->P(Yl s) ->P(Yl t).
Definition YwI allow := forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->
lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->P(Yl s) ->P(Yl t).
Hypothesis Code:code start=Yi.
Lemma YaII g b:YEH b -> YEH(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r R E Good Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as <- <-;first[exact(D I Initial)|exact(D Good Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good(D I Initial));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma YKw special allow:YwI allow ->
(forall p,special p=true -> YEH p) ->
forall p,checked_frame_control special allow p=true -> YEH p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply YaII,IHp,Q].
all:intros st t r R E Good Initial;pose proof(YN _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B Good Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as <- <-;exact(D Good Initial)|];apply(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact Initial].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Initial)|exact(IHp2 B _ _ _ BR E Good Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof(Env _ _ _ _ _ Q L _ _ v(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;exact(D Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as <- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof(Env _ _ _ _ _ A L _ _ v(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(D Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as <- <-.
exact(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good(D Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;exact Initial];destruct(_ && _)%bool;injection E as <- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;exact Initial.
Qed.
End NormalEffects.
End Qei.

Module QagD.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Local Opaque Yi evaluate.
Section Reach.
Context {F:Type} (mark:prog 64->bool) (allow closure:mlstring->bool)
(root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(YaE mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:YwI root start P allow.
Local Abbreviation check := (checked_frame_control(fun _=>false)allow).
Lemma YfCc target s:
check root=true ->P(Yl start) ->reached root start target s ->mark target=true ->P(Yl s).
Proof.
intros Checked Initial Reach Observe.
pose proof(YKw root start P Code(fun _=>false)allow Calls
ltac:(intros;discriminate))as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true /\ P(Yl s))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YDk _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Bound].
- destruct(negb _);right;tauto.
- left;eapply Yeh;[exact Table|exact C|eassumption|apply Subs].
destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply Yeh;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;assumption.
- right;split;[exact Check|]. eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Bound].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. pose proof H as Entry;destruct H as(vs & Args & Look & Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit
(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Bound). }
destruct Path as[Closed|[_ Safe]];[pose proof(YaT _ _ Table target s target s(YN _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Safe].
Qed.
End Reach.
End QagD.

Module QDf.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaP Qax.
Local Opaque Yi evaluate.

Fixpoint local_path_check key(callee:funname->bool) (p:prog 64) :=
match p with
| Dec name _ _ q=>negb(bool_decide(name=key)) &&local_path_check key callee q
| Seq a b=>framed key a &&local_path_check key callee a &&local_path_check key callee b
| If _ a b=>local_path_check key callee a &&local_path_check key callee b
| While _ b=>framed key b &&local_path_check key callee b
| DecCall name _ f _ q=>negb(bool_decide(name=key)) &&callee f &&local_path_check key callee q
| Call(Some(_,Some _))_ _=>false
| Call _ f _=>callee f
|_=>true end.

Lemma YaAe {F} mark callee key root(start:state 64 F):
forallb(YaE mark callee)(functions guestAst)=true ->code start=Yi ->
local_path_check key callee root=true ->
forall target s,reached root start target s ->mark target=true ->
FLOOKUP(locals s)key=FLOOKUP(locals start)key.
Proof.
intros Table Code Checked target s Reach Observe.
assert(Path:excludes_site mark callee target=true \/
(local_path_check key callee target=true /\FLOOKUP(locals s)key=FLOOKUP(locals start)key)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YDk _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[local_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. rewrite(Ybl _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- left;eapply Yeh;[exact Table|exact C|eassumption|].
destruct kind as[[dst[handler|]]|];[discriminate Check|exact Check|exact Check].
- left;eapply Yeh;[exact Table|exact C|eassumption|tauto].
- right;split;[tauto|exact Bound].
- right;split;[cbn[local_path_check];apply andb_true_iff;tauto|].
rewrite(Ybl _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaT _ _ Table target s target s(YN _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.
End QDf.

Module Qls.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QDf Qjb Qo2 QU.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Definition Yd3t(p:prog 64) := match p with
|Call(Some(None,None))f(Var Local k::_) =>bool_decide(f=strlit "htab_set" /\ k=strlit "dst")
|_=>false end.
Definition YlFA:= Eval vm_compute in grow_preparation 18[strlit "htab_item";strlit "htab_set"].
Definition Ybmd f:=existsb(fun g=>bool_decide(f=g))YlFA.
Example union_local_checked:
forallb(YaE Yd3t Ybmd)(functions guestAst)=true /\
local_path_check(strlit "dst")Ybmd union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example union_decl:
FLOOKUP Yi(strlit "htab_union_into")=
Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End Qls.

Module QjT.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Definition Yd3p(f:mlstring) := bool_decide(f=strlit "htab_item" \/ f=strlit "htab_set").
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation item_body := (Yh guestFn_htab_item).
Local Abbreviation setter := (Yh guestFn_htab_set).
Local Opaque evaluate Yi.
Section Union.
Context {F:Type} (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Write:forall entry finish v,reached union_body start setter entry ->
evaluate(setter,entry)=(Some(panSem.Return v),finish) ->P(Yl entry)->P(Yl finish).
Lemma YhlB:YwI union_body start P Yd3p.
Proof.
intros f vs p ls rt Allow Lookup s t v Site Run Initial.
apply bool_decide_spec in Allow as[->| ->].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item).
exact(YKw union_body start P Code(fun _=>false) (fun _=>false)
ltac:(intros ff vv pp ll rr H;discriminate H)ltac:(intros p H;discriminate H)
item_body eq_refl s t _ Site Run I Initial).
- lookup_merge_table_body Lookup(Yh guestFn_htab_set). exact(Write _ _ _ Site Run Initial).
Qed.
Theorem YcEH p s: P(Yl start) ->
reached union_body start p s ->Yd3t p=true ->P(Yl s).
Proof.
assert(Subs:forall f,Yd3p f=true ->Ybmd f=true).
{ intros f H;apply bool_decide_spec in H as[->| ->];vm_compute;reflexivity. }
apply(YfCc Yd3t Yd3p Ybmd union_body start P
(proj1 union_local_checked)Subs Code YhlB p s eq_refl).
Qed.
Theorem YbAB t v: evaluate(union_body,start)=(Some(panSem.Return v),t) ->
P(Yl start)->P(Yl t).
Proof.
intros Run Initial;exact(YKw union_body start P Code(fun _=>false)
Yd3p YhlB ltac:(intros p H;discriminate H)union_body eq_refl
start t _(reached_root _ _)Run I Initial).
Qed.
End Union.
End QjT.

Module QlW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.



Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).


Section Union.
Context {F:Type} (start:state 64 F) (tab:word 64).
Hypothesis M:mapped start.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Args:forall s,reached union_body start setter s ->
exists key value,Ya s(strlit "t")tab /\ Ya s(strlit "key")key /\
Ya s(strlit "value")value /\ w2n key+32+7<=w2n tab.






End Union.
End QlW.

Module QLZ.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition Ybmc:list(exp 64):=[Var Local(strlit "dst");RField 1(Var Local(strlit "s"));RField 2(Var Local(strlit "s"))].
Definition YGa:prog 64:=Call(Some(None,None))(strlit "htab_set")Ybmc.
Definition YddN(xs:list(exp 64)):=match xs with
|[Var Local d;RField i(Var Local x);RField j(Var Local y)] =>
bool_decide(d=strlit "dst" /\ i=1 /\ x=strlit "s" /\ j=2 /\ y=strlit "s")
|_=>false end.
Lemma YlFx xs:YddN xs=true ->xs=Ybmc.
Proof.
destruct xs as[|a[|b[|c[|z zs]]]];try discriminate;destruct a;try discriminate;destruct v;try discriminate;
destruct b;try discriminate;destruct b;try discriminate;destruct v;try discriminate;
destruct c;try discriminate;destruct c;try discriminate;destruct v;try discriminate.
cbn[YddN];intro H;apply bool_decide_spec in H as[-> [-> [-> [-> ->]]]];reflexivity.
Qed.
Definition Yd6u(p:prog 64):=match p with
| Call(Some(None,None))f xs=>YJk f &&negb(YddN xs)
| Call _ f _|DecCall _ _ f _ _=>YJk f
|_=>false end.
Example union_set_arguments_checked:
forallb(YaE Yd6u Ybmd)(functions guestAst)=true /\
excludes_site Yd6u Ybmd union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YgtP p args: YJ p(strlit "htab_set")args ->Yd6u p=false ->
p=YGa /\ args=Ybmc.
Proof.
destruct p;cbn[YJ];try contradiction;intros[-> ->]Safe.
- destruct o as[[[[k nm]|][h|]]|];cbn[Yd6u YJk]in Safe;try discriminate Safe.
change(negb(YddN args)=false)in Safe.
apply negb_false_iff,YlFx in Safe;subst;auto.
- discriminate Safe.
Qed.
Local Opaque evaluate Yi.
Theorem YapF {F} (start entry:state 64 F)tab:
code start=Yi ->Ya start(strlit "dst")tab ->reached union_body start setter entry ->
exists caller key val,reached union_body start YGa caller /\
Ya entry(strlit "t")tab /\Ya entry(strlit "key")key /\Ya entry(strlit "value")val /\
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
Yl entry=Yl caller.
Proof.
intros Code Dst Reach.
destruct(Ygb YF5(fun _=>false)YJk(proj1 setter_incoming_checked)
(proj2 setter_incoming_checked)union_body start entry setter Code eq_refl eq_refl Reach eq_refl)
as(site & caller & At & Edge & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(YgtP site args Here(YaT _ _(proj1 union_set_arguments_checked)
_ _ _ _ Code(proj2 union_set_arguments_checked)At))as[-> ->].
pose proof(YaAe Yd3t Ybmd(strlit "dst")union_body start
(proj1 union_local_checked)Code(proj2 union_local_checked)_ _ At eq_refl)as Pres.
destruct Enter as(vals & Args & Lookup & Clock);rewrite(YN _ _ Code _ _ At)in Lookup.
destruct(YYK vals ls rt Lookup)as(d & key & val & -> & T & K & V).
assert(D:eval caller(Var Local(strlit "dst"))=Some(ValWord tab)).
{ change(FLOOKUP(locals caller)(strlit "dst")=Some(ValWord tab));rewrite Pres;exact Dst. }
cbn[Ybmc extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval caller(RField 1(Var Local(strlit "s"))))eqn:Key;[|discriminate Args].
destruct(eval caller(RField 2(Var Local(strlit "s"))))eqn:Val;[|discriminate Args].
cbn in Args;injection Args as <- -> ->. exists caller,key,val;repeat split;assumption.
Qed.
End QLZ.

Module Qag8.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import QcR QhL QaU QfD Qa8 Qc2 Qaa.
Fixpoint scope_route(ds:list lexical_edge)(mark:prog 64->bool)(scope:prog 64):Prop:=
match ds with[]=>True|_::rest=>let m:=path_mark rest mark in
excludes_site(YhI m(Yi6 m))(fun _=>true)scope=true /\m scope=false /\
scope_route rest mark scope end.
Theorem Ybxg {F} ds mark body goal scope(initial start last:state 64 F):
unique_route ds mark body goal ->scope_route ds mark scope ->code initial=Yi ->
reached QG.entry_call initial scope start ->reached scope start goal last ->
exists entry,reached scope start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Scope C Enter R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(((D & P) & Only & _ & _) & Tail).
destruct Scope as(Allowed & Off & Rest).
destruct(IH b Tail Rest C Enter R)as(u & At & Steps).
pose proof(YN _ _ C _ _ Enter)as Code.
destruct(Ygb _ _ _ D P scope start u b Code Allowed Off At(Ybmh _ _ _ _ Tail))
as(parent & x & Site & Run & [Match|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C(Yn _ _ _ _ _ _ Enter Site)Match)as In.
rewrite Only in In;destruct In as[<-|[]]. exists x;split;[exact Site|exists b,u;auto].
Qed.
End Qag8.

Module Qaad.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Definition YBM:=match Yh guestFn_htab_union_into with
|Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YeCg:=[binding_tail;seq_first;conditional_yes].
Definition Yfgw(p:prog 64):=match p with
|Call(Some(None,None))f args=>YJk f &&YddN args|_=>false end.
Example item_write_route:unique_route YeCg Yfgw YBM YGa.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YJS:=match YBM with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition item_if:=match YJS with Seq b _=>b|_=>Skip end.
Definition item_guard:=match item_if with If g _ _=>g|_=>Const(n2w 0)end.
Definition Yadh:=match YJS with Seq _ a=>a|_=>Skip end.
Lemma YbCU:YBM=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]YJS.
Proof. reflexivity. Qed.
Lemma Ybgl:YJS=Seq item_if Yadh.
Proof. reflexivity. Qed.
Lemma guard_shape:item_if=If item_guard YGa Skip.
Proof. reflexivity. Qed.
Example item_decl:FLOOKUP Yi(strlit "htab_item")=
Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qag8.
Theorem Yk3o {F} scope(initial start caller:state 64 F)key:
code initial=Yi ->reached QG.entry_call initial scope start ->
scope_route YeCg Yfgw scope ->reached scope start YGa caller ->
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->
exists x entry finish ret, (exists ls rt,QJ.entry_call x(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt /\ entry=set_locals ls(dec_clock x)) /\
reached scope start YBM x /\
reached scope start item_body entry /\
evaluate(item_body,entry)=(Some(panSem.Return ret),finish) /\
caller=set_var(strlit "s")ret(set_locals(locals x)finish) /\
(exists flag,eval caller item_guard=Some(ValWord flag) /\ flag<>n2w 0).
Proof.
intros C0 Entered Scope At Key;pose proof(YN _ _ C0 _ _ Entered)as Code.
destruct(Ybxg _ _ _ _ _ _ _ _ item_write_route Scope C0 Entered At)as(x & X & p & y & A & Bind & q & z & B & SeqStep & u & last & C & IfStep & Id & End).
change(Some YJS=Some p)in A;injection A as <-.
change(Some item_if=Some q)in B;injection B as <-.
change(Some YGa=Some u)in C;injection C as <-;subst last.
rewrite guard_shape in IfStep;inversion IfStep;subst.
rewrite Ybgl in SeqStep;inversion SeqStep;subst.
rewrite YbCU in Bind;inversion Bind;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(YN _ _ Code _ _ X),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof H as Enter;
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(YN _ _ Code _ _ X),item_decl in Look;destruct(_ && _)%bool in Look;[injection Look as Eq EqLs EqSh;subst body|discriminate Look]end.
exists x,(set_locals ls(dec_clock x)),u,val;split;[do 2 eexists;split;[exact Enter|reflexivity]|].
split;[exact X|split;[eapply reached_child;[exact X|rewrite YbCU;eapply bound_run;exact Enter]|]].
split;[exact H9|split;[reflexivity|exists w;split;[exact H5|]]].
intro Z;subst w;discriminate H4.
Qed.
End Qaad.

Module Qazi.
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
Import QU QN QT QZ Qac Qat Qd0 QaI Qbd QmG QaX Qgn.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Definition Ybgj:=match item_body with Seq _ q=>q|_=>Skip end.
Definition Ycp4:exp 64:=Op Add[YeB 48;Panop Mul[Var Local(strlit "ordinal");Const(n2w 8)]].
Lemma YeCd {F} (s:state 64 F)tab ord index leaf:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yaj s tab 48 ord ->
memory s(Ye8 ord index)=Word leaf ->forall v,
eval s(panLang.Load One Ycp4)=Some v ->v=ValWord leaf.
Proof.
intros T I[D O]Cell v L.
pose proof(Ydn s tab 48 ord T D O)as Read.
assert(A:eval s Ycp4=Some(ValWord(Ye8 ord index))).
{ unfold Ycp4;cbn[eval extra.OPT_MMAP];rewrite Read,I.
change(Some(ValWord(ord+((index*n2w 8)+n2w 0))%w)=Some(ValWord(Ye8 ord index)));
rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite Cell in L;injection L as <-;reflexivity|discriminate L].
Qed.
Theorem Ycp5 {F} (s t:state 64 F)tab keys stride ord index leaf ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
Yaj s tab 32 keys ->Yaj s tab 8 stride ->Yaj s tab 48 ord ->
memory s(Ye8 ord index)=Word leaf ->
evaluate(Ybgj,s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct[ValWord(n2w 1);ValWord(keys+leaf*stride)%w;v].
Proof.
intros T I[KD KC] [SD SC]O Cell Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl & u & L & E & ->).
change(eval s(panLang.Load One Ycp4)=Some vl)in L.
pose proof(YeCd _ _ _ _ _ T I O Cell vl L)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in *.
assert(Ta:Ya a(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs & u2 & S & E2 & ->).
change(eval a(YeB 8)=Some vs)in S.
rewrite(Ydn a tab 8 stride Ta SD SC)in S;injection S as <-.
set(b:=set_var(strlit "stride")(ValWord stride)a)in *.
assert(Tb:Ya b(strlit "t")tab)by(apply Yav;[discriminate|exact Ta]).
assert(Lb:Ya b(strlit "leaf")leaf)by(apply Yav;[discriminate|apply YaS]).
assert(Sb:Ya b(strlit "stride")stride)by apply YaS.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk & u3 & K & E3 & ->).
change(eval b(Op Add[YeB 32;Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]])=Some vk)in K.
cbn[eval extra.OPT_MMAP]in K;rewrite(Ydn b tab 32 keys Tb KD KC),Lb,Sb in K.
change(Some(ValWord(keys+((leaf*stride)+n2w 0))%w)=Some vk)in K;rewrite(proj1 WORD_ADD_0)in K;injection K as <-.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v & u4 & V & R & ->).
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as <- _|discriminate R].
exists v;reflexivity.
Qed.

Definition Ycp3:=Cmp NotLower(Var Local(strlit "ordinal")) (YeB 24).
Definition empty_item:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)].
Definition Ybu0:prog 64:=panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]).
Theorem Ybgk {F} (s t:state 64 F)tab index count ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yaj s tab 24 count ->
evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ (w2n index<w2n count /\evaluate(Ybgj,s)=(Some(panSem.Return ret),t)).
Proof.
intros T I[D C]E;change(evaluate(Seq(If Ycp3 Ybu0 Skip)Ybgj,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
unfold Ycp3 in E;cbn[evaluate_body eval]in E;rewrite I,(Ydn _ _ _ _ T D C)in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n index)(w2n count))as[In|Out];
cbn[negb]in E.
- change(evaluate(Ybgj,s)=(Some(panSem.Return ret),t))in E || idtac.
rewrite ?(evaluate_eqn Skip)in E;right;auto.
- change(evaluate(Ybu0,s)=(Some(panSem.Return ret),t))in E || idtac.
rewrite ?(evaluate_eqn Ybu0)in E;cbn[Ybu0 evaluate_body eval extra.OPT_MMAP]in E.
change((Some(panSem.Return empty_item),empty_locals s)=(Some(panSem.Return ret),t))in E.
injection E as <- _;left;reflexivity.
Qed.
End Qazi.

Module QlX.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import list.
Import asm.
Import QbD Qaad Qag8 QLZ QG Qazi Qaa.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation item_body := (Yh guestFn_htab_item).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition Yfu9(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "htab_item")|_=>false end.
Example item_scope_layout:
scope_route YeCg Yfgw union_body /\
forallb(YaE Yfu9 Ybmd)(functions guestAst)=true /\
local_path_check(strlit "src")Ybmd union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yjjj {F} (x:state 64 F)ls rt src:
code x=Yi ->Ya x(strlit "src")src ->QJ.entry_call x(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt ->
exists i,FLOOKUP ls(strlit "t")=Some(ValWord src) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C Src(vals & Args & Look & Clock);cbn[extra.OPT_MMAP eval]in Args;rewrite Src in Args.
destruct(FLOOKUP(locals x)(strlit "i"))as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Good in Look;[|discriminate Look].
injection Look as <- <-;apply andb_true_iff in Good as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of v |- _=>destruct(Ye4 v(eq_sym H))as(i & ->)end.
eexists;split;reflexivity.
Qed.
End QlX.

Module Qlw.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import list.
Import asm.
Import QbD Qaad Qag8 QLZ QG Qazi Qaa.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation item_body := (Yh guestFn_htab_item).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QlX QZ Qat Qd0 QaI.
Local Opaque evaluate Yi.
Definition YbcB {F} (s:state 64 F)tab(accept:word 64 -> Prop) :=
exists count,Yaj s tab 24 count /\ forall index,w2n index<w2n count ->
exists keys stride ord leaf,Yaj s tab 32 keys /\Yaj s tab 8 stride /\
Yaj s tab 48 ord /\memory s(Ye8 ord index)=Word leaf /\accept(keys+leaf*stride)%w.
Theorem Ycib {F}(s t:state 64 F)tab index accept ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
YbcB s tab accept ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ exists key value,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;value] /\
accept key.
Proof.
intros T I(count & C & Rows)Run;destruct(Ybgk _ _ _ _ _ _ T I C Run)as[E|(In & Body)];
[now left|right]. destruct(Rows index In)as(keys & stride & ord & leaf & K & S & O & Read & Fits).
destruct(Ycp5 _ _ _ _ _ _ _ _ _ T I K S O Read Body)as(v & E).
do 2 eexists;split;[exact E|exact Fits].
Qed.

Theorem Ydnd {F}(initial start entry:state 64 F)src dst accept:
code initial=Yi ->reached QG.entry_call initial union_body start ->
Ya start(strlit "src")src ->Ya start(strlit "dst")dst ->reached union_body start setter entry ->
YbcB entry src accept ->
exists key value,Ya entry(strlit "t")dst /\Ya entry(strlit "key")key /\
Ya entry(strlit "value")value /\ accept key.
Proof.
intros C Scope Src Dst At Placed;pose proof(YN _ _ C _ _ Scope)as Code.
destruct(YapF start entry dst Code Dst At)as(caller & key & value & Site & T & K & V & Project & Frame).
destruct(Yk3o _ initial start caller key C Scope(proj1 item_scope_layout)Site Project)
as(x & en & finish & ret & (ls & rt & Enter & ->) & X & En & Run & -> & flag & Flag & Nonzero).
pose proof(YaAe Yfu9 Ybmd(strlit "src")union_body start
(proj1(proj2 item_scope_layout))Code(proj2(proj2 item_scope_layout))YBM x X eq_refl)as Eq.
assert(Sx:Ya x(strlit "src")src)by(unfold Ya;rewrite Eq;exact Src).
destruct(Yjjj x ls rt src(YN _ _ Code _ _ X)Sx Enter)as(i & Tab & Ord).
pose proof(YBX(fun s:state 64 F=>s)(fun _=>false)
ltac:(intros f H;discriminate H)item_body eq_refl _ _ _(YN _ _ Code _ _ En)Run)as Fr.
assert(P:YbcB(set_locals ls(dec_clock x))src accept).
{ change(YbcB(Yl(set_locals ls(dec_clock x)))src accept).
change(YbcB(Yl entry)src accept)in Placed.
rewrite Frame in Placed;change(YbcB(Yl finish)src accept)in Placed.
rewrite <-Fr;exact Placed. }
destruct(Ycib(set_locals ls(dec_clock x))finish src i accept ret Tab Ord P Run)as[->|(other & v & -> & Fits)].
- change(eval(set_var(strlit "s")empty_item(set_locals(locals x)finish))
(Cmp NotEqual(RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)))=Some(ValWord flag))in Flag;cbn[eval set_var set_locals locals empty_item]in Flag;rewrite FLOOKUP_UPDATE in Flag.
injection Flag as <-;exfalso;apply Nonzero;reflexivity.
- cbn[eval set_var set_locals locals]in Project;rewrite FLOOKUP_UPDATE in Project;injection Project as <-.
exists other,value;repeat split;assumption.
Qed.
End Qlw.

Module QaqI.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Section Union.
Context {F:Type} (initial start:state 64 F) (src dst:word 64).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.








End Union.
End QaqI.

Module QcCa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb Qbea QwW Qad Qja QQ QZ.
Import QkN Qd0 QaI.
Import Qid.
Import QlN QlD Qvx Qki QHa.
Import QbcW.
Import Qbhu Qbhv.
Theorem Yf4d {F} (s t:state 64 F)tab heap old cap stride:
code s=Yi ->Ya s(strlit "t")tab ->YZu s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
Yj s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
exists nodes,Yj t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall i,w2n i<=cap ->memory t(Ye8 nodes i)=memory s(Ye8 old i).
Proof.
intros C T(Hp & D & Cap & Ds & S)Low Lim Old Al Lo Hi Fit Large E;unfold Yt0 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(YiXX entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
Lemma YiW4 {F} (s t:state 64 F)tab heap cap stride:
code s=Yi ->Ya s(strlit "t")tab ->YZu s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YjO cap stride ->YjW cap stride ->
evaluate(Yt0,s)=(None,t) ->Yj t tab 56=Yj s tab 56.
Proof.
intros C T(Hp & D & Cap & Ds & S)Low Lim Fit Large E;unfold Yt0 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(YiYf entry u tab heap cap stride 56 _ eq_refl C eq_refl Hp Low Lim D Cap Ds S Fit Large R).
Qed.
End QcCa.

Module QbmN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qacg Q1E Qvx.
Import QcCa Qki QaoI.
Theorem YcR3 {F} (s t:state 64 F)tab heap old order idx cap stride ret:
code s=Yi ->YlR tab old order cap ->Yj s tab 40=Word old ->Yj s tab 48=Word order ->
Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,Yj t tab 40=Word nodes /\Yj t tab 48=Word ord /\
aligned 3 nodes /\aligned 3 ord /\w2n heap<=w2n nodes /\YlR tab nodes ord(2*cap) /\
Yj t tab 56=Yj s tab 56 /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbJ nodes i(n2w(8*lane)))=memory s(YbJ old i(n2w(8*lane)))) /\forall j,w2n j<=cap ->memory t(Ye8 ord j)=memory s(Ye8 order j).
Proof.
intros Code R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run.
pose proof R as(Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).

destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord idx)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(H:YZu two tab heap cap stride)by(unfold YZu;auto).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt0,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
pose proof(YbZ0 two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yj u tab 64=Yj two tab 64)in K.
assert(Slot:Yaj u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YdxK two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(Yf4c two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(copied & Ptr & AN & Above & Copy).
destruct(Yf4d two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(slots & OPtr & AOrd & _ & OrdCopy).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in OPtr;injection OPtr as <-.
pose proof R2 as(Lo2 & NR2 & OR2).
pose proof(YaNU u finish tab idx ret Tu Slot End)as Keep.
assert(Header:forall f,f<64 ->Yj finish tab f=Yj u tab f).
{ intros f SmallF;unfold Yj;apply Keep;intro Eq;apply Ydg in Eq;[lia|change(f<18446744073709551616);lia|reflexivity]. }
exists nodes,ord;split;[change(Yj finish tab 40=Word nodes);rewrite Header by lia;exact NP|].
split;[change(Yj finish tab 48=Word ord);rewrite Header by lia;exact OP|].
split;[exact AN|split;[exact AOrd|split;[exact Above|split;[exact R2|]]]].
split;[change(Yj finish tab 56=Yj two tab 56);rewrite Header by lia;exact(YiW4 two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)|split].
- intros i lane I L;change(memory finish(YbJ nodes i(n2w(8*lane)))=memory two(YbJ old i(n2w(8*lane)))).
rewrite Keep;[exact(Copy i lane I L)|intro Eq;apply(f_equal w2n)in Eq;rewrite YbTZ,!Yq in Eq by(pose proof(w2n_lt ord);lia);lia].
- intros j J;change(memory finish(Ye8 ord j)=memory two(Ye8 order j)).
rewrite Keep;[exact(OrdCopy j J)|intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs ord j(2*cap)OR2 ltac:(lia)),Yq in Eq by(pose proof(w2n_lt nodes);lia);lia].
Qed.
End QbmN.

Module QbvV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Q4T QgP Qd0 QYM QYB.
Theorem YgSa {F} (s t:state 64 F)tab old prior nodes order root bytes pos nl cap live tag p n d:
mapped t ->sourceBase<=w2n nodes ->aligned 3 nodes ->YlR tab nodes order(2*cap) ->
memaddrs t=memaddrs s ->Yj t tab 56=Yj s tab 56 ->
(forall i k,w2n i<=cap ->k<4 ->memory t(YbJ nodes i(n2w(8*k)))=memory s(YbJ old i(n2w(8*k)))) ->
(forall j,w2n j<=cap ->memory t(Ye8 order j)=memory s(Ye8 prior j)) ->
w2n nl<=cap ->w2n(pos+n2w 1)%w<=cap ->
YMK s tab old prior root bytes pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
YMK t tab nodes order root bytes pos nl(2*cap)live tag /\insertion_parent live tag(YlN t nodes)root d p n.
Proof.
intros M Base Al(Lo & NR & OR)Dom H Copy OC BL Count((D & Root) & Tree & (Tag & DT) & Back & Entries)Par.
change(w2n Yy)with 2952790016 in OR;pose proof Tree as(_ & _ & B & _).
assert(Domain:forall i k,w2n i<=cap ->k<4 ->memaddrs t(YbJ nodes i(n2w(8*k)))).
{ intros i k Ix K;rewrite(proj2 M);apply Y5E;rewrite YbTZ.
- rewrite Yq by(pose proof(w2n_lt order);lia);lia.
- rewrite Yq by(pose proof(w2n_lt order);lia);change(w2n nodes+8*(4*w2n i+k)<2952790016);lia.
- apply aligned_iff;rewrite Yq by(pose proof(w2n_lt order);lia).
apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+8*(4*w2n i+k))mod 8=0);lia. }
assert(Tr:YIN t nodes root(bytes*n2w 8)%w cap live tag).
{ apply(YgYc s t old nodes root _ cap live tag Tree).
intros i off L In;assert(Ix:w2n i<=cap)by exact(B i L).
assert(Lane:exists k,off=8*k /\ k<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(k & -> & K);split;[exact(Copy i k Ix K)|intros _;exact(Domain i k Ix K)]. }
split.
- split;[split;[rewrite Dom;exact D|rewrite H;exact Root]|split].
+ destruct Tr as(O & Top & Bound & Parents);split;[exact O|split;[exact Top|split]].
* intros i L;specialize(Bound i L);lia.
* intros i L Leaf;destruct(Parents i L Leaf)as(Ord & Parent);split;[lia|].
intros Diff;destruct(Parent Diff)as(V & Internal & Grand);split;[exact V|split;[exact Internal|lia]].
+ split;[split;[unfold Yfa;change 24 with(8*3);rewrite Copy by lia;exact Tag|exact(Domain nl 3 BL ltac:(lia))]|].
split;[unfold Yfa;change 16 with(8*2);rewrite Copy by lia;exact Back|].
intros j J;destruct(Entries j J)as(i & Val & L);exists i;split;[rewrite OC by lia;exact Val|exact L].
- destruct Par as[R|(V & Cut & Edge)];[left;exact R|right;split;[exact V|split;[exact Cut|]]].
pose proof(Copy p 1(B p V)ltac:(lia))as Left;pose proof(Copy p 2(B p V)ltac:(lia))as Right.
change(8*1)with 8 in Left;change(8*2)with 16 in Right;unfold YlN,Yfa in *;rewrite Left,Right;exact Edge.
Qed.
End QbvV.

Module QbB6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Theorem YdxQ {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,YdP t tab heap nodes ord count size stride(2*cap) /\
YMK t tab nodes ord root(n2w size)pos nl(2*cap)live tag /\insertion_parent live tag(YlN t nodes)root d p n.
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End[Greater Bound]BL Fit Large Run.
destruct Lay as(R & KLo & KEnd & P & Width & Len & Str & K & N & Count & O).
pose proof R as(Lo & NR & OR).
destruct(YcR3 s t tab heap old order idx cap stride ret(proj1 M)R(proj2 N) (proj2 O)T Head Hp Lim Al AO End Greater Fit Large Run)as(nn & oo & PN & PO & AN & _ & Above & R2 & Root & Copy & OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YgSa s t tab old order nn oo root(n2w size)pos nl cap live tag p n d(YP _ _ _ _ Run M)ltac:(lia)AN R2 Dom Root Copy OC BL P Stage Par)as(Stage2 & Par2).
assert(Slots:YaHB s tab size count).
{ split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n Yy)with 2952790016 in Lim.
destruct(YbHz s t tab heap idx size stride count cap ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Slots(conj Greater Bound)ltac:(lia)Width ltac:(change(dimword 64)with 18446744073709551616;nia)Run)
as(nodes & ord & stop & Layout & _).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & [_ Node] & _ & [_ Order]).
rewrite Node in PN;injection PN as <-;rewrite Order in PO;injection PO as <-.
split;[exact(proj1(YaSt s t tab heap idx cap stride ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run))|exists nodes,ord;auto].
Qed.
End QbB6.

Module Qb8f.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP.
Import Q27 Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q3Z Q8k QkU Qk3.
Import QIC QiL.
Import Qmi.
Import Qaas Q4T.
Lemma YeKj {F G}(s:state 64 F)(t:state 64 G)old nodes bits live tag stored copied n witness d nl key side:
Yqv s old bits live tag ->Yqv t nodes bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t old nodes bits live tag ->
(forall i q,(live i \/i=nl) ->w2n q<w2n bits ->Yc6 t(copied i)q=Yc6 s(stored i)q) ->
Yc6 t key d=Yc6 s key d ->
Y2k s old bits live tag stored n witness d nl key side ->
Y2k t nodes bits live tag copied n witness d nl key side.
Proof.
intros Old New Sub Small Links Stable External(Facts & Query & Copied & Prior).
pose proof(Ya6t s t old nodes bits live tag stored copied n witness d side Old New Sub Small Links
(fun i q L _ B=>Stable i q(or_introl L)B)Facts)as Part.
destruct Facts as(Path & _).
assert(Witness:live witness)by(exact(proj1(Yay6 s s old old bits live tag Old n witness ltac:(intros i b _ _;reflexivity)Path Sub))).
split;[exact Part|split;[exact(eq_trans External Query)|split]].
- rewrite(Stable nl d(or_intror eq_refl)Small);exact Copied.
- intros q Before;rewrite(Stable nl q(or_intror eq_refl)ltac:(lia)),(Stable witness q(or_introl Witness)ltac:(lia));exact(Prior q Before).
Qed.
End Qb8f.

Module Qcf0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qacg Q1E Qvx.
Import QcCa Qki QaoI.
Import Q2w QkU QcpV QbB5 QagC Qk3 QcfX.
Lemma Yi3k(tab heap nodes:word 64)cap stride size(i q:word 64):
w2n tab+88<=w2n heap ->w2n heap+(2*cap+1)*stride<=w2n nodes ->size<=stride ->w2n i<=cap ->w2n q<size*8 ->
byte_align(slot_address heap i stride+n2w(w2n q/8))%w<>(tab+n2w 64)%w.
Proof.
intros Low End Width Bound Q Eq;set(j:=w2n q/8)in *;assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
pose proof(w2n_lt nodes)as Limit.
assert(Slot:w2n(slot_address heap i stride)=w2n heap+w2n i*stride)by(unfold slot_address;apply Yzo;nia).
apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n(slot_address heap i stride+n2w j)%w)with(w2n(byte_offset(slot_address heap i stride)j))in Eq.
rewrite Yzo in Eq by nia;rewrite Slot,(Yq tab 64)in Eq by lia;change((w2n heap+w2n i*stride+j)/8*8=w2n tab+64)in Eq;lia.
Qed.
Lemma YiXO {F}(s t:state 64 F)tab heap keys cap stride lanes size :
stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->YZu s tab heap cap stride ->
sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n Yy ->aligned 3 keys ->aligned 3 heap ->Yj s tab 32=Word keys ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->Yc6 t(slot_address heap i stride)q=Yc6 s(slot_address keys i stride)q.
Proof.
intros Str Width M T(Hp & Dc & Cap & Ds & St)Base Low SrcEnd Lim Ak Ah Keys Fit Large E;pose proof(proj1 M)as Code.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
exact(YiXU en mid tab heap keys cap stride lanes size ret Str Width M eq_refl Hp Base Low SrcEnd Lim Ak Ah Dc Cap Ds St Keys Fit Large Body).
Qed.
Theorem Yf4l {F}(s t:state 64 F)tab heap keys idx cap stride lanes size ret :
stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->
Yo s heap ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n Yy ->aligned 3 keys ->aligned 3 heap ->Yj s tab 32=Word keys ->
cap<w2n idx ->YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->Yc6 t(slot_address heap i stride)q=Yc6 s(slot_address keys i stride)q.
Proof.
intros Str Width M T Head Hp Base Header SrcEnd Lim Ak Ah Keys Grow Fit Large Run;pose proof(proj1 M)as Code.
assert(Low:w2n tab+88<=w2n heap)by lia;assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord idx)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(H:YZu two tab heap cap stride)by(unfold YZu;auto).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt0,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
pose proof(YbZ0 two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yj u tab 64=Yj two tab 64)in K.
assert(Slot:Yaj u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YdxK two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes & ord & _ & _ & KeyEnd & _) & _) & _).
pose proof(YiXO two u tab heap keys cap stride lanes size Str Width M T2 H Base Header SrcEnd Lim Ak Ah Keys Fit Large Guard)as Copied.
intros i q I Q;transitivity(Yc6 u(slot_address heap i stride)q);[|exact(Copied i q I Q)].
change(Yc6 finish(slot_address heap i stride)q=Yc6 u(slot_address heap i stride)q).
unfold Yc6;f_equal;apply(YaN1 _ _ _ _ _ End);apply(YaNU u finish tab idx ret Tu Slot End).
apply(Yi3k tab heap nodes cap stride size i q Low KeyEnd Width I Q).
Qed.
End Qcf0.

Module QbT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QbB6 Qb8f Qcf0 Qaas Qmi QkU Qk3 QagC Q2w.
Import QaL QbB5 Qabf Qzl.
Definition Yct(key:word 64)(size:N):footprint:=fun a=>exists j,j<size /\a=byte_align(byte_offset key j).
Definition Ya14(tab heap key:word 64)(size:N):=
forall a,Yct key size a ->w2n a+8<=w2n heap /\Yu4 a tab 88.
Lemma Ynn key size j:
w2n key+size<=dimword 64 ->j<size ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8.
Proof. intros;unfold byte_align;rewrite w2n_align,Yzo by lia;reflexivity. Qed.
Lemma YbMT(tab heap key:word 64)size:
w2n key+size+7<=w2n tab ->w2n tab<=w2n heap ->Ya14 tab heap key size.
Proof.
intros B H a(j & J & ->);rewrite(Ynn key size j)by(pose proof(w2n_lt tab);lia).
unfold Yu4;rewrite(Ynn key size j)by(pose proof(w2n_lt tab);lia).
split;[lia|left;lia].
Qed.


Lemma YfpX {F}(s t:state 64 F)tab heap cap stride next ret key size d:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
Ya14 tab heap key size ->w2n d/8<size ->Yc6 t key d=Yc6 s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run Foot J.
unfold Yc6;f_equal;apply(YaN1 _ _ _ _ _ Run).
apply(YgrS s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run).
all:destruct(Foot(byte_align(byte_offset key(w2n d/8)))(ex_intro _(w2n d/8)(conj J eq_refl)))as(Below & Apart).
- exact Below.
- intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(unfold YFK in O;pose proof(w2n_lt heap);intuition subst;lia).
unfold YFK in O;unfold Yu4 in Apart;change
(w2n(byte_align(byte_offset key(w2n d/8)))=w2n tab+off)in Eq;intuition subst;lia.
Qed.
End QbT.

Module Qfp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QbB6 Qb8f Qcf0 Qaas Qmi QkU Qk3 QagC Q2w.
Import QaL QbB5 Qabf Qzl.
Import Qki QbT QcpU Qfu Q0N.
Definition YNU(tab keys nodes ord:word 64)cap stride key size :=
(w2n key+size<=w2n keys \/ w2n keys+(cap+1)*stride<=w2n key) /\
forall a,Yct key size a ->
Yu4 a tab 88 /\Yu4 a keys((cap+1)*stride) /\
Yu4 a nodes((cap+1)*32) /\Yu4 a ord((cap+1)*8).
Lemma YbMS {F}(s:state 64 F)tab keys nodes ord pos size stride cap key:
YdP s tab keys nodes ord pos size stride cap ->
Ya14 tab keys key size ->w2n key+size<=w2n keys ->
YNU tab keys nodes ord cap stride key size.
Proof.
intros((Low & NR & OR) & K & KR & _)Foot End;split;[left;exact End|].
intros a Read;destruct(Foot a Read)as(B & H);split;[exact H|].
split;[left;lia|split;left;lia].
Qed.
Lemma Yc4Z tab keys nodes ord cap stride key size:
YlR tab nodes ord cap ->YNU tab keys nodes ord cap stride key size ->
forall j,j<size ->let a:=byte_align(byte_offset key j)in
Yu4 a keys((cap+1)*stride) /\YaiJ tab nodes cap a /\
forall i,w2n i<=cap ->a<>Ye8 ord i.
Proof.
intros R(_ & All)j J a;destruct(All a(ex_intro _ j(conj J eq_refl)))as(H & K & N & O).
pose proof R as(Low & NR & OR);split;[exact K|split;[split|]].
- intros off B E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt nodes);lia);destruct H;lia.
- intros i off I B E;apply(f_equal w2n)in E;assert(S:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YqO nodes i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)I ltac:(lia)),S in E;destruct N;lia.
- intros i I E;apply(f_equal w2n)in E;rewrite(YMs _ _ _ OR I)in E;destruct O;lia.
Qed.
Theorem YjrI {F}(s t:state 64 F)tab next size stride keys nodes ord pos cap value key ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdP s tab keys nodes ord pos size stride cap ->
YNU tab keys nodes ord cap stride key size ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->Yc6 t key d=Yc6 s key d.
Proof.
intros M T V Head Bound Pos Layout Apart Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(Yc4Z tab keys nodes ord cap stride key size(proj1 Layout)Apart j J)
as(K & (H & N) & O).
pose proof Layout as(_ & _ & _ & _ & W & _).
unfold Yc6;fold j;f_equal;apply(YaN1 _ _ _ _ _ Run).
apply(YfgP s t tab next size stride keys nodes ord pos cap value ret M T V Head Bound Pos Layout Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n(byte_align(byte_offset key j))).
destruct K as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Bound);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- intros(off & In & Eq);apply(N next off Bound ltac:(cbn[List.In]in In;lia));exact Eq.
- apply O;lia.
- apply H;lia.
- apply H;lia.
Qed.
End Qfp.

Module QbV8.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Import QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Import Qjd Qb8f QLC QabF QcfO.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qc9 QamO QwX Q54 Qami QamP QamE.
Import Qfp.
Theorem Ygal {F}(s t:state 64 F)tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
Yzb s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
YMK s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(YlN s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->
w2n d<w2n bits ->Y2k s nodes bits live tag stored n witness d nl key side ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->
evaluate(Y71,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\YaBR t tab keys nodes order root size stride pos ni nl n p d cap live tag /\
Y2k t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(YeAY s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run)as(Ret & Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Result as(_ & (_ & (Tree2 & _) & _) & _).
destruct(YdAA s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run)as(_ & _ & _ & Other & _).
destruct(YbsV s t tab nodes ni d ret T Id Bit Ns Run)as(_ & _ & Writes).
assert(Bytes:forall a,YaiJ tab nodes cap(byte_align a) ->Yg7 t a=Yg7 s a).
{ intros a(_ & Nodes);apply(YaN1 _ _ _ _ _ Run);rewrite Writes,YUG;[reflexivity|].
intros(off & In & Eq);apply(Nodes ni off BI ltac:(cbn[List.In]in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(YeKj s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold YjY;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite <-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap)by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
apply(Ybty _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzo by(pose proof(w2n_lt nodes);nia);lia.
- unfold Yc6;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(Yc4Z tab keys nodes order cap stride key size Range Sep(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.

Theorem YeT7 {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YaBR s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->
Yc6 s key d=Some side ->Yc6 s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s(stored nl)q=Yc6 s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->Yc6 s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size(pos+n2w 1)%w cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored(Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(YjY s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(YcRO s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as(Ordered & _ & Bounds & _);pose proof Done as(_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as(Hdr & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->YlN s nodes p n)by(intro V;destruct Parent as[(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YaiJ tab nodes cap(YaK9(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply Yzo;pose proof(w2n_lt nodes);nia).
change(YaiJ tab nodes cap(byte_align(byte_offset(stored i)j)));apply(Ybty _ _ _ _ _ Ranges);lia. }
assert(Away:YaiJ tab nodes cap(YaK9 key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(Yc4Z tab keys nodes order cap stride key size Ranges Above(w2n d/8)B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(YeZA s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.
Theorem YeYA {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->Ydj s tab(n2w 0)nl cap stride ->
YIN s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Y2k t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges & Low & Room & _ & Width & _);pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzo by(pose proof(w2n_lt nodes);nia);destruct(proj1 Above);nia. }
pose proof(YfgN s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(Yc4Z tab keys nodes order cap stride key size Ranges Above j J)))64);lia)
M T V Head B Pos Lay Run)as Copy.
destruct(YaSu s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep & _).
pose proof Tree as(O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:YIN t nodes root bits cap live tag).
{ apply(Y0j s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold YjY;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(Ya6t s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(YjrI s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path & Leaf & _);destruct(Yay6 s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End QbV8.

Module QcTx.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Import QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y.

Import Parameters.

Import Qaih.

Open Scope N_scope.
Local Opaque evaluate Yi.



Import Qabc Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP.
Import QBA Qaii.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaec QGK QKv Qad1.

Import QcfQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QabT QOt QmM QsO.

Import QfJ.
Import Qdk.
Import Qfp QbV8.
Theorem YkB8 {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzb s tab ni size stride keys nodes order count cap ->YMK s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Y2k s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
YC0 s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root & Tree & TL & Back & Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts & Query & NewBit & Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Layout as(Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo & NR & OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbJ nodes ni(n2w off))).
{ intros off Test;apply(Yd3I entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(Ycdj entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzb pre tab ni size stride keys nodes order count cap)by exact(YbtQ s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_ & Top & Bounds & _).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YaBR pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD & Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val & DomL);split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v & E & Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YfgM entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Yc6 pre(stored i)q=Yc6 s(stored i)q).
{ intros i q B Q;change(Yc6 pre)with(Yc6 z);unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
apply(Ybty _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzo by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold YjY;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(Ya6t s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness)by(exact(proj1(Yay6 pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored).
apply(YeT7 pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Yc6 z key d=Some side);unfold Yc6;rewrite Bytes;[exact Query|apply(proj1(proj2(Yc4Z tab keys nodes order cap stride key size Ranges Above(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Yc6 pre(stored nl)q=Yc6 pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- apply Yav;[discriminate|exact K].
- apply Yav;[discriminate|exact Bit].
- exact Tail.
Qed.

Theorem YgQl {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges & _ & _ & _ & _ & _ & Root & Tree & Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(YbsC entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag & E1 & Back).
destruct(YaSu entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YC0 pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YMK pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbR8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf & E & Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YeYA entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & _ & KeyRoom & _ & Width & _).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored).
exact(YkB8 pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YZS pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yav;[discriminate|exact Bit])ltac:(apply Yav;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])ltac:(apply Yav;[discriminate|exact K])Tail).
Qed.

Theorem YkCi {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w /\ YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored).
{ apply(YgQl u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(YdP(Yl u)tab keys nodes order pos size stride cap)|change(YFk(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(YlN(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YEY(Yl u)nodes bits live tag stored i leaf d side)|change(Yc6(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(YcnC u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yl u));rewrite Fr;exact M)Tu Du Vu I P Tail)as Allocator.
exists p;split.
- change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite <-Final;exact Allocator.
- change(YyW(Yl t)tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored);rewrite <-Final;exact Post.
Qed.

Theorem YkBT {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->YcxV t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ycmu pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+ exists root,live,tag;split;[|exact Before];apply(YaKv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_ & LK & KN & _ & Size & _).
apply(YcEM pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(YkCi pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(p & Layout & Post).
set(ni:=(next+n2w 1)%w)in *;set(count:=(pos+n2w 1)%w)in *.
split;[change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists(Yr2 p ni root),(YkM live ni next),(Ymu tag ni next d bits);split.
+ change(YyW(Yl t)tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.

Theorem YkCd {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:
YxL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YcxV t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay & Head) & root & live & tag & Routed & Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(YcxV last tab keys nodes order size stride cap pos next).
apply(YkBT st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QcTx.

Module QbV9.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY.
Import Qa0 Qex.
Import Q7t.
Import QwX QbbG.
Import QbB5 Q2i QkX QanN.
Import Qvx QbV5 QBA Q1g QwH QabF QLC QbIT Q27.
Theorem Yf4j {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
2<=cap ->cap<w2n idx<=cap+1 ->YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.


assert(Fit:YjO cap stride /\ YjW cap stride).
{ unfold YjO,YjW;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YaHB entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbHz entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(YaSt entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> & Header).
unfold YaXi in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
pose proof Lz as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(YdBr pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(Id & Dom & Hdr).
split;[exact Id|exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w)].
apply(YbRU pre fin);[|exact(conj Lz Header)].
intros off w SmallOff _[D W];split;[rewrite Dom;exact D|exact(eq_trans(Hdr off SmallOff)W)].
Qed.
Theorem YjhV {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w.
Proof.
intros(Layout & Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yf4j entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof New as((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbJl ->exists i,Ya pre k i /\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|lia].
- exists nl;split;[apply Yav;[discriminate|exact L]|lia].
- exists n;split;[apply Yav;[discriminate|exact N]|lia].
- exists p;split;[apply Yav;[discriminate|exact P]|lia]. }
exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
apply(YbRU pre fin);[|exact New].
intros off w Small Keep Slot;exact(YdRl pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End QbV9.

Module Qdi0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qacg Q1E Qvx.
Import QcCa Qki QaoI.
Import Qlx QcfY QbB5 QwX Qik Qdl.
Lemma YiWY {F}(s t:state 64 F)tab heap cap stride:
code s=Yi ->Ya s(strlit "t")tab ->YZu s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
Yj t tab 32=Word heap /\exists ord stop,Yj t tab 48=Word ord /\Yo t stop /\w2n ord+(2*cap+1)*8<=w2n stop /\aligned 3 stop.
Proof.
intros Code T(Hp & Dc & Cap & Ds & St)Low Lim Fit Large E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yf4h en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds St Fit Large Body)
as(((ns & oo & R & Below & Room & K & N & O) & _) & ord & stop & Order & Stop & Bound & Limit & Align).
split;[exact K|exists ord,stop;exact(conj Order(conj Stop(conj Bound Align)))].
Qed.
Theorem YiXy {F} (s t:state 64 F)tab heap old order idx cap stride ret:
code s=Yi ->YlR tab old order cap ->Yj s tab 40=Word old ->Yj s tab 48=Word order ->
Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 heap ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
YSK t tab(2*cap).
Proof.
intros Code R Old OldOrd T Head Hp Lim Ah Al AO Size Grow Fit Large Run.
pose proof R as(Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).

destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord idx)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(H:YZu two tab heap cap stride)by(unfold YZu;auto).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt0,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
pose proof(YbZ0 two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yj u tab 64=Yj two tab 64)in K.
assert(Slot:Yaj u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YdxK two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(YiWY two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(Key & oo & stop & Order & Stop & Bound & As).
destruct(Yf4c two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(nn & Ptr & AN & Above & Copy).
destruct(Yf4d two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(oo' & PtrO & AO' & _).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in Order,PtrO;injection Order as <-;injection PtrO as <-.
assert(Gl:globals finish=globals u)by(exact(globals_check_sound _ YzT Yan2 eq_refl u finish _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code)End)).
pose proof(YaNU u finish tab idx ret Tu Slot End)as Keep.
assert(Hdr:forall f,f<64 ->Yj finish tab f=Yj u tab f).
{ intros f B;unfold Yj;apply Keep;intro E;apply Ydg in E;[lia|change(f<18446744073709551616);lia|reflexivity]. }
change(YSK finish tab(2*cap));exists heap,nodes,ord,stop.
rewrite !Hdr by lia;split;[exact Key|split;[exact NP|split;[exact OP|]]].
split;[exact Ah|split;[exact AN|split;[exact AO'|split;[unfold Yo;rewrite Gl;exact Stop|]]]].
exact(conj As Bound).
Qed.
End Qdi0.

Module Qdi1.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY.
Import Qa0 Qex.
Import Q7t.
Import QwX QbbG.
Import QbB5 Q2i QkX QanN.
Import Qvx QbV5 QBA Q1g QwH QabF QLC QbIT Q27.
Import Qlx Qdi0 Qdl Qik.
Import alignment.
Import QbV9.
Definition Yfrj {F}(s:state 64 F) (keys nodes order:word 64)cap:=aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\
exists hp,Yo s hp /\aligned 3 hp /\w2n order+(cap+1)*8<=w2n hp.
Lemma Ylls {F}(s:state 64 F)tab keys nodes order pos size stride cap:
YdP s tab keys nodes order pos size stride cap ->YSK s tab cap ->Yfrj s keys nodes order cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(k & n & o & hp & K0 & N0 & O0 & Ak & An & Ao & Hp & Ah & End).
rewrite K in K0;injection K0 as <-;rewrite N in N0;injection N0 as <-;rewrite O in O0;injection O0 as <-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj Ah End)))))).
Qed.
Lemma YhOM {F}(s:state 64 F)tab keys nodes order pos size stride cap:
YdP s tab keys nodes order pos size stride cap ->Yfrj s keys nodes order cap ->YSK s tab cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(Ak & An & Ao & hp & Hp & Ah & End).
exists keys,nodes,order,hp;auto 9.
Qed.
Lemma Ylnt {F}(s t:state 64 F)tab cap:
globals t=globals s ->(forall off,off=32 \/off=40 \/off=48 ->Yj t tab off=Yj s tab off) ->
YSK s tab cap ->YSK t tab cap.
Proof.
intros G H(k & n & o & hp & K & N & O & Ak & An & Ao & Hp & Ah & End).
exists k,n,o,hp;rewrite !H by auto;unfold Yo in *;rewrite G;auto 10.
Qed.
Theorem YiXp {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
2<=cap ->cap<w2n idx<=cap+1 ->YdP s tab keys nodes order pos size stride cap ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
YSK t tab(2*cap).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Ah An Ao Bound Run.
pose proof Layout0 as(Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.


assert(Fit:YjO cap stride /\ YjW cap stride).
{ unfold YjO,YjW;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YaHB entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbHz entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(YaSt entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> & Header).
unfold YaXi in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
pose proof Lz as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(YdBr pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(Id & Dom & Hdr).
pose proof(YiXy entry z tab heap nodes order idx cap stride _(proj1 M)Ranges(proj2 N)(proj2 O)eq_refl Head Hp Lim Ah An Ao Bound(proj1 Grow)Fit Large Node)as At.
change(YSK fin tab(2*cap));refine(Ylnt pre fin tab(2*cap)_ _ At).
- exact(globals_check_sound _ YzT Y71 eq_refl pre fin _ Cp Tail).
- intros off Cases;apply Hdr;lia.
Qed.
Theorem YjhX {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->YSK t tab(2*cap).
Proof.
intros(Layout & Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Ah An Ao Bound Run;pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YiXp entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Ah An Ao Bound Call)as Arrays.
destruct(Yf4j entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof New as((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbJl ->exists i,Ya pre k i /\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|lia].
- exists nl;split;[apply Yav;[discriminate|exact L]|lia].
- exists n;split;[apply Yav;[discriminate|exact N]|lia].
- exists p;split;[apply Yav;[discriminate|exact P]|lia]. }
assert(Final:fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
{ apply(YbRU pre fin);[|exact New].
intros off w Small Keep Slot;exact(YdRl pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail). }
destruct(Ylls pre tab heap ns ord pos size stride(2*cap) (proj1 New)Arrays)as(Ak & Am & Ao' & stop & Hstop & As' & Space).
change(YSK fin tab(2*cap));apply(YhOM fin tab heap ns ord pos size stride _(proj1 Final));split;[exact Ak|split;[exact Am|split;[exact Ao'|]]].
exists stop;split;[unfold Yo;rewrite(globals_check_sound _ YzT Yus eq_refl pre fin _(eq_trans(evaluate_code_invariant _ _ _ _ Call)Code)Tail);exact Hstop|auto].
Qed.
End Qdi1.

Module QcpX.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qds QkN.
Import QbV9 QfJ QBA.
Import Qlx Qdi1.
Theorem YeBI {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YSK t tab(2*cap).
Proof.
intros(Lay & Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Ah An Ao Bound Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(YjhX pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YP _ _ _ _ Call M)
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Ah An Ao Bound Tail).
Qed.
End QcpX.

Module QbWa.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qds QkN.
Import QbV9 QfJ QBA.
Theorem YdBs {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
exists ns ord,fresh_layout t tab heap ns ord(pos+n2w 1)%w size stride(2*cap)((next+n2w 1)+n2w 1)%w.
Proof.
intros(Lay & Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(YjhV pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YP _ _ _ _ Call M)
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Tail).
Qed.
End QbWa.

Module QcpY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QLC Qah5 QbB6 Q2i.
Theorem YiXo {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,YaBR t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as(_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YdxQ entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> & nodes & ord & Layout2 & Stage2 & Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof(YZS pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
destruct(YeAY pre fin tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (YaS _ _ _)ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit])Tail)as(Ret & Done).
split;[exact Ret|exists nodes,ord;exact Done].
Qed.
End QcpY.

Module QcTy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QbB6 Qb8f Qcf0 QbB5 Qaas Qmi QkU Qk3 QagC Q2w.
Import QbT.
Theorem YhBt {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
YjO cap stride ->YjW cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->
sourceBase<=w2n keys ->Ya14 tab heap key size ->live n ->w2n d<w2n bits ->
Y2k s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists ns ord,YdP t tab heap ns ord count size stride(2*cap) /\
YMK t tab ns ord root(n2w size)pos nl(2*cap)live tag /\
insertion_parent live tag(YlN t ns)root d p n /\
Y2k t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(YdxQ s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_ & ns & ord & Lay2 & Stage2 & Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R & KeyLow & KeyEnd & _ & Width & _ & _ & Ks & Ns & _ & Os).
pose proof R as(HLow & NR & OR);pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Stage2 as(_ & (Tree2 & _) & _).
destruct(YcR3 s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved & ord2 & Ptr & _ & _ & _ & _ & _ & _ & Copy & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & Ptr2) & _);rewrite Ptr2 in Ptr;injection Ptr as <-.
assert(Keys:=Yf4l s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(YeKj s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold YjY;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(YfpX s t tab heap cap stride idx ret key size d(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End QcTy.

Module QcTz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import QZ Q2y QiL.
Import Qav Q1E QfZ QcW.
Import QuL Qme Qfi Qb6 QmE.
Import Qad QgV Qae QmG Qa7 QaY Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QyN.
Import QaZG QaHj.
Import Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Parameters SourceSemantics.
Import QAb QbcW Qbea Qja.
Import Qbhu Qbhv Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QLC Qah5 QbB6 Q2i.
Import Qaas QkU.

Open Scope N_scope.
Local Opaque Yi evaluate.

Import QsR QIC QcpY Q5B QJ1 Q1h.
Import QHy Qah6 Qmi.
Import QbT Qfp QcTy QbV8.
Lemma YkGc tab heap nodes ord cap stride key size:
Ya14 tab heap key size ->w2n key+size<=w2n heap ->w2n heap<=w2n nodes ->w2n nodes<=w2n ord ->
YNU tab heap nodes ord cap stride key size.
Proof.
intros Q End NS OS;split;[now left|intros a J]. destruct(Q a J)as(B & H).
split;[exact H|split;[left;exact B|split;left;lia]].
Qed.
Theorem YkB6 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
YjO cap stride ->YjW cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Ya14 tab heap key size ->w2n key+size<=w2n heap ->live n ->
w2n d<w2n(n2w size*n2w 8:word 64)%w ->Y2k s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,YaBR t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag /\w2n heap+(2*cap+1)*stride<=w2n nodes /\Y2k t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Run.
pose proof Stage as(_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YhBt entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call)as(nodes & ord & Layout2 & Stage2 & Parent & Moved).
destruct(YaSt entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0 & G1 & G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof(YZS pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_ & _ & Room & _ & Width & _).
destruct(Ygal pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(YbMS _ _ _ _ _ _ _ _ _ _ Layout2 Foot Space)ltac:(pose proof(w2n_lt heap);lia) (YaS _ _ _)ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit])Tail)as(Ret & Done & Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.

Theorem YkB7 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
YjO cap stride ->YjW cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Ya14 tab heap key size ->w2n key+size<=w2n heap ->
Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->
Y2k s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,YyW t tab nodes ord(Yr2 p idx root)size count(2*cap)(YkM live idx nl)(Ymu tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Space Key Small Facts Run.
pose proof Stage as(_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YkB6 entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Call)as(-> & ns & ord & Ready & AllKeys & (Located & Leaf & Part & Prefix & Opp) & Query & NewBit & Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Ready as((Range & BoundI & CPos & Low & KeyRoom & Size & _) & _).
exists ns,ord;change(YyW fin tab ns ord(Yr2 p idx root)size count(2*cap)(YkM live idx nl)(Ymu tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(YeT7 pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_ & _ & _ & _ & Width & _);exact Width.
- eapply YkGc;[exact Foot|exact Space|lia|destruct Range as(_ & NR & _);lia].
- pose proof(w2n_lt heap);lia.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- apply Yav;[discriminate|exact Key].
- apply Yav;[discriminate|exact Bit].
- exact Tail.
Qed.
End QcTz.

Module Qli.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Import QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.


Open Scope N_scope.
Local Opaque evaluate Yi.

Import QbV9 QfJ QBA.

Open Scope N_scope.
Local Opaque evaluate Yi.



Import Qabc Q3Z Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Q8k.
Import Qaii.
Import QcpX Qlx QbWa.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaec QGK QKv Qad1.
Import QabT QOt QmM QsO Q2w.



Import QlS.
Import Qdk.
Import QbT Qfp QbV8 QcTz.
Definition Yoi tab heap keys nodes ord cap stride key size :=
Ya14 tab heap key size /\ w2n key+size<=w2n heap /\YNU tab keys nodes ord cap stride key size.
Theorem YgT5 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
exists ns ord,YyW t tab ns ord(Yr2 p ni root)size count(2*cap)(YkM live ni next)(Ymu tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges & _ & _ & _ & _ & _ & Root & Tree & Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(YbsC entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag & E1 & Back).
destruct(YaSu entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YMK pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbR8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf & E & Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YeYA entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(proj2(proj2 Sep))ltac:(pose proof(w2n_lt heap);pose proof(proj1(proj2 Sep));lia)M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
assert(Fits:YjO cap stride /\YjW cap stride).
{ unfold YjO,YjW;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
exact(YkB7 pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret
(YP _ _ _ _ Call M)ltac:(destruct Ranges as(_ & NR & _);lia)Layout Stage Pr
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB(proj1 Sep) (proj1(proj2 Sep))
ltac:(apply Yav;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.

Theorem YkKG {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
exists ns ord,YxL t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
destruct(YgT5 s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YdBs s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A & B & _);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
exists nodes2,order2;split;[exact Layout|exists(Yr2 p ni root),(YkM live ni next),(Ymu tag ni next d bits);split;[exact Routed|]].
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Theorem YkKO {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
exists ns ord,YxL t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w /\YSK t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,YxL fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(YkKG u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yo(Yl u)heap)|change(YdP(Yl u)tab keys nodes order pos size stride cap)|change(YFk(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(YlN(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YEY(Yl u)nodes bits live tag stored i leaf d side)|change(Yc6(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YSK fin tab(2*cap)).
{ apply(YeBI u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yo(Yl u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yl u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(YSK(Yl t)tab(2*cap));rewrite <-Final;exact Frame];change(YxL(Yl t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Theorem YkKu {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->YewD t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ycmu pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+ exists root,live,tag;split;[|exact Before];apply(YaKv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_ & LK & KN & _ & Size & _).
apply(YcEM pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(YkKO pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(YSK(Yl t)tab(2*cap));rewrite Frame;exact Storage];change(YxL(Yl t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem YkKI {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:
YxL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YewD t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay & Head) & root & live & tag & Routed & Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(YewD last tab heap keys nodes order size stride cap pos next).
apply(YkKu st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qli.

Module QfL.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QcTx Qli.
Definition YGA {F} (s:state 64 F) (heap tab:word 64)size stride :=
exists keys nodes order half pos next,let cap:=2*half in
YxL s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Definition YHO {F} (s:state 64 F) (heap tab:word 64)size stride(P:word 64 ->word 64 ->word 64 ->N ->Prop) :=
exists keys nodes order half pos next,let cap:=2*half in
P keys nodes order cap /\
YxL s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Theorem Yb1z {F} (s t:state 64 F)tab heap key value ret size stride lanes P:
YHO s heap tab size stride P ->
(forall oldk oldn oldo cap ns ord,P oldk oldn oldo cap ->w2n heap<=w2n ns ->w2n heap<=w2n ord ->P heap ns ord(2*cap)) ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->
sourceBase<=w2n tab ->YkQ size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,YxL s tab keys nodes ord size stride cap pos next -> P keys nodes ord cap ->
Yoi tab heap keys nodes ord cap stride key size) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n Yy /\
YHO t stop tab size stride P.
Proof.
intros(keys & nodes & order & half & pos & next & Protected & Ready & Bounds & Twice & Min & Ak & An & Ao & End)
Growth Hp Ah Limit Base Width Lanes Query M T K V Run.
set(cap:=2*half)in *.
pose proof Ready as((((TL & NR & ORoom) & KL & _) & _) & _).
change(w2n Yy)with 2952790016 in ORoom.
pose proof(Query keys nodes order cap pos next Ready Protected)as Regions.
assert(Front:YaG(w2n heap)(globals s))by(exists heap;split;[exact Hp|lia]).
destruct(YF6(w2n heap)s t _ M Front Run Logic.I)as(stop & Ptr & Grows & Fits).
destruct(YYJ s t _ M(ex_intro _ heap(conj Hp Ah))Run Logic.I)as(h & Other & Al).
rewrite Ptr in Other;injection Other as <-. exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]].
assert(Next:w2n((next+n2w 1)+n2w 1)%w=w2n next+2).
{ rewrite !Yq by(change(dimword 64)with 18446744073709551616;
try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);lia. }
assert(Count:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hit:YxL t tab keys nodes order size stride cap pos next ->YHO t stop tab size stride P).
{ intro R;exists keys,nodes,order,half,pos,next;split;[exact Protected|split];[exact R|].
repeat split;try assumption;unfold cap in *;lia. }
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(YkKI s t tab heap keys nodes order pos size stride lanes cap next value key ret Ready
ltac:(lia)Edge ltac:(lia)Hp Limit ltac:(lia)Ak An Ao Ah End Lanes ltac:(unfold cap;lia)Regions M T V K Width Run)
as[Same|(ns & ord & New & Storage)];[exact(Hit Same)|].
destruct(YiXT _ _ _ _ _ _ _ _ _ _ New Storage)as(hp & HP & AK & AN & AO & Room).
unfold Yo in HP;rewrite Ptr in HP;injection HP as <-.
exists heap,ns,ord,cap,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
+ pose proof New as((((NT & NN & NO) & NK & KN & _) & _) & _).
assert(HN:w2n heap<=w2n ns)by(exact(N.le_trans _ _ _(N.le_add_r _ _)KN)).
eapply Growth;[exact Protected|exact HN|exact(N.le_trans _ _ _ HN(N.le_trans _ _ _(N.le_add_r _ _)NN))].
+ split;[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
- destruct(YkCd s t tab keys nodes order pos size stride cap next value key ret Ready
ltac:(lia)ltac:(lia)ltac:(lia) (proj2(proj2 Regions))ltac:(pose proof(proj1(proj2 Regions));pose proof(w2n_lt heap);lia)M T V K Width Run)
as[Same|New];[exact(Hit Same)|].
exists keys,nodes,order,half,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Protected|split];[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
Qed.

Theorem YgbO {F} (s t:state 64 F)tab heap key value ret size stride lanes:
YGA s heap tab size stride ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->
sourceBase<=w2n tab ->YkQ size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,YxL s tab keys nodes ord size stride cap pos next ->
Yoi tab heap keys nodes ord cap stride key size) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n Yy /\
YGA t stop tab size stride.
Proof.
intros(keys & nodes & ord & half & pos & next & Layout)Hp Ah Lim Base Width Str Query M T K V Run.
eassert(Entry:YHO s heap tab size stride(fun _ _ _ _=>True)).
{ exists keys,nodes,ord,half,pos,next;auto. }
destruct(Yb1z s t tab heap key value ret size stride lanes _ Entry
ltac:(intros;exact Logic.I)Hp Ah Lim Base Width Str(fun k n o c p nx R _=>Query k n o c p nx R)M T K V Run)
as(stop & Ptr & Al & Grows & ks & ns & os & h & p & n & _ & Post).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Grows|]]].
exists ks,ns,os,h,p,n;exact Post.
Qed.
End QfL.

Module Qaq.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Import QaqI.
Import Qzl.
Definition YS(base:word 64)bytes(other:word 64)len :=
w2n base+bytes<=w2n other \/w2n other+len<=w2n base.
Definition YA(base:word 64)bytes(a:word 64) :=
w2n base<=w2n a /\w2n a+8<=w2n base+bytes.
Lemma YdVV base bytes a heap:
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(heap:word 64) ->YA base bytes a ->
exists out:word 64,w2n base<=w2n out+80 /\w2n out+96<=w2n base+bytes /\
cells(YWM out(n2w 0)(n2w 0))a.
Proof.
intros Low Size Room(Start & End);pose proof(w2n_lt heap)as Top;pose proof(w2n_lt a)as Fit.
destruct(N.le_gt_cases(w2n a+16)(w2n base+bytes))as[First|Last].
- exists(n2w(w2n a-80));assert(Off:w2n(n2w(w2n a-80):word 64)=w2n a-80)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|left;apply w2n_11;rewrite Yq,Off;lia]].
- exists(n2w(w2n a-88));assert(Off:w2n(n2w(w2n a-88):word 64)=w2n a-88)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|right;apply w2n_11;rewrite Yq,Off;lia]].
Qed.
Definition Ynz base bytes tab keys nodes ord cap stride:=
YS base bytes tab 88 /\YS base bytes keys((cap+1)*stride) /\
YS base bytes nodes((cap+1)*32) /\YS base bytes ord((cap+1)*8).
Lemma YatJ {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
((Yd5 s tab /\Ydj s tab(n2w 0)next cap stride /\w2n next<=cap /\w2n pos<cap /\
YdP s tab keys nodes ord pos size stride cap) \/
(YkQ size /\YxL s tab keys nodes ord size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->Ynz base bytes tab keys nodes ord cap stride ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,YA base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Size Fits(HT & KS & NS & OS)Run a Own.
destruct(YdVV _ _ _ _ Base Size Fits Own)as(out & Low & End & Cell).
refine(Yg4F s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+ intros c Includes;destruct Includes as[->| ->];unfold Yu4;
rewrite Yq by(pose proof(w2n_lt heap);lia);unfold YS in KS,NS,OS;repeat split;lia.
+ destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
End Qaq.

Module QI7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QbB6 Qb8f Qcf0 Qaas Qmi QkU Qk3 QagC Q2w.
Import QaL QbB5 Qabf Qzl.
Import Qki QbT QcpU Qfu Q0N.
Import Qfp QfL Qli.
Definition YbRt tab keys nodes ord cap stride:footprint :=
fun a=>~Yu4 a tab 88 \/ ~Yu4 a keys((cap+1)*stride) \/
~Yu4 a nodes((cap+1)*32) \/ ~Yu4 a ord((cap+1)*8).
Lemma Yive keys bytes key size:
w2n key+size<=dimword 64 ->(forall a,Yct key size a ->Yu4 a keys bytes) ->
w2n key+size<=w2n keys \/ w2n keys+bytes<=w2n key \/bytes=0 \/size=0.
Proof.
intros Fit Apart;destruct(N.le_gt_cases(w2n key+size)(w2n keys))as[L|L];[now left|right].
destruct(N.le_gt_cases(w2n keys+bytes)(w2n key))as[R|R];[now left|right].
destruct(N.eq_dec bytes 0)as[->|B];[now left|];destruct(N.eq_dec size 0)as[->|S];[now right|exfalso].
set(b:=N.max(w2n keys)(w2n key));set(j:=b-w2n key).
assert(J:j<size /\w2n key+j=b /\w2n keys<=b<w2n keys+bytes)by(unfold j,b;lia).
specialize(Apart _(ex_intro _ j(conj(proj1 J)eq_refl)));unfold Yu4 in Apart.
rewrite(Ynn key size j Fit(proj1 J))in Apart;lia.
Qed.
Lemma Ycy9 tab heap keys nodes ord cap stride key size:
0<size ->size<=stride ->w2n key+size<=dimword 64 ->
(forall a,Yct key size a ->w2n a+8<=w2n heap) ->
Yh8(Yct key size)(YbRt tab keys nodes ord cap stride) ->
Yoi tab heap keys nodes ord cap stride key size.
Proof.
intros Width S Fit Below Apart.
assert(Ranges:forall a,Yct key size a ->Yu4 a tab 88 /\
Yu4 a keys((cap+1)*stride) /\Yu4 a nodes((cap+1)*32) /\Yu4 a ord((cap+1)*8)).
{ intros a Own;specialize(Apart a Own);unfold YbRt in Apart.
repeat split;apply NNPP;intro Bad;apply Apart;tauto. }
assert(J:size-1<size)by lia.
pose proof(Below _(ex_intro _(size-1)(conj J eq_refl)))as End.
rewrite(Ynn key size(size-1)Fit J)in End.
split;[intros a Own;split;[exact(Below a Own)|exact(proj1(Ranges a Own))]|split;[lia|split;[|exact Ranges]]].
destruct(Yive keys((cap+1)*stride)key size Fit
(fun a H=>proj1(proj2(Ranges a H))))as[L|[R|[Z|Z]]];try tauto;nia.
Qed.
End QI7.

Module Qe2.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Import QaqI.
Import Qzl.
Import QfL Qaq QI7 Qli QbT.
Definition Yvl(owns:word 64 -> N -> Prop)tab stride keys nodes ord cap :=
forall base bytes,owns base bytes ->Ynz base bytes tab keys nodes ord cap stride.

Lemma contained_outside base bytes a other len:
YA base bytes a -> YS base bytes other len ->Yu4 a other len.
Proof. unfold YA,YS,Yu4;intros[? ?] [?|?];[left|right];lia. Qed.

Theorem YcpJ {F} (s t:state 64 F)tab heap key value ret size stride lanes
(owns:word 64 ->N ->Prop):
YHO s heap tab size stride(Yvl owns tab stride) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,Yct key size a ->exists base bytes,owns base bytes /\YA base bytes a) ->
w2n key+size<=dimword 64 ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->
sourceBase<=w2n tab ->YkQ size ->stride=8*lanes ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n Yy /\
YHO t stop tab size stride(Yvl owns tab stride)) /\
forall base bytes a,owns base bytes ->YA base bytes a ->memory t a=memory s a.
Proof.
intros Entry Bounds Query Fit Hp Ah Limit Base Width Str M T K V Run.
split.
- eapply Yb1z;[exact Entry| |exact Hp|exact Ah|exact Limit|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+ intros ks ns os cap ns' os' Sep Nodes Order b len Hb.
destruct(Sep b len Hb)as(Header & _);destruct(Bounds b len Hb)as(_ & _ & End).
split;[exact Header|split;[left;exact End|split;left;lia]].
+ intros ks ns os cap pos next Ready Sep.
pose proof Ready as(((_ & _ & _ & _ & Small & _) & _) & _).
apply Ycy9;[unfold YkQ in Width;lia|exact Small|exact Fit| |].
* intros a H;destruct(Query a H)as(b & len & Hb & [_ End]);specialize(Bounds b len Hb);lia.
* intros a H;destruct(Query a H)as(b & len & Hb & Own).
destruct(Sep b len Hb)as(A & B & C & D);unfold YbRt.
pose proof(contained_outside _ _ _ _ _ Own A);pose proof(contained_outside _ _ _ _ _ Own B);
pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
- intros b len a Hb Cell;destruct Entry as(ks & ns & os & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
destruct(Bounds b len Hb)as(Low & Size & Below).
pose proof Ready as((((Floor & NR & ORoom) & _) & _) & _).
eapply YatJ with(tab:=tab)(heap:=heap)(keys:=ks)(nodes:=ns)(ord:=os)(cap:=2*half)(stride:=stride)(pos:=pos)(size:=size)(next:=next)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit| |exact T|exact K|exact V| |exact Low|exact Size|exact Below|exact(Sep b len Hb)|exact Run|exact Cell].
+ lia.
+ right;split;[exact Width|split;[exact Ready|]];lia.
Qed.
End Qe2.

Module Qdp.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL QbT.
Section ProtectedUnion.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).
Definition Yb5 key:=w2n key+size<=dimword 64 /\
forall a,Yct key size a ->exists b len,owns b len /\YA b len a.
Definition YbQv(s:state 64 F) := forall t:state 64 F,memaddrs t=memaddrs s ->
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) ->
YbcB t src Yb5.


Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:YkQ size.
Hypothesis Str:stride=8*lanes.






End ProtectedUnion.
End Qdp.

Module QmB.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp QY Qd0 QaI QbT.
Lemma YbOW(keys leaf:word 64)size stride lanes cap:
aligned 3 keys ->stride=8*lanes ->size<=stride ->w2n leaf<=cap ->
w2n keys+(cap+1)*stride<dimword 64 ->
let key:=(keys+leaf*n2w stride)%w in
w2n key+size<=dimword 64 /\
forall a,Yct key size a ->YA keys((cap+1)*stride)a.
Proof.
intros A Step Width Index End key.
assert(I:w2n leaf*stride+stride<=(cap+1)*stride)by nia.
assert(E:w2n key=w2n keys+w2n leaf*stride).
{ unfold key;rewrite <-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq by lia;reflexivity. }
apply aligned_iff in A;change(w2n keys mod 8=0)in A.
assert(R:((cap+1)*stride)mod 8=0)by(rewrite Step;replace((cap+1)*(8*lanes))with(((cap+1)*lanes)*8)by ring;apply N.mod_mul;discriminate).
split;[lia|]. intros a(j & J & ->);unfold YA;rewrite(Ynn key size j)by lia.
lia.
Qed.

Theorem YkVH {F} (s:state 64 F)src keys nodes ord size stride lanes cap pos next
(owns:word 64 -> N ->Prop):
YxL s src keys nodes ord size stride cap pos next ->
w2n next<=cap ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys((cap+1)*stride) ->owns ord((cap+1)*8) ->
YbQv src size owns s.
Proof.
intros((Lay & _) & root & live & tag & (Index & _) & Live)Next Al Step Header KeyArray OrdArray.
destruct Lay as((NR & ORoom & Fit) & Tab & Nodes & Pc & Small & _ & Str & Ks & _ & Count & Order).
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
change(w2n Yy)with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->Yaj s src off v ->Yaj t src off v).
{ intros off v B[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same src 88 _ Header);[exact V|]].
unfold YA;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In)as(leaf & Read & Valid).
specialize(Live leaf Valid);exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord((cap+1)*8)_ OrdArray);[exact Read|].
unfold YA,Ye8;rewrite <-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq by
(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YbOW keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64)with 18446744073709551616;lia))as(End & Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
End QmB.

Module Qh6.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Definition Ytq tab ks ns ord cap stride(b:word 64)len:=
(b=tab /\len=88) \/ (b=ks /\len=(cap+1)*stride) \/ (b=ns /\len=(cap+1)*32) \/(b=ord /\len=(cap+1)*8).
Theorem YaHm {F}(s t:state 64 F)tab ks ns ord size stride lanes cap pos next:
YxL s tab ks ns ord size stride cap pos next ->w2n next<=cap ->
aligned 3 ks ->stride=8*lanes ->YkQ size ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,Ytq tab ks ns ord cap stride b len ->YA b len a ->memory t a=memory s a) ->
YxL t tab ks ns ord size stride cap pos next.
Proof.
intros((Layout & Head) & root & live & tag & (Idx & Part & Prefix) & Bound)Nx Al Step Width Dom Endian Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->Yaj s tab off v ->Yaj t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YA;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbJ ns i(n2w off))=memory s(YbJ ns i(n2w off))).
{ intros i off Live O;pose proof(Bound i Live)as Valid;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YA;rewrite(YqO ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
split.
- split.
+ pose proof(proj1 Layout)as Range;unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
- exists root,live,tag;split;[|exact Bound].
pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y0j s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YA;rewrite(YMs ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64)in *.
assert(Tree0:Yqv s ns bits live tag)by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(YccZ s t ns ns bits live tag Tree0(fun i=>QkU.slot_address ks i stride)(fun i=>QkU.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold YjY;destruct side;rewrite Node by(assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(YbOW ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_ & Cells).
assert(A:QkU.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold QkU.slot_address,byte_offset;rewrite <-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Yc6,Yg7,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto].
Qed.
End Qh6.

Module Qco.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL QbT.
Import QwW.
Definition YyJ {F}(s:state 64 F) (heap tab:word 64)size stride(owns:word 64 ->N ->Prop):=
exists ks ns ord half,let cap:=2*half in
YdP s tab ks ns ord(n2w 0)size stride cap /\
Ydj s tab(n2w 0)(n2w 1)cap stride /\Yd5 s tab /\1<=half /\
aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\
Yvl owns tab stride ks ns ord cap.

Theorem YbZc {F}(s t:state 64 F)tab heap size stride owns key value ret:
YyJ s heap tab size stride owns ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
Yo s heap ->w2n heap<=w2n Yy ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Yo t heap /\YHO t heap tab size stride(Yvl owns tab stride) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)
Bounds Hp Limit M T K V Run.
set(cap:=2*half)in *.
destruct(YaGW s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V
Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(G & Ready).
split;[unfold Yo;rewrite G;exact Hp|split].
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact Sep|split].
+ apply Yca0;[lia|exact Ready].
+ repeat split;try assumption;change(2<=2*half);lia.
- intros b len a O Own;destruct(Bounds _ _ O)as(Low & Size & Fits).
pose proof Lay as((Floor & NR & ORoom) & _).
eapply YatJ with(tab:=tab)(heap:=heap)(pos:=n2w 0)(next:=n2w 1)(size:=size)
(keys:=ks)(nodes:=ns)(ord:=ord)(cap:=cap)(stride:=stride)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit|unfold cap;lia|exact T|exact K|exact V| |exact Low|exact Size|exact Fits|exact(Sep b len O)|exact Run|exact Own].
left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
Qed.
End Qco.

Module Qq8.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QZ QvO Qiz.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qaar Qvx.
Lemma YaR4 {F} (s t:state 64 F)a e addr w :
eval s a=Some(ValWord addr) -> eval s e=Some(Val w) ->
evaluate(panLang.Store a e,s)=(None,t) ->
memaddrs s addr /\ memory t addr=w /\
(forall x,x<>addr -> memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,W in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN addr(memaddrs s)))as[inside|];[|discriminate E].
injection E as <-. split;[exact inside|]. cbn[memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma YjDh {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret value:
YlR tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yaj s tab 48 order ->
memory s(YbJ nodes idx(n2w 8))=value -> evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes idx(n2w 8))=value.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YcqZ _ _ _ _ _ _ R Ix P)as(A & B' & C & E & _).
pose proof(YeEM s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
rewrite Mem;[exact Pos|apply Yb4n;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low & NR & OR);change(w2n Yy)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(YqO nodes idx(n2w 8)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Ye8,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YcMy tab nodes cap idx(n2w 8));[destruct R as(Lo & NR & OR);unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem Yjrl {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "n")idx -> Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yaj s tab 40 nodes -> Yaj s tab 24 pos -> Yaj s tab 48 order ->
evaluate(Ya5O,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes idx(n2w 8))=value.
Proof.
intros Layout Ix Bound T I K V(Dn & Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydn _ _ _ _ T Dn Mn)in Read;injection Read as <-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in *.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yav;[discriminate|exact I]).
destruct(YcM _ _ _ _ _ _ Body)as(u & S0 & Tail).
pose proof(YanJ one u tab nodes order idx cap(n2w 0) (panLang.Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu & Du & Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcM _ _ _ _ _ _ Tail)as(z & S8 & More).
destruct(YanJ u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz & Dz & Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v & fin & Read & Writes & ->).
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yaj z tab 24 pos).
{ destruct Count as(D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydn _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as <-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in *.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcM _ _ _ _ _ _ Writes)as(endst & S16 & Mark).
destruct(YanJ pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le & De & He).
assert(OrdE:Yaj endst tab 48 order).
{ destruct Ord as(D & C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(YbJ nodes idx(n2w 8))=value).
{ exact(proj1(proj2(YaR4 u z _(Var Local(strlit "value"))_ _(YBj u _ _ _(n2w 8)Bu Iu)Vu S8))). }
destruct(YbE pre endst _(Var Local(strlit "pos"))_ _(YBj pre _ _ _(n2w 16)Bp Ip)P S16)as(_ & _ & Other).
change(memory fin(YbJ nodes idx(n2w 8))=value).
eapply(YjDh endst fin tab nodes idx bytes pos order cap ret value Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply Yb4n;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem YfGv {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes idx(n2w 8))=value.
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(Yjrl u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
End Qq8.

Module Q5m.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QOV QwX QgP.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Q9h.
Import QPv Q6L Qvx.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QMs.
Import QsO QcD QmM Qac.
Import Qr4.

Import Qq8 QeQ.
Theorem Yf8E {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes next(n2w 8))=value.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(Ycpb entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:Yzb pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yzb;repeat first[assumption|split|lia]. }
pose proof(YfGv pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
exact Result.
Qed.

Lemma YiMR {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> memory t(YbJ nodes idx(n2w 8))=value.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id & G & H & Lay).
pose proof(Yf8E entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as Cell.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(YcM _ _ _ _ _ _ Tail)as(fin & Store & End).
pose proof(YoG _ _ _ End)as EndState.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Lp:Ya pre(strlit "nl")idx)by apply YaS.
destruct(YbE pre fin _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp)Lp Store)as(_ & _ & Other).
change(memory u(YbJ nodes idx(n2w 8))=value);rewrite EndState;change(memory fin(YbJ nodes idx(n2w 8))=value).
rewrite Other;[exact Cell|].
destruct Layout as((Low & NR & OR) & _);intro Eq;apply(f_equal w2n)in Eq.
rewrite(YqO nodes idx(n2w 8)cap ltac:(pose proof(w2n_lt order);lia)Ix ltac:(reflexivity)),Yq in Eq by(pose proof(w2n_lt order);lia).
change(w2n(n2w 8:word 64))with 8 in Eq;lia.
Qed.

Theorem Ydtz {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> memory t(YbJ nodes idx(n2w 8))=value.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab keys nodes order pos size stride cap)by
(change(YdP z tab keys nodes order pos size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
exact(YiMR st0 fin tab idx size stride keys nodes order pos cap value ret
(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Q5m.

Module Qbs.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import Qac.
Definition local_destination(dst:option varname):option(varkind*varname):=
match dst with Some n=>Some(Local,n)|None=>None end.
Definition YCU {F}(s:state 64 F)(dst:option varname)(ret:panSem.v 64):=
match dst with Some n=>locals s |+ (n,ret)|None=>locals s end.
Lemma YcW {F}(s t:state 64 F)dst f args:
evaluate(Call(Some(local_destination dst,None))f args,s)=(None,t) ->
exists body ls sh ret u,QJ.entry_call s f args body ls sh /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\
Yl t=Yl u /\locals t=YCU s dst ret.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
exists p,ls,sh,v,u;split;[exists vs;auto|split;[exact B|]].
destruct dst;cbn[local_destination]in E.
- destruct(is_valid_value _ _ _ _)in E;[injection E as <-;split;reflexivity|discriminate E].
- injection E as <-;split;reflexivity.
Qed.
End Qbs.

Module QtH.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Local Abbreviation new_body := (Yh guestFn_htab_new).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition YhJP:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")
[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition Ykkd:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Definition Yaao:=Seq YhJP Ykkd.
End QtH.

Module Q0O.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import asm.
Import QtH Qag8.
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).
Definition YarC:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))].
Definition YSy:exp 64:=Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition YacI:prog 64:=panLang.Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))).
Definition YWQ:=panLang.Seq(If YSy Yaao YacI)YarC.




Local Opaque Yi evaluate.
End Q0O.

Module QUh.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import asm.
Import QtH Qag8.
Import Q0O Qaad Qac.
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Definition YjeM:=Dec(strlit "binner")One(panLang.Const(n2w 0))YWQ.
Definition get_outer:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]YjeM.






Example get_decl:FLOOKUP Yi(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],(get_body,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End QUh.

Module QafY.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Fixpoint local_returns(p:prog 64):option(list(exp 64)):=
match p with
|Skip=>Some[]
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match local_returns a,local_returns b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end
|Dec _ _ _ p|DecCall _ _ _ _ p=>local_returns p
|_=>None end.
Local Opaque evaluate.
Theorem Yktv {F} p xs:local_returns p=Some xs ->
forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists expr st,List.In expr xs /\ reached root start(panLang.Return expr)st /\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn[local_returns]in Check;try discriminate Check;
intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Body].
- destruct(local_returns p1)as[lefts|];[|discriminate Check];destruct(local_returns p2)as[rights|];[injection Check as <-|discriminate Check].
destruct(evaluate(p1,st0))as[[r|]u]eqn:First.
+ injection Run as -> <-. destruct(IHp1 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))First)as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First))Run)as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(local_returns p1)as[lefts|];[|discriminate Check];destruct(local_returns p2)as[rights|];[injection Check as <-|discriminate Check].
destruct(eval st0 e)as[[[w]| | ]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Branch.
destruct(negb _)eqn:Z in Run,Branch.
+ destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run)as(x & st & In & R & E);exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run)as(x & st & In & R & E);exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body].
repeat split;assumption.
- injection Check as <-;destruct(eval st0 e)eqn:E;[|discriminate Run];destruct(_<=?_)in Run;[injection Run as -> _|discriminate Run].
exists e,st0;split;[now left|auto].
Qed.
End QafY.

Module QFe.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import asm.
Import QtH Qag8.
Import Q0O Qaad Qac.
Import QUh QafY Qgn Qag.
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).
Definition YcrT:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition YbJH:exp 64:=Op Add[YeB 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].
Definition YcW2:exp 64:=panLang.RStruct[panLang.Const(n2w 1);panLang.Load One YbJH].
Example lookup_returns:local_returns get_body=Some[YcrT;YcrT;YcW2].
Proof. reflexivity. Qed.
Lemma YfCk {F} p(s t:state 64 F)ret:
local_returns p=Some[YcrT;YcrT;YcW2] ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached p s(panLang.Return YcW2)st /\
eval st(panLang.Load One YbJH)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof.
intros Returns Run;destruct(Yktv _ _ Returns p s s t ret(reached_root _ _)Run)
as(e & st & [<-|[<-|[<-|[]]]] & At & Read);try solve[left;injection Read as <-;reflexivity].
right;change(eval st(panLang.RStruct[panLang.Const(n2w 1);panLang.Load One YbJH])=Some ret)in Read.
remember(panLang.Load One YbJH)as expr in Read;cbn[eval extra.OPT_MMAP]in Read.
destruct(eval st expr)as[v|]eqn:Val in Read;[|discriminate Read];subst expr.
injection Read as <-;exists st,v;auto.
Qed.
Lemma YOj {F}(s t:state 64 F)ret:
evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached get_body s(panLang.Return YcW2)st /\
eval st(panLang.Load One YbJH)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof. exact(YfCk get_body s t ret lookup_returns). Qed.
End QFe.

Module Qapl.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import asm.
Import QtH Qag8.
Import Q0O Qaad Qac.
Import QUh QafY Qgn Qag.
Import QFe QagD Qei QDf QmM QdF Qo2.
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Definition YbTv:=match get_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YbGk(f:mlstring):=bool_decide(f=strlit "memeq").
Definition YdzK(p:prog 64):=match p with panLang.Return(panLang.RStruct[panLang.Const one;panLang.Load One _])=>bool_decide(one=n2w 1)|_=>false end.
Example hit_frame_checks:forallb(YaE YdzK YbGk)(functions guestAst)=true /\
local_path_check(strlit "t")YbGk YbTv=true /\local_path_check(strlit "leaf")YbGk YbTv=true /\
checked_frame_control(fun _=>false)YbGk YbTv=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yi6Z {F}(start st:state 64 F):code start=Yi ->reached YbTv start(panLang.Return YcW2)st ->
FLOOKUP(locals st)(strlit "t")=FLOOKUP(locals start)(strlit "t") /\
FLOOKUP(locals st)(strlit "leaf")=FLOOKUP(locals start)(strlit "leaf") /\Yl st=Yl start.
Proof.
intros Code At;destruct hit_frame_checks as(Closed & T & Leaf & Frame).
split;[exact(YaAe YdzK YbGk _ _ _ Closed Code T _ _ At eq_refl)|split].
- exact(YaAe YdzK YbGk _ _ _ Closed Code Leaf _ _ At eq_refl).
- refine(YfCc YdzK YbGk YbGk YbTv start
(fun s=>s=Yl start)Closed(fun _ x=>x)Code _ _ _ Frame eq_refl At eq_refl).
intros f vs p ls rt H L entry finish v Reach Run Initial.
apply bool_decide_spec in H;subst f;lookup_merge_table_body L(Yh guestFn_memeq).
rewrite(YZc entry finish _(YN _ _ Code _ _ Reach)Run);exact Initial.
Qed.
End Qapl.

Module QWF.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import asm.
Import QtH Qag8.
Import Q0O Qaad Qac.
Import QUh Qgn Qag.
Import QFe QagD Qei QDf QmM QdF Qo2.
Import QgP Q66 Qapl QmG QabT Qat QaI Qea Qc9 QZ Qg0 QafY Q75.
Import lemmas.
Import QcD.
Local Abbreviation get_body := (Yh guestFn_htab_get).
Local Abbreviation find_body := (Yh guestFn_htab_find_leaf).
Local Opaque evaluate Yi.
Lemma YfS2 {F}(s t:state 64 F)tab key ret:
code s=Yi ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->
Yd5 s tab ->evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in * end.
pose proof(Yavo en z tab v eq_refl Empty Call)as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x)in * end.
assert(L:Ya cont(strlit "leaf")(n2w 0))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;
cbn[evaluate_body eval]in Tail;rewrite L in Tail.
change(evaluate(panLang.Return YcrT,cont)=(Some(panSem.Return ret),u))in Tail || idtac.
rewrite(evaluate_eqn(panLang.Return _))in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u))in Tail.
now injection Tail.
Qed.
End QWF.

Module Qaqh.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import asm.
Import QtH Qag8.
Import Q0O Qaad Qac.
Import QUh Qgn Qag.
Import QFe QagD Qei QDf QmM QdF Qo2.
Import QgP Q66 Qapl QmG QabT Qat QaI Qea Qc9 QZ Qg0 QafY Q75.
Import lemmas.
Local Abbreviation get_body := (Yh guestFn_htab_get).
Local Abbreviation find_body := (Yh guestFn_htab_find_leaf).
Local Opaque Yi evaluate.
Lemma Yjwb {F}(s:state 64 F)tab nodes leaf result:
Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->Yaj s tab 40 nodes ->
eval s(panLang.Load One YbJH)=Some(ValWord result) ->
memory s(YbJ nodes leaf(n2w 8))=Word result.
Proof.
intros T L[D N]Read.
assert(A:eval s YbJH=Some(ValWord(YbJ nodes leaf(n2w 8)))).
{ unfold YbJH;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T D N),L.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=Some(ValWord(YbJ nodes leaf(n2w 8))));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in Read;rewrite A in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)in Read;[|discriminate Read];destruct(memory s(YbJ nodes leaf(n2w 8)))eqn:H;
injection Read as <-;reflexivity.
Qed.
Lemma Yj6G next stop a b:lookup_path next stop a b ->stop b.
Proof. intro Path;induction Path;assumption. Qed.
Theorem YjyG {F}(s t:state 64 F)tab key bytes nodes root live tag ptr:
code s=Yi ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->
Yaj s tab 0 bytes ->Yaj s tab 40 nodes ->Yaj s tab 56 root ->
Yqv s nodes(bytes*n2w 8)%w live tag ->live root ->(forall i,live i ->i<>n2w 0) ->
evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),t) ->
exists leaf,live leaf /\tag leaf=(bytes*n2w 8)%w /\ memory s(YbJ nodes leaf(n2w 8))=Word ptr.
Proof.
intros C K T B N R Tree Top NZ Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & ret & z & u & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct(YanT en z tab bytes nodes root live tag key ret eq_refl eq_refl B N R Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yj6G _ _ _ _ Path)as[Zero|Terminal];[contradiction(NZ leaf Valid)|].
pose proof(YzV en z _ C Call)as Frame.
set(cont:=set_var(strlit "leaf")(ValWord leaf)(set_locals(locals s)z))in *.
assert(InitialFrame:Yl cont=Yl s)by exact Frame.
change(evaluate(YbTv,cont)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),u))in Tail.
destruct(YfCk YbTv cont u _ eq_refl Tail)as[Bad|(st & val & Site & Read & Eq)];[discriminate Bad|injection Eq as <-].
destruct(Yi6Z cont st(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Site)as(Tst & Leaf & Fr).
assert(Tab:Ya st(strlit "t")tab)by(unfold Ya;rewrite Tst;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(L:Ya st(strlit "leaf")leaf)by(unfold Ya;rewrite Leaf;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Slot:Yaj st tab 40 nodes)by(change(Yaj(Yl st)tab 40 nodes);rewrite Fr,InitialFrame;exact N).
exists leaf;split;[exact Valid|split;[exact Terminal|]];pose proof(Yjwb st tab nodes leaf ptr Tab L Slot Read)as Cell.
change(memory(Yl st)(YbJ nodes leaf(n2w 8))=Word ptr)in Cell;rewrite Fr,InitialFrame in Cell;exact Cell.
Qed.
End Qaqh.

Module Qs5.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import asm.
Import QtH Qag8.
Import Q0O Qaad Qac.
Import QUh Qgn Qag.
Import QFe QagD Qei QDf QmM QdF Qo2.
Import QgP Q66 Qapl QmG QabT Qat QaI Qea Qc9 QZ Qg0 QafY Q75.
Import lemmas.
Import QWF QcD Qaqh QlW QbD.
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).
Definition YjyR(f:mlstring):=bool_decide(f=strlit "htab_find_leaf" \/ f=strlit "memeq").
Lemma YAJ {F}(s t:state 64 F)v:code s=Yi ->
evaluate(get_body,s)=(Some(panSem.Return v),t) ->Yl t=Yl s.
Proof.
intros C Run;refine(YKw get_body s(fun st=>st=Yl s)C
(fun _=>false)YjyR _ ltac:(intros p H;discriminate H)get_body eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs p ls rt H L entry finish r At E Initial;apply bool_decide_spec in H as[->| ->].
- lookup_merge_table_body L(Yh guestFn_htab_find_leaf).
rewrite(YzV entry finish _(YN _ _ C _ _ At)E);exact Initial.
- lookup_merge_table_body L(Yh guestFn_memeq).
rewrite(YZc entry finish _(YN _ _ C _ _ At)E);exact Initial.
Qed.
Definition Yfd0 {F}(s:state 64 F)(t:word 64)(owns:word 64->Prop):=
exists bytes nodes root live tag,Yaj s t 0 bytes /\Yaj s t 40 nodes /\
Yaj s t 56 root /\Yqv s nodes(bytes*n2w 8)%w live tag /\live root /\
(forall i,live i ->i<>n2w 0) /\
forall i v,live i ->tag i=(bytes*n2w 8)%w ->memory s(YbJ nodes i(n2w 8))=Word v ->owns v.
Lemma YiPh {F}(s t:state 64 F)tab key value owns:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Yfd0 s tab owns ->evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->
owns value.
Proof.
intros C T K(bytes & nodes & root & live & tag & B & N & R & Tree & Top & NZ & Row)Run.
destruct(YjyG s t tab key bytes nodes root live tag value C K T B N R Tree Top NZ Run)
as(i & Valid & Terminal & Read);exact(Row i value Valid Terminal Read).
Qed.
Definition Ywi {F}(s:state 64 F)tab owns:=Yd5 s tab \/Yfd0 s tab owns.
Lemma YQM {F}(s t:state 64 F)tab key value owns:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ywi s tab owns ->evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->
owns value.
Proof.
intros C T K[Empty|Rows]Run;[pose proof(YfS2 s t tab key _ C K T Empty Run);discriminate|].
exact(YiPh s t tab key value owns C T K Rows Run).
Qed.
Local Opaque evaluate Yi.
End Qs5.

Module Qmx.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU Qhg.

Import QjT Qls.

Import QlW QlX.
Import QY QaI.

Import Q5m Qr4 QeQ Qea.
Import QgP Qs5 QbmN QkN.
Definition Ys5 {F}(s:state 64 F) (nodes bits next:word 64) (owns:word 64 ->Prop):=
forall i v,0<w2n i<w2n next ->Yfa s nodes i 24 bits ->
Yfa s nodes i 8 v ->owns v.

Lemma Ye3h {F}(s:state 64 F)tab ks ns ord size stride cap pos next owns:
YxL s tab ks ns ord size stride cap pos next ->
Ys5 s ns(n2w(size*8))next owns ->Yfd0 s tab owns.
Proof.
intros(_ & root & live & tag & (Index & _) & Bound)Rows.
destruct Index as(_ & _ & Len & _ & Nodes & _ & Root & (Tree & Top & NZ & _) & _).
exists(n2w size),ns,root,live,tag;split;[exact Len|split;[exact Nodes|split;[exact Root|split;[exact Tree|split;[exact Top|]]]]].
split;[intros i L E;specialize(Bound i L);subst i;change(0<0<w2n next)in Bound;lia|].
intros i v L Term Value;apply(Rows i v(Bound i L));[|exact Value].
rewrite <-word_mul_n2w,<-Term;exact(proj1(proj1(Tree i L))).
Qed.

Lemma Ycjv {F}(s t:state 64 F)old new bits next owns:
Ys5 s old bits next owns ->
(forall i lane,0<w2n i<w2n next ->(lane=1 \/lane=3) ->
memory t(YbJ new i(n2w(8*lane)))=memory s(YbJ old i(n2w(8*lane)))) ->
Ys5 t new bits next owns.
Proof.
intros Rows Copy i v I Tag Val;apply(Rows i v I);unfold Yfa in *.
- pose proof(Copy i 3 I(or_intror eq_refl))as H;change(8*3)with 24 in H;congruence.
- pose proof(Copy i 1 I(or_introl eq_refl))as H;change(8*1)with 8 in H;congruence.
Qed.

Lemma Yesn {F}(s:state 64 F)nodes bits next(after:word 64)owns:
w2n after=w2n next+1 ->Ys5 s nodes bits next owns ->
(forall v,Yfa s nodes next 24 bits ->Yfa s nodes next 8 v ->owns v) ->
Ys5 s nodes bits after owns.
Proof.
intros End Rows New i v Bound Tag V;destruct(N.eq_dec(w2n i)(w2n next))as[E|E].
- apply w2n_11 in E;subst i;auto.
- apply(Rows i v);[lia|exact Tag|exact V].
Qed.
End Qmx.

Module QcTA.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU Qhg.

Import QjT Qls.

Import QlW QlX.
Import QaI.

Import Qr4 QeQ Qea.
Import QgP Qs5 QkN.
Import Qmx Q5m Q54 QbmN Qme Qfi QuL Qds QwW Qk9 QwH QY.
Import QHa Q1g QZa Qvx QsR Qgn.
Lemma Ylxl tab nodes order cap ni nl n p i off v:
YlR tab nodes order cap ->w2n i<=cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
(off=24 \/(off=8 /\ i<>ni /\ i<>p)) ->
~List.In(YbJ nodes i(n2w off),v)(YOz tab nodes ni nl n p).
Proof.
intros(Floor & Room & End)I Ni Nl Nn P Fields Writes.
assert(O:off<32)by lia.
assert(H:forall j k,w2n j<=cap ->k<32 ->YbJ nodes j(n2w k)=YbJ nodes i(n2w off) ->i=j /\off=k).
{ intros j k J K Eq;exact(YagN nodes order cap i j off k Room I J O K(eq_sym Eq)). }
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|now left]]).
assert(Dtab:(tab+n2w 56)%w<>YbJ nodes i(n2w off)).
{ apply(Yyl tab nodes cap i _ 56 Sep I);[rewrite w2n_n2w,N.mod_small;[lia|change(off<18446744073709551616);lia]|lia]. }
cbn[YOz List.In]in Writes.
repeat destruct Writes as[Pair|Writes];try contradiction;
pose proof(f_equal(@fst(word 64)(word 64))Pair)as Eq;cbn[fst]in Eq;
first[exact(Dtab Eq)|match type of Eq with YbJ _ ?j(n2w ?k)=_ =>destruct(H j k ltac:(assumption)ltac:(lia)Eq);intuition congruence end].
Qed.
Theorem YgR5 {F}(s t:state 64 F)tab nodes order cap ni nl n p ret bits next owns:
YlR tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
~Yfa s nodes ni 24 bits ->(p=n2w 0 \/~Yfa s nodes p 24 bits) ->
Ys5 s nodes bits next owns ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->Ys5 t nodes bits next owns.
Proof.
intros R Bound Ni Nl Nn P New Parent Rows T Read Bi Bl Bn Bp Run i v Id Tag V.
pose proof(YaOL s t tab nodes ni nl n p ret T Read Bi Bl Bn Bp Run)as Effect.
assert(Keep:forall off,(off=24 \/(off=8 /\ i<>ni /\ i<>p)) ->
memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros off Field;destruct(Effect(YbJ nodes i(n2w off)))as[Same|(w & _ & Write)];[exact Same|].
exfalso;exact(Ylxl tab nodes order cap ni nl n p i off w R ltac:(lia)Ni Nl Nn P Field Write). }
unfold Yfa in Tag,V;rewrite(Keep 24(or_introl eq_refl))in Tag.
apply(Rows i v Id Tag);unfold Yfa;rewrite <-Keep;[exact V|right;split;[reflexivity|]].
split;intro E;subst i;[exact(New Tag)|destruct Parent as[Z|Diff];[subst p;change(0<0<w2n next)in Id;lia|exact(Diff Tag)]].
Qed.
End QcTA.

Module QbWb.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU Qhg.

Import QjT Qls.

Import QlW QlX.
Import QaI.

Import Qr4 QeQ Qea.
Import QgP Qs5 QkN.
Import Qmx Q5m Q54 QbmN Qme Qfi QuL Qds QwW Qk9 QwH QY.
Theorem Yghp {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret owns:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
Ys5 s nodes(n2w(size*8))next owns ->owns value ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Ys5 t nodes(n2w(size*8)) (next+n2w 1)%w owns.
Proof.
intros M T V Head Ix P Layout Rows New Run.
destruct(YaSu s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as(Old & _).
pose proof(Yf8E s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as Stored.
pose proof Layout as((_ & _ & Room) & _);change(w2n Yy)with 2952790016 in Room.
apply(Yesn t nodes(n2w(size*8))next _ owns).
- apply Yq;change(dimword 64)with 18446744073709551616;lia.
- apply(Ycjv s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v _ R;unfold Yfa in R;rewrite Stored in R;injection R as <-;exact New.
Qed.
Theorem YiYh {F} (s t:state 64 F)tab heap old order idx cap stride ret bits owns:
code s=Yi ->YlR tab old order cap ->Yj s tab 40=Word old ->Yj s tab 48=Word order ->
Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
YjO cap stride ->YjW cap stride ->
w2n idx=cap+1 ->Ys5 s old bits idx owns ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes,Yj t tab 40=Word nodes /\Ys5 t nodes bits idx owns.
Proof.
intros C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Edge Rows Run.
destruct(YcR3 s t tab heap old order idx cap stride ret C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run)
as(nodes & ord & Ns & _ & _ & _ & _ & _ & _ & Copy & _).
exists nodes;split;[exact Ns|apply(Ycjv s t old nodes bits idx owns Rows)].
intros i lane Range Cases;apply Copy;lia.
Qed.
Theorem YgcB {F}(s t:state 64 F)tab nodes order next cap bit bits ret owns:
YlR tab nodes order cap ->w2n next<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YC0 s tab next(n2w cap) ->Yaj s tab 40 nodes ->
Ys5 s nodes bits next owns ->bit<>bits ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
Ys5 t nodes bits(next+n2w 1)%w owns.
Proof.
intros R Ix C T B Head Ns Rows Diff Run.
destruct(Ycdj s t tab nodes order next cap bit ret R Ix C T B Head Ns Run)
as(_ & Tag & _ & Old & _).
destruct R as(_ & _ & Room);change(w2n Yy)with 2952790016 in Room.
apply(Yesn t nodes bits next _ owns).
- apply Yq;change(dimword 64)with 18446744073709551616;lia.
- apply(Ycjv s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v E;unfold Yfa in Tag,E;congruence.
Qed.
End QbWb.

Module Qdi2.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import QcTA QbWb Qmx.
Theorem Ylgq {F}(s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret owns:
let bits:=(n2w size*n2w 8)%w in
Yzb s tab ni size stride keys nodes order count cap ->
YIN s nodes root bits cap live tag ->w2n nl<=cap ->~live ni ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YC0 s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
Ys5 s nodes bits ni owns ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
Ys5 t nodes bits(ni+n2w 1)%w owns.
Proof.
intros bits Layout Tree BL Fresh Sub Par Strict Head Code Bit T L N P Rows Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Layout as(Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as(Ordered & Top & Bound & _).
assert(Small:w2n d<w2n bits)by(pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(Ycdj entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> & Internal & Header & Other & _).
pose proof(YgcB entry z tab nodes order ni cap d bits(ValWord ni)owns Ranges BI Code eq_refl eq_refl Head Ns Rows ltac:(intro E;rewrite E in Small;lia)Call)as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bound p Valid)]).
pose proof Ranges as(_ & _ & End);change(w2n Yy)with 2952790016 in End.
apply(YgR5 pre fin tab nodes order cap ni nl n p ret bits(ni+n2w 1)%w owns Ranges
ltac:(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia)BI BL(Bound n Sub)BP).
- change(~Yfa z nodes ni 24 bits);unfold Yfa in Internal;intro E;unfold Yfa in E;rewrite Internal in E;injection E as Eq;rewrite Eq in Small;lia.
- destruct Par as[(-> & _)|(Valid & Cut & _)];[now left|right].
pose proof(proj1(proj1(Ordered p Valid)))as Tag;change(~Yfa z nodes p 24 bits);unfold Yfa.
rewrite Other by(first[exact BP|intro E;subst p;contradiction|lia]);change(~Yfa s nodes p 24 bits);unfold Yfa in Tag |- *;rewrite Tag;intro E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Kept.
- apply Yav;[discriminate|exact T].
- apply(Ydn pre tab 40 nodes ltac:(apply Yav;[discriminate|exact T]));[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|change(Yj z tab 40=Word nodes);rewrite Header by lia;exact(proj2 Ns)].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- exact Tail.
Qed.
End Qdi2.

Module Qdi3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QLC Qah5 QbB6 Q2i.
Import QbWb Qmx QcfO.
Theorem YiXq {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret bits owns:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
YjO cap stride ->YjW cap stride ->
w2n idx=cap+1 ->Ys5 s old bits idx owns ->d<>bits ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes,Yaj t tab 40 nodes /\Ys5 t nodes bits(idx+n2w 1)%w owns.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Edge Rows Diff Run.
pose proof Stage as(_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YdxQ entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> & nodes & ord & Layout2 & Stage2 & Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof(YZS pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout as(Ranges & _ & _ & _ & _ & _ & _ & _ & [_ Old] & _ & [_ Ord]).
destruct(YiYh entry z tab heap old order idx cap stride(ValWord idx)bits owns C Ranges Old Ord eq_refl Head Hp Lim Al AO End ltac:(lia)Fit Large Edge Rows Call)as(ns & Stored & Kept).
pose proof Layout2 as(R2 & _ & _ & _ & _ & _ & _ & _ & Slot & _).
assert(Same:ns=nodes)by(pose proof(proj2 Slot)as S;change(Yj z tab 40=Word nodes)in S;congruence).
subst ns.
destruct(YdAA pre fin tab nodes ord idx(2*cap)d ret R2 ltac:(lia)
(YaS _ _ _)ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit])Slot Tail)
as(_ & Tag & Header & Other & _).
exists nodes;split.
- change(Yaj fin tab 40 nodes);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Slot)|rewrite Header by lia;exact(proj2 Slot)].
- apply(Yesn fin nodes bits idx _ owns).
+ apply Yq;destruct R2 as(_ & _ & B);change(w2n Yy)with 2952790016 in B;change(dimword 64)with 18446744073709551616;lia.
+ apply(Ycjv pre fin nodes nodes bits idx owns Kept);intros i lane I Case;apply Other;[lia|intro E;subst i;lia|lia].
+ intros v E;unfold Yfa in E,Tag;congruence.
Qed.
End Qdi3.

Module Qdi4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QLC Qah5 QbB6 Q2i.
Import QbWb QcfO.
Import Qmx QcTA QsR.
Theorem YjdP {F}(s t:state 64 F)tab keys nodes ord root size stride pos ni nl n p d cap live tag next owns ret:
let bits:=(n2w size*n2w 8)%w in
YaBR s tab keys nodes ord root size stride pos ni nl n p d cap live tag ->
live n ->w2n d<w2n bits ->w2n next<=cap+1 ->w2n nl<=cap ->Ys5 s nodes bits next owns ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->Ys5 t nodes bits next owns.
Proof.
intros bits((R & BI & _ & _ & _ & _ & _ & _ & _ & NS & _) & (_ & (Tree & Top & Bounds & _) & _) &
Parent & (Node & _) & _)Live Strict End BL Rows T I L N P Run.
assert(BP:w2n p<=cap)by(destruct Parent as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
apply(YgR5 s t tab nodes ord cap ni nl n p ret bits next owns R End BI BL(Bounds n Live)BP).
- intro E;unfold Yfa in Node,E;rewrite Node in E;injection E as Eq;rewrite Eq in Strict;lia.
- destruct Parent as[(-> & _)|(Valid & Cut & _)];[now left|right].
pose proof(proj1(proj1(Tree p Valid)))as Tag;unfold Yfa in Tag;intro E;unfold Yfa in E;rewrite Tag in E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Rows.
- exact T.
- exact(Ydn s tab 40 nodes T(proj1 NS)(proj2 NS)).
- exact I.
- exact L.
- exact N.
- exact P.
- exact Run.
Qed.
End Qdi4.

Module Qdi5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QLC Qah5 QbB6 Q2i.
Import QsR QIC QcpY Q5B QJ1 Q1h.
Import Qdi3 Qdi4 Qmx.
Theorem YiXE {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret owns:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
YjO cap stride ->YjW cap stride ->
w2n idx=cap+1 ->Ys5 s old(n2w size*n2w 8)%w idx owns ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,Ys5 t nodes(n2w size*n2w 8)%w(idx+n2w 1)%w owns /\YFk t tab nodes ord(Yr2 p idx root)(n2w size)count(2*cap)(YkM live idx nl)(Ymu tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Edge Rows Run.
pose proof Stage as(_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YiXo entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> & moved & ord & Layout & (Root & Tree & Leaf & Back & Entries) & Parent & Internal & D8 & D16).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(D:w2n d<w2n((n2w size:word 64)*n2w 8)%w)by(pose proof Stage as(_ & (Tr & _) & _);pose proof(proj1(proj2(Tr n Sub)));lia).
destruct(YiXq entry z tab heap keys old order root size pos nl idx cap stride live tag p n d(ValWord idx) (n2w size*n2w 8)%w owns M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Edge Rows ltac:(intros E;rewrite E in D;lia)Call)as(ns & S & Kept).
assert(NS:ns=moved)by(destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & [_ X] & _);destruct S as[_ Y];rewrite X in Y;now injection Y).
subst ns;exists moved,ord;split.
{ apply(YjdP pre fin tab heap moved ord root size stride pos idx nl n p d(2*cap)live tag(idx+n2w 1)%w owns ret).
- exact(conj Layout(conj(conj Root(conj Tree(conj Leaf(conj Back Entries))))(conj Parent(conj Internal(conj D8 D16))))).
- exact Sub.
- exact D.
- destruct Layout as((_ & _ & Room) & _);change(w2n Yy)with 2952790016 in Room;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- exact Kept.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- exact Tail. }
change(YFk fin tab moved ord(Yr2 p idx root)(n2w size)count(2*cap)(YkM live idx nl)(Ymu tag idx nl d(n2w size*n2w 8)%w)).
apply(YcRO pre fin tab moved ord heap size stride(2*cap)root count idx nl n p d live tag ret Layout Root Tree NZ ltac:(lia)ltac:(intro E;rewrite E in Bound;lia)IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(YjY z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Entries.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- exact Tail.
Qed.
End Qdi5.

Module QcCb.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qds QkN.
Import Qaii QbWa QBA QbV5 Qdi2 Qdi5 QbWb Qmx.
Theorem Yj5l {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap root next n p d live tag value ret owns:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next<=cap ->w2n pos<cap ->2<=cap ->
(forall i,live i ->0<w2n i<w2n next) ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
Ya s(strlit "value")value ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
Ys5 s nodes bits next owns ->owns value ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
Yaj t tab 64(ni+n2w 1)%w /\exists ns,Yaj t tab 40 ns /\Ys5 t ns bits(ni+n2w 1)%w owns.
Proof.
intros ni count bits Lay(Ranges & _ & _ & _ & _ & _ & Root & Tree & Index)Head Bound Pos Min Before Sub Par Strict Hp Lim KB An Ao End M T Bit V N P Rows New Run.
assert(Free:~live next)by(intro H;specialize(Before next H);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i H E;specialize(Before i H);subst i;change(0<0<w2n next)in Before;lia).
assert(LZ:next<>n2w 0)by(intro E;rewrite E in Bound;change(0<0<=cap)in Bound;lia).
split.
{ pose proof(Before n Sub)as BN;assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
assert(Floor:w2n tab+88<=w2n heap)by(destruct Ranges as(Floor & NR & OR);lia).
assert(Header:exists c,Ydj t tab(n2w 0)(ni+n2w 1)%w c stride).
{ destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(YdBs s t tab heap keys nodes order pos size stride cap next n p d(Word value)ret
(conj Lay Head)Hp Floor Lim Min Edge Pos ltac:(lia)BP M T Bit V N P Run)as(ns & ord & _ & Done);eauto.
- destruct(YcnC s t tab keys nodes order pos size stride cap next n p d(Word value)ret
(conj Lay Head)ltac:(lia)Pos ltac:(lia)BP M T Bit V N P Run)as(_ & Done);eauto. }
destruct Header as(c & H);apply H;right;left;reflexivity. }
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7U entry z tab next size stride keys nodes order pos cap(Word value)id M eq_refl eq_refl Head B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(YbsC entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Tag & E1 & Back).
destruct(YaSu entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YMK pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbR8 entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf & E & Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Yghp entry z tab next size stride keys nodes order pos cap value(ValWord next)owns M eq_refl eq_refl Head B Pos Lay ltac:(rewrite <-word_mul_n2w;exact Rows)New Call)as More.
change(Ys5 pre nodes(n2w(size*8))ni owns)in More;rewrite <-word_mul_n2w in More.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- assert(Fits:YjO cap stride /\YjW cap stride).
{ unfold YjO,YjW;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
destruct(YiXE pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret owns
(YP _ _ _ _ Call M)ltac:(destruct Ranges as(_ & NR & _);lia)Layout Stage Pr
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)ltac:(lia)More Tail)as(ns & ord & Done & _ & _ & _ & _ & Node & _).
exists ns;split;[exact Node|exact Done].
- assert(S:Yzb pre tab ni size stride keys nodes order count cap)
by(apply YZS;[exact Layout|lia]).
assert(H:YC0 pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(Code:code pre=Yi)by exact(proj1(YP _ _ _ _ Call M)).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yav;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
pose proof(YgcF pre fin tab keys nodes order count size stride cap ni next n p d ret
(conj Layout Next)ltac:(lia)B(Bounds n Sub)BP Code Tp Dp(YaS _ _ _)Np Pp Tail)as((_ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
exists nodes;split;[exact Ns|].
exact(Ylgq pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret owns S Tr B
ltac:(intro I;specialize(Before ni I);lia)Sub Pr Strict H Code Dp Tp(YaS _ _ _)Np Pp More Tail).
Qed.
End QcCb.

Module QlE.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Import QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y.

Import Parameters.

Import Qaih.

Open Scope N_scope.
Local Opaque evaluate Yi.



Import Qabc Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP.
Import QBA Qaii.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaec QGK QKv Qad1.

Import QcfQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QabT QOt QmM QsO.

Import QfJ.
Import Qdk.
Import Qfp QbV8.
Import QcCb QbWb Qmx.
Definition YgQ {F}(s:state 64 F)tab bits owns:=exists nodes next,
Yaj s tab 40 nodes /\Yaj s tab 64 next /\Ys5 s nodes bits next owns.
Theorem Yk4j {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
Ya s(strlit "value")value ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
Ys5 s nodes bits next owns ->owns value ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
YgQ t tab bits owns.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Rows New Run.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:Ya u(strlit "value")value)by(unfold Ya;rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Post:YgQ fin tab bits owns).
{ assert(Result:Yaj fin tab 64(ni+n2w 1)%w /\exists ns,Yaj fin tab 40 ns /\Ys5 fin ns bits(ni+n2w 1)%w owns).
{ apply(Yj5l u fin tab heap keys nodes order pos size stride cap root next i p d live tag value ret owns);try assumption;try lia.
all:first[change(YdP(Yl u)tab keys nodes order pos size stride cap)|change(YFk(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(YlN(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(Yo(Yl u)heap)|change(Ys5(Yl u)nodes bits next owns)];rewrite Fr;assumption. }
destruct Result as(Next & ns & Slot & Keep);exists ns,(ni+n2w 1)%w;auto. }
change(YgQ(Yl t)tab bits owns);rewrite <-Final;exact Post.
Qed.
End QlE.

Module Qdi6.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU Qhg.

Import QjT Qls.

Import QlW QlX.
Import QaI.

Import Qr4 QeQ Qea.
Import QgP Qs5 QkN.
Import Qmx Q5m Q54 QbmN Qme Qfi QuL Qds QwW Qk9 QwH QY.
Import QHa Q1g QZa Qvx QsR Qgn.
Import Qak Q8E Qbfy Qq8 QKv.
Theorem Yi62 {F}(s t:state 64 F) (nodes order:word 64)cap idx value ret bits next owns:
w2n nodes+(cap+1)*32<=w2n order ->w2n next<=cap+1 ->w2n idx<=cap ->
eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
Ya s(strlit "value")value ->Ys5 s nodes bits next owns ->owns value ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->Ys5 t nodes bits next owns.
Proof.
intros Room Bound Ix Nodes Leaf V Rows New Run.
change(evaluate(Seq(Store Yajy(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s Yajy=Some(ValWord(YbJ nodes idx(n2w 8)))).
{ unfold Yajy;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
destruct(YaR4 s u Yajy(Var Local(strlit "value"))_(Word value)A V Write)as(_ & Written & Old).
change(Ys5 u nodes bits next owns);intros i v I Tag Val;unfold Yfa in *.
destruct(decide(YbJ nodes i(n2w 8)=YbJ nodes idx(n2w 8)))as[Eq|Diff].
- rewrite Eq,Written in Val;injection Val as <-;exact New.
- apply(Rows i v I);unfold Yfa.
+ rewrite <-Old;[exact Tag|]. intro E.
destruct(YagN nodes order cap i idx 24 8 Room ltac:(lia)Ix ltac:(lia)ltac:(lia)E);discriminate.
+ rewrite <-Old by exact Diff;exact Val.
Qed.
End Qdi6.

Module Qdi7.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Import QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y.

Import Parameters.

Import Qaih.

Open Scope N_scope.
Local Opaque evaluate Yi.



Import Qabc Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP.
Import QBA Qaii.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaec QGK QKv Qad1.

Import QcfQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QabT QOt QmM QsO.

Import QfJ.
Import Qdk.
Import Qfp QbV8.
Import QcCb QbWb Qmx.
Import QlE Qdi6.
Theorem Yh7m {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
Ya s(strlit "value")value ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
Ys5 s nodes bits next owns ->owns value ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->YgQ t tab bits owns.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T V Key Len Width Leaf Live Tag A Path Rows NewValue Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Lp:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vp:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(Ycmu pre fin tab keys nodes order pos size stride cap next leaf(Word value)ret(conj Lay Head)ltac:(lia)Tp Lp Vp Up)as(Layout & Header).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Lay as((_ & NR & _) & _ & _ & _ & _ & _ & _ & _ & Os & _).
change(YgQ(Yl t)tab bits owns);rewrite Frame.
exists nodes,next;split;[exact Ns|split;[apply Header;right;left;reflexivity|]].
exact(Yi62 pre fin nodes order cap leaf value ret bits next owns NR ltac:(lia)ltac:(lia)
(Ydn pre tab 40 nodes Tp(proj1 Os)(proj2 Os))Lp Vp Rows NewValue Up).
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
change(YgQ(Yl t)tab bits owns);rewrite Frame.
exact(Yk4j pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path Rows NewValue New).
Qed.
End Qdi7.

Module Qapy.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Import QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y.

Import Parameters.

Import Qaih.

Open Scope N_scope.
Local Opaque evaluate Yi.



Import Qabc Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP.
Import QBA Qaii.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaec QGK QKv Qad1.

Import QcfQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QabT QOt QmM QsO.

Import QfJ.
Import Qdk.
Import Qfp QbV8.
Import QcCb QbWb Qmx.
Import QlE Qdi7.
Theorem Ye6L {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret owns:
YxL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
mapped s ->Ya s(strlit "t")tab ->
Ya s(strlit "value")value ->Ya s(strlit "key")key ->
YkQ size ->Ys5 s nodes(n2w size*n2w 8)%w next owns ->owns value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YgQ t tab(n2w size*n2w 8)%w owns.
Proof.
intros((Lay & Head) & root & live & tag & Routed & Before)Nonzero Room Pos Min Hp Limit Base An Ao BeforeEnd M T V K Width Rows New Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(YgQ last tab(n2w size*n2w 8)%w owns).
apply(Yh7m st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Limit.
- exact Base.
- exact An.
- exact Ao.
- exact BeforeEnd.
- exact Before.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold Ya,st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- change(Ys5(Yl st0)nodes(n2w size*n2w 8)%w next owns);rewrite F0;exact Rows.
- exact New.
- exact End.
Qed.
End Qapy.

Module Qo0.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL QbT.
Import QwW.
Import Q5m Qmx QlE Qapy Qco QaI Qs5.
Lemma Yb5u {F}(s:state 64 F)tab ns next bits owns:
Yaj s tab 40 ns ->Yaj s tab 64 next ->
YgQ s tab bits owns ->Ys5 s ns bits next owns.
Proof.
intros[_ N] [_ H] (other & bound & [_ A] & [_ B] & Rows).
rewrite N in A;rewrite H in B;injection A as <-;injection B as <-;exact Rows.
Qed.

Lemma YdEr {F}(s:state 64 F)tab hp size stride P owns:
YHO s hp tab size stride P ->YgQ s tab(n2w size*n2w 8)%w owns ->
Ywi s tab owns.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & _)Rows;right.
pose proof Ready as(((_ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & Head) & _).
apply(Ye3h s tab ks ns ord size stride(2*half)pos next owns Ready).
rewrite <-word_mul_n2w;apply(Yb5u s tab ns next _ owns Ns);[apply Head;right;left;reflexivity|exact Rows].
Qed.

Theorem YgH3 {F}(s t:state 64 F)tab heap size stride segments key value ret owns:
(YyJ s heap tab size stride segments \/
(YHO s heap tab size stride(Yvl segments tab stride) /\
YgQ s tab(n2w size*n2w 8)%w owns)) ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YkQ size ->owns value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YgQ t tab(n2w size*n2w 8)%w owns.
Proof.
intros[Empty|(Table & Rows)]Hp Limit Base M T K V Width New Run.
- destruct Empty as(ks & ns & ord & half & Lay & Head & Empty & Min & _).
set(cap:=2*half)in *.
destruct(YaGW s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(_ & Layout & Done & _).
pose proof(Ydtz s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as Stored.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists ns,(n2w 2);split;[exact Ns|split;[apply Done;right;left;reflexivity|]].
intros i v I Tag Val;change(0<w2n i<2)in I;assert(E:i=n2w 1)by(apply word_eq_w2n;change(w2n i=1);lia).
subst i;unfold Yfa in Val;rewrite Stored in Val;injection Val as <-;exact New.
- destruct Table as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as(((_ & Floor & _ & _ & _ & _ & _ & _ & Ns & _) & Head) & _).
exact(Ye6L s t tab heap ks ns ord pos size stride(2*half)next value key ret owns
Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Limit ltac:(lia)An Ao End M T V K Width
(Yb5u s tab ns next _ owns Ns(Head 64 next(or_intror(or_introl eq_refl)))Rows)New Run).
Qed.
End Qo0.

Module QXj.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL QbT.
Import Qdp Qco QLZ.
Section UnionLifecycle.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).


Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:YkQ size.
Hypothesis Str:stride=8*lanes.






End UnionLifecycle.
End QXj.

Module Qnd.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL QbT.
Import QwW.
Import Q5m Qapy Qco QaI Qs5.
Import Qo0 QXj QlE Qmx.



Lemma YbRF {F}(s:state 64 F)tab bits(P Q:word 64 ->Prop):
(forall ptr,P ptr ->Q ptr) ->YgQ s tab bits P ->YgQ s tab bits Q.
Proof.
intros Move(ns & next & N & H & Rows);exists ns,next;split;[exact N|split;[exact H|]].
intros i v I Tag Value;apply Move;exact(Rows i v I Tag Value).
Qed.
End Qnd.

Module Qud.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL QbT.
Import QwW.
Import Qco Qf4.
Theorem Yh78 {F}(s t:state 64 F)tab size stride half ret(owns:word 64 ->N ->Prop):
let cap:=2*half in mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->
aligned 3 tab ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w cap) ->
1<=half ->(cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->size<=stride ->
(cap+1)*stride<dimword 64 ->(forall b len,owns b len ->w2n b+len<=w2n tab) ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\exists stop,Yo t stop /\aligned 3 stop /\
w2n tab<=w2n stop /\YyJ t stop tab size stride owns.
Proof.
intros cap M Hp Base Limit A K C Min Fit Str Width Room Before Run.
assert(Cap:2<=cap)by(unfold cap;lia).
assert(Norm:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
destruct(YfGx s t tab size stride cap ret M Hp Base Limit((proj1(aligned_iff 3 tab))A)
K C Cap Fit Str Width Room Run)as(Id & ks & ns & ord & Lay & Head & Empty).
pose proof(YfGB s t tab _ _ ret(proj1 M)Hp Limit K C ltac:(rewrite Norm;exact Fit)Run)as Storage.
rewrite Norm in Storage;destruct Storage as(k & n & o & stop & K0 & N0 & O0 & Ak & An & Ao & Ptr & Al & End).
pose proof Lay as((Low & NR & ORoom) & KF & KN & _ & _ & _ & _ & [_ Ks] & [_ Ns] & _ & [_ Os]).
rewrite Ks in K0;rewrite Ns in N0;rewrite Os in O0;injection K0 as <-;injection N0 as <-;injection O0 as <-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]]].
exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
intros b len O;specialize(Before b len O);unfold Ynz;repeat split;left;lia.
Qed.
End Qud.

Module QkA.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):
YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,Ytq tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor & Nodes & _) & KeyFloor & Keys & _)End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Lemma Ydtt {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:
YyJ s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YyJ t stop tab size stride owns.
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep)Grows Dom Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall off,off<=80 ->Yj t tab off=Yj s tab off).
{ intros off O;unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->Yaj s tab off v ->Yaj t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold Yd5;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
End QkA.

Module QaSX.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import Qdk.
Import Qfu QcD QkX QeQ QpO QhT Qpn Qhg QZ.
Definition Y53 {F}(s:state 64 F)tab keys nodes order cap rows:=
(rows=0 /\ Yd5 s tab /\fresh_layout s tab keys nodes order(n2w 0)32 32 cap(n2w 1)) \/
exists pos next,YxL s tab keys nodes order 32 32 cap pos next /\
1<=w2n pos<=rows /\w2n next=2*w2n pos.
Theorem YgrU {F}(s t:state 64 F)tab keys nodes order cap rows total key value ret:
Y53 s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
YHk tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Y53 t tab keys nodes order cap(rows+1) /\
(forall cell,Y1C tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Capacity Fits Sep Addr M T V K Run;destruct Index as[(-> & Empty & Lay & Head)|(pos & next & Ready & Count & Frontier)].
- destruct(YaGW s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run)as(_ & One).
split;[right;exists(n2w 1),(n2w 2);split;[apply(Yca0 t tab keys nodes order 32 32 cap ltac:(lia)One)|change((1<=1<=0+1) /\2=2*1);lia]|].
exact(Ya3V s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run).
- assert(Width:YkQ 32)by(right;reflexivity).
split;[|exact(Ylvp s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)].
right;destruct(Ylvi s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)as[Same|New].
+ exists pos,next;split;[exact Same|lia].
+ exists(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact New|].
assert(P:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;lia).
assert(N:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;lia).
rewrite P,Yq by lia;lia.
Qed.
End QaSX.

Module QbWc.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Import QfJ QBA Q1D Qki Qbc Qjd.
Theorem YeXc {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:
YxL s tab keys nodes order size stride cap pos next ->
(YanC order cap buf \/ w2n buf+bytes<=w2n tab) ->YdA s t(w2n buf)bytes ->
memaddrs t=memaddrs s ->be t=be s ->
YxL t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay & Head) & root & live & tag & (Index & Part & Prefix) & Before)Above Outside Dom Endian.
pose proof Lay as((Lo & NR & OR) & Low & Room & P & Width & _);unfold YanC in Above.
assert(Frame:forall a,indexed_cell tab nodes order cap a ->memory t a=memory s a).
{ intros a Cell;apply Outside;destruct Cell as[off B|i off BI B|j J].
- rewrite Yq by(pose proof(w2n_lt nodes);lia);lia.
- rewrite(YqO nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia)BI ltac:(rewrite w2n_n2w,N.mod_small;[exact B|change(off<18446744073709551616);lia])).
rewrite w2n_n2w,N.mod_small by(change(off<18446744073709551616);lia);lia.
- rewrite(YMs order j cap OR J);lia. }
assert(New:YFk t tab nodes order root(n2w size)pos cap live tag)by(apply(YjaH s t _ _ _ _ _ _ _ _ _ Index);intros a C;split;[apply Frame;exact C|rewrite Dom;auto]).
split.
- apply(YbRU s t);[|exact(conj Lay Head)];intros off w B _(D & V);split;[rewrite Dom;exact D|unfold Yj;rewrite Frame;[exact V|apply indexed_header;exact B]].
- exists root,live,tag;split;[split;[exact New|]|exact Before].
pose proof Index as(_ & _ & _ & _ & _ & _ & _ & (Tree & _ & Bounds & _) & _);rewrite word_mul_n2w in Tree.
apply(YccZ s t nodes nodes(n2w(size*8))live tag Tree(fun i=>slot_address keys i stride)(fun i=>slot_address keys i stride));try assumption.
+ intros i b V H;unfold YjY;rewrite Frame;[reflexivity|apply indexed_node;[exact(Bounds i V)|destruct b;reflexivity]].
+ intros i q V Leaf Q;pose proof(Bounds i V)as B;pose proof(N.mul_le_mono_r _ _ stride B)as Prod.
assert(SS:size*8<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small in Q by exact SS.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Slot:w2n(slot_address keys i stride)=w2n keys+w2n i*stride)by(unfold slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(slot_address keys i stride)j)=w2n(slot_address keys i stride)+j)by(apply Yzo;pose proof(w2n_lt nodes);nia).
assert(Cell:memory t(byte_align(byte_offset(slot_address keys i stride)j))=memory s(byte_align(byte_offset(slot_address keys i stride)j))).
{ apply Outside;unfold byte_align;rewrite w2n_align;change(w2n(byte_offset(slot_address keys i stride)j)/8*8+8<=w2n buf \/ w2n buf+bytes<=w2n(byte_offset(slot_address keys i stride)j)/8*8);lia. }
unfold Yc6,Yg7,mem_load_byte;rewrite Dom,Endian;fold j;change(byte_offset(slot_address keys i stride)j)with(slot_address keys i stride+n2w j)%w in Cell;rewrite Cell;reflexivity.
Qed.

Theorem YkxA {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:
YxL s tab keys nodes order size stride cap pos next ->
YanC order cap buf ->YdA s t(w2n buf)bytes ->
memaddrs t=memaddrs s ->be t=be s ->
YxL t tab keys nodes order size stride cap pos next.
Proof.
intros Ready Above;apply YeXc;[exact Ready|left;exact Above].
Qed.
End QbWc.

Module Qbaw.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import Qdk.
Import Qfu QcD QkX QeQ QpO QhT Qpn Qhg QZ.
Import Qad QaI Qae QY.
Import Qa0 Qff QaSX QbWc Qbc Q3z QaL Qrn Qee QbY QtR.
Lemma Ybp6 {F}(s t:state 64 F)tab keys nodes order cap rows:
Y53 s tab keys nodes order cap rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->
Y53 t tab keys nodes order cap rows.
Proof.
intros Index Dom Endian Keep;destruct Index as[(Rows & Empty & Lay)|(pos & next & Ready & Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo & R & Hi).
assert(Header:forall off,off<88 ->Yj t tab off=Yj s tab off).
{ intros off O;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold Yd5;rewrite Header by lia;exact Empty|].
apply(YbRU s t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D & V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(YeXc s t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)Ready);
[right;change(0+w2n tab<=w2n tab);lia|intros a[Bad|Good];[change(w2n a+8<=0)in Bad;lia|apply Keep;exact Good]|exact Dom|exact Endian].
Qed.
Lemma YdqD {F}(s t:state 64 F)src len dst st pad out n a:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad Out Len As Ap S P O Hash;pose proof(w2n_lt a)as Limit.
apply(YbmN s t src len dst st pad out n C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash(Yij a(memory s a))).
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YilC {F}(s t:state 64 F)tab keys nodes order cap rows src len dst st pad out n:
Y53 s tab keys nodes order cap rows ->code s=Yi ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
Y53 t tab keys nodes order cap rows.
Proof.
intros Index C St Pad Out Len As Ap S P O Hash;destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & B & _).
apply(Ybp6 s t tab keys nodes order cap rows Index D B);intros a Above.
exact(YdqD s t src len dst st pad out n a C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash).
Qed.
End Qbaw.

Module QaXG.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Definition row_loop:=While(fst YFf)(snd YFf).
Definition counted_database_work n:=YI row_loop+(YI row_loop+row_work)*N.min n(Yj2 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:
mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->
source_work YI row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-Yuf w2n st(strlit "i")).
assert(P:k<=YI row_loop+(YI row_loop+row_work)*rank s).
{ refine(YnI YI _ _(fun st j=>mapped st /\Ya st(strlit "n")total /\j=rank st)row_work
_ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map & Size & ->)Test NZ Fuel Run Ok;split;[intros h;apply(YfL9(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i & top & Ix & Top & Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as <-.
pose proof(YhS(strlit "n")(snd YFf)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhS(strlit "i")(snd YFf)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(YvB _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yq by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YP _ _ _ _ Run Map)|];split;[exact Same|rewrite(YvB _ _ _ _ Step);reflexivity]. }
pose proof(@YfL8 F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yj2 16))as[(_ & ->)|(_ & ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QaXG.

Module QcCc.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import Qdk.
Import Qfu QcD QkX QeQ QpO QhT Qpn Qhg QZ.
Import Qad QaI Qae QY.
Import Qa0 Qff QaSX QbWc Qbc Q3z QaL Qrn Qee QbY QtR.
Import Qbaw Qav QaoU.
Theorem YilI {F}(s t:state 64 F)tab keys nodes order cap rows total key value tab_exp key_exp val_exp:
Y53 s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
YHk tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->
eval s tab_exp=Some(ValWord tab) ->eval s key_exp=Some(ValWord key) ->eval s val_exp=Some(Val value) ->
evaluate(discard "htab_set"[tab_exp;key_exp;val_exp],s)=(None,t) ->
Y53 t tab keys nodes order cap(rows+1) /\
(forall cell,Y1C tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Room Cap Sep Fit M T K V E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & p & ls & rt & rv & z & Args & Look & Call & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as P L R;subst p ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(LocalT:Ya entry(strlit "t")tab)by reflexivity.
assert(LocalV:FLOOKUP(locals entry)(strlit "value")=Some(Val value))by reflexivity.
assert(LocalK:Ya entry(strlit "key")key)by reflexivity.
destruct(YgrU entry z tab keys nodes order cap rows total key value rv
ltac:(apply(Ybp6 s entry tab keys nodes order cap rows Index);reflexivity)Row Room Cap Sep Fit M LocalT LocalV LocalK Call)
as(New & Frame).
split;[apply(Ybp6 z _ tab keys nodes order cap(rows+1)New);reflexivity|exact Frame].
Qed.
End QcCc.

Module QcTB.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import Qdk.
Import Qfu QcD QkX QeQ QpO QhT Qpn Qhg QZ.
Import Qad QaI Qae QY.
Import Qa0 Qff QaSX QbWc Qbc Q3z QaL Qrn Qee QbY QtR.
Import Qbaw Qav QaoU.
Import QcCc QaTB Qg1 QaY Qah Qa2 QcJ QU Qbd.
Import QbN.
Definition YcNq:=indexed_address(strlit "slice_arr")(strlit "i")16.
Definition db_src:=panLang.Load One YcNq.
Definition db_len:=panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]):exp 64.
Definition db_key:=Var Global(strlit "mpt_hash_scratch"):exp 64.
Definition YdqJ:=discard "keccak256"[db_src;db_len;db_key].
Definition db_set:=discard "htab_set"[Var Local(strlit "t");db_key;YcNq].
Definition YilN:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Example db_row_shape:snd YFf=Seq YdqJ(Seq db_set YilN).
Proof. reflexivity. Qed.
Theorem Yh7z {F}(s t:state 64 F)tab keys nodes order cap rows total base st pad out:
Y53 s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->Ya s(strlit "i")(n2w rows) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->
evaluate(snd YFf,s)=(None,t) ->
Y53 t tab keys nodes order cap(rows+1) /\
(forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a).
Proof.
intros Index Row Room Cap M T Base I St Pad Out As Ap S P O E;rewrite db_row_shape in E.
destruct(Ya3 _ _ _ _ E)as(mid & Hash & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Hset & Inc).
destruct(YbI _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & rt & v & w & Args & _ & _ & _ & Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args];destruct(eval s db_len)as[len|]eqn:L;[|discriminate Args].
destruct(Yhm _ _ _ L)as(n & ->).
pose proof(YilC s mid tab keys nodes order cap rows db_src db_len db_key st pad out n Index(proj1 M)St Pad Out L As Ap S P ltac:(lia)Hash)as Im.
pose proof(f_equal(@locals 64 F)Eq)as Loc;change(locals mid=locals s)in Loc.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(YbD(strlit "mpt_hash_scratch")_(Ybw(strlit "mpt_hash_scratch")6)YdqJ eq_refl s mid _(proj1 M)Hash);exact Out. }
pose proof(w2n_lt tab)as Limit;destruct(YilI mid z tab keys nodes order cap rows total out
(panSem.Word(Ygh base(n2w rows)16)) (Var Local(strlit "t"))db_key YcNq Im Row Room Cap
ltac:(right;lia)ltac:(lia) (YP _ _ _ _ Hash M)
ltac:(cbn[eval];rewrite Loc;exact T)Key
ltac:(apply Yud;unfold Ya;rewrite Loc;assumption)Hset)as(New & Outside).
destruct(YcU _ _ _ _ Inc)as(value & _ & ->).
split;[apply(Ybp6 z _ tab keys nodes order cap(rows+1)New);reflexivity|].
intros a S0 P0 O0 Before;change(memory z a=memory s a);rewrite(Outside a(or_introl Before)).
exact(YdqD s mid db_src db_len db_key st pad out n a(proj1 M)St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End QcTB.

Module Qbjl.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import Qdk.
Import Qfu QcD QkX QeQ QpO QhT Qpn Qhg QZ.
Import Qad QaI Qae QY.
Import Qa0 Qff QaSX QbWc Qbc Q3z QaL Qrn Qee QbY QtR.
Import Qbaw Qav QaoU.
Import QcCc QaTB Qg1 QaY Qah Qa2 QcJ QU Qbd.
Import QbN.
Import QnN QcTB QaXG Qd3 Qdz Qdf Qvy.
Theorem YilG {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a:
mapped s ->Y53 s tab keys nodes order cap 0 ->
Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")total ->
Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
aligned 3 st -> aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n tab ->2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(row_loop,s)=(None,t) ->memory t a=memory s a /\ Y53 t tab keys nodes order cap(w2n total).
Proof.
intros Map Index Zero Count Tab Base St Pad Out Ast Apad S P O Before Room Cap Run.
set(Inv:=fun(z:state 64 F)i=>mapped z /\ Y53 z tab keys nodes order cap i /\
Ya z(strlit "i")(n2w i) /\ Ya z(strlit "n")total /\ Ya z(strlit "t")tab /\ Ya z(strlit "slice_arr")base /\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ memory z a=memory s a).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|reflexivity|apply conj];assumption || reflexivity).
assert(Loop:forall z u i,Inv z i ->i<=w2n total ->evaluate(row_loop,z)=(None,u) ->
memory u a=memory s a /\ Y53 u tab keys nodes order cap(w2n total)).
{ intros z;remember(clock z)as fuel;revert z Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z -> u i(M & Idx & Ix & Nn & T & B & Ks & Kp & Ko & Mem)Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst YFf))as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Fuel in E;[discriminate|apply N.eqb_neq in Fuel].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YFf,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(YfQ(snd YFf)eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n total).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Eq;subst v;discriminate On))as(j & n & J & Nw & H).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in Nw.
rewrite Ix in J;rewrite Nn in Nw;injection J as <-;injection Nw as <-;rewrite w2n_n2w,N.mod_small in H by(pose proof(w2n_lt total);lia);exact H. }
destruct(Yh7z(dec_clock z)mid tab keys nodes order cap i(w2n total)base st pad out Idx Lt Room Cap M T B Ix Ks Kp Ko Ast Apad ltac:(lia)ltac:(lia)ltac:(lia)R)as(New & Earlier).
pose proof(evaluate_clock _ _ _ _ R)as C;change(clock mid<=clock z-1)in C.
apply(IH(clock mid)ltac:(lia)mid eq_refl u(i+1));[|lia|exact E].
unfold Inv;refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(_)))))))))).
+ exact(YP _ _ _ _ R M).
+ exact New.
+ pose proof(YhS(strlit "i") (snd YFf)1 eq_refl(dec_clock z)_ Ix)as A;rewrite R,word_add_n2w in A;exact A.
+ pose proof(YhS(strlit "n") (snd YFf)0 eq_refl(dec_clock z)_ Nn)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+ pose proof(YhS(strlit "t") (snd YFf)0 eq_refl(dec_clock z)_ T)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+ pose proof(YhS(strlit "slice_arr") (snd YFf)0 eq_refl(dec_clock z)_ B)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+ rewrite(YbD _ _(Ybw(strlit "keccak_st")6) (snd YFf)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ks.
+ rewrite(YbD _ _(Ybw(strlit "keccak_pad")6) (snd YFf)eq_refl(dec_clock z)mid None(proj1 M)R);exact Kp.
+ rewrite(YbD _ _(Ybw(strlit "mpt_hash_scratch")6) (snd YFf)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ko.
+ rewrite(Earlier a S P O Before);exact Mem.
- injection E as <-;split;[exact Mem|].
assert(Not:i=w2n total).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(YMW z(Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x & y & X & Y & Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as <-;injection Y as <-;rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt total);lia);lia. }
subst i;exact Idx. }
exact(Loop s t 0 Start ltac:(lia)Run).
Qed.
End Qbjl.

Module QacU.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import QaU0 Qc7 QboB Qfe.

Import Qfw Qat Qae QgV Qad QabU Qbd.
Lemma Ya16 {F} vs pc ls rt(s t:state 64 F)ret:
lookup_code Yi(strlit "alloc")vs=Some(pc,(ls,rt)) ->code s=Yi ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros L C Run;pose proof L as Shape;unfold lookup_code in Shape;rewrite Yet in Shape.
destruct(_ && _)%bool eqn:B in Shape;[|discriminate];apply Bool.andb_true_iff in B as[_ OK];apply bool_decide_spec in OK.
inversion OK as[|? arg ? rest Eq Nil];subst;inversion Nil;subst;destruct arg as[[bytes]| |];try discriminate Eq.
injection Shape as <- <- <-;lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdK st t bytes ret C eq_refl Run)as(p & _ & _ & _ & _ & Mem & _);exact Mem end.
Qed.
Definition Ya4O {F}(p:prog 64):=forall(s t:state 64 F)tab ret,
mapped s ->Ya s(strlit "t")tab ->w2n tab+88<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Lemma YkdX {F} e:@Ya4O F(panLang.Return e).
Proof.
intros s t tab ret M T Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate];destruct(_ <=? _)in E;[injection E as _ <-;reflexivity|discriminate].
Qed.
Lemma YkdO {F} k sh e q:k<>strlit "t" ->@Ya4O F q ->@Ya4O F(Dec k sh e q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & z & _ & Body & ->).
exact(IH(set_var k v s)z tab ret M(Yav _ _ _ _ _ Ne T)Fit Body).
Qed.
Lemma Ykdo {F} k sh args q:k<>strlit "t" ->@Ya4O F q ->@Ya4O F(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L;pose proof(Ya16 _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "t")tab)by(apply Yav;[exact Ne|exact T]).
intros cell Low;change(memory last cell=memory s cell);rewrite(IH bound last tab ret(YP _ _ _ _ Call M)Tb Fit Body cell Low);change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Lemma prefix_store {F} e off q:off<88 ->@Ya4O F q ->
@Ya4O F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab ret M T Fit Run cell Low;destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(Ybi _ _ _ _ Put)as(Lu & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
rewrite(IH u t tab ret(YP _ _ _ _ Put M)Tu Fit Tail cell Low).
eapply(Ysh s u _ _(tab+n2w off)%w(w2n tab)M(Ybc _ _ _ _ T));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma prefix_read {F} a q:falls_through a=true ->Ylk no_reads a=true ->QaP.framed(strlit "t")a=true ->
@Ya4O F q ->@Ya4O F(Seq a q).
Proof.
intros Flow Read Frame IH s t tab ret M T Fit E;destruct(YaB _ _ _ _ _ Flow E)as(u & A & B).
pose proof(Yf6 _(@YgZ F)_ Read _ _ _(proj1 M)A)as MG.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(QaP.Ybl _ _ Frame _ _ _ A Logic.I);exact T).
intros cell Low;rewrite(IH u t tab ret(YP _ _ _ _ A M)Tu Fit B cell Low),(f_equal fst MG:memory u=memory s);reflexivity.
Qed.
Lemma YhZQ {F}:@Ya4O F constructor_tail.
Proof.
unfold constructor_tail,Yh;cbn[guestFn_htab_new body].
repeat first[apply YkdX|apply YkdO;[discriminate|]|apply Ykdo;[discriminate|]|
lazymatch goal with |- Ya4O(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(prefix_store e off q);[vm_compute;reflexivity|]end|
apply prefix_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem Yafw {F}(s t:state 64 F)tab ret:
mapped s ->Yo s tab ->w2n tab<=w2n Yy ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Hp Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & Args & Look & Call & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st mid(n2w 88)val(proj1 M)eq_refl Call)as(p & Ptr & Room & Lim & -> & Mem & G)end.
change(Yo s p)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n tab+88<=w2n(Yaa tab(n2w 88)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
intros cell Low;change(memory last cell=memory s cell);rewrite(YhZQ bound last tab ret(YP _ _ _ _ Call M) (YaS _ _ _)ltac:(pose proof(w2n_lt(Yaa tab(n2w 88)));lia)Body cell Low).
change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End QacU.

Module QyO.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad Qae QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Definition YdhK {F}(p:prog 64):=forall(s t:state 64 F)a,
mapped s ->YaG(w2n a+8)(globals s) ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma YcHm {F} kind key f args:(f=strlit "htab_new" \/f=strlit "alloc") ->
@YdhK F(Call(Some(Some(kind,key),None))f args).
Proof.
intros Fn s t a M(hp & Hp & Low & Hi)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
assert(Mem:memory z a=memory s a).
{ rewrite(proj1 M)in L;destruct Fn as[-> | ->].
- assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[|discriminate L]. injection L as P _ _;subst pc.
exact(Yafw(set_locals ls(dec_clock s))z hp _ M Hp Hi Run a Low).
- rewrite(Ya16 vs pc ls rt(dec_clock s)z _ L(proj1 M)Run);reflexivity. }
destruct kind;exact Mem.
Qed.
Lemma Yfrs {F} key e:@YdhK F(Assign Global key e).
Proof.
intros s t a M Hp Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e);[|discriminate Run].
destruct(is_valid_value _ _ _ _);[injection Run as <-;reflexivity|discriminate Run].
Qed.
End QyO.

Module Qgt.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qad Qae QaS Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO Qah.
Definition YQr(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "trap_with")||bool_decide(f=strlit "htab_new").
Definition YUA key w:exp 64:=Op Add[Var Global key;panLang.Const w].
Definition Yes0 {F}(key:varname)(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64),
mapped s ->YaG(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n Yy ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma YiJw {F} key p:@YdhK F p ->@Yes0 F key p.
Proof. intros P s t a ptr M F0 K Lo Hi Run;exact(P s t a M F0 Run). Qed.
Lemma YbYX {F} key w e:w2n w<128 ->@Yes0 F key(Store(YUA key w)e).
Proof.
intros Small s t a ptr M H K Low High E.
apply(Ysh s t(YUA key w)e(ptr+w)%w(w2n ptr)M).
- unfold YUA;cbn[eval extra.OPT_MMAP];rewrite K;change(Some(ValWord(ptr+(w+n2w 0))%w)=Some(ValWord(ptr+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite <- (n2w_w2n w)at 1;rewrite Yq;[lia|change(w2n Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia].
- exact E.
- lia.
Qed.
Definition Ybrz {F} key(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64)ret,
mapped s ->YaG(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YiJV {F} key e:@Ybrz F key(panLang.Return e).
Proof. intros s t a ptr ret M H K L B E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma Yetb {F} key head tail:falls_through head=true ->arena_check Ybz0 head=true ->
List.forallb(entry_ok key YQr)(functions guestAst)=true ->keeps_key key YQr head=true ->@Yes0 F key head ->
@Ybrz F key tail ->@Ybrz F key(Seq head tail).
Proof.
intros Fall Check Closed Key Head Tail s t a ptr ret M Floor K L Hi E.
destruct(YaB head tail s t ret Fall E)as(u & H & T).
rewrite(Tail u t a ptr ret(YP _ _ _ _ H M) (YabM s u head _ _ Check M Floor H(or_introl eq_refl))
ltac:(rewrite(Yao key _ Closed(head,s) (proj1 M)Key _ _ H);exact K)L Hi T).
exact(Head s u a ptr M Floor K L Hi H).
Qed.
Fixpoint after_global_alloc key(p:prog 64):option(prog 64):=match p with
|Seq a b=>match a with Call(Some(Some(Global,k),None))f _=>if bool_decide(k=key /\f=strlit "alloc")then Some b else after_global_alloc key b
|_=>after_global_alloc key b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>after_global_alloc key b|_=>None end.
Definition YAa:=match after_global_alloc(strlit "bs")(Yh guestFn_state_init)with Some p=>p|_=>panLang.Skip end.
Example block_state_unchanged_by_tables:List.forallb(entry_ok(strlit "bs")YQr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdjY {F}:@Ybrz F(strlit "bs")YAa.
Proof.
unfold YAa,after_global_alloc,Yh;cbn[guestFn_state_init body].
repeat first[apply YiJV|apply Yetb;[reflexivity|vm_compute;reflexivity|exact block_state_unchanged_by_tables|vm_compute;reflexivity|
first[apply YbYX;vm_compute;reflexivity|apply YiJw;first[apply Yfrs|apply YcHm;first[left;reflexivity|right;reflexivity]]]|]].
Qed.
End Qgt.

Module QbI.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8 Qgt.
Definition YzC(_:word 64)(_:N):Prop:=False.
Definition YaSd size stride half:=
let cap:=2*half in bool_decide(1<=half /\(cap+1)*32<dimword 64 /\table_stride(n2w size)=n2w stride /\
size<=stride /\(cap+1)*stride<dimword 64).
Definition YGh size half:list(exp 64):=[panLang.Const(n2w size);panLang.Const(n2w(2*half))].
Definition YaCg size half:prog 64:=panLang.Call(Some(Some(Local,strlit "t"),None))(strlit "htab_new")(YGh size half).
Definition Yyf {F}(s:state 64 F)tab stop size stride:=
Yo s stop /\aligned 3 stop /\ w2n tab+88<=w2n stop<=w2n Yy /\
YyJ s stop tab size stride YzC.

Theorem Y4k {F}(s t:state 64 F)tab size stride half ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->
YaSd size stride half=true ->Ya s(strlit "key_len")(n2w size) ->
Ya s(strlit "cap")(n2w(2*half)) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\exists stop,Yyf t tab stop size stride.
Proof.
intros M Hp Base Limit Al Ok K C Run;apply bool_decide_spec in Ok as(Min & Fit & Str & W & Size).
destruct(Yh78 s t tab size stride half ret YzC M Hp Base Limit Al K C Min Fit Str W Size
ltac:(intros b len X;contradiction)Run)as(Id & stop & Ptr & A & Grow & Empty).
pose proof Empty as(ks & ns & ord & h & ((Floor & NR & _) & _) & _ & _ & _ & _ & _ & _ & End & _).
assert(Credit:YaG(w2n tab)(globals t)).
{ apply(YabM s t(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M);[exists tab;split;[exact Hp|lia]|exact Run|right;exists ret;reflexivity]. }
destruct Credit as(q & P & Low & Fits);rewrite Ptr in P;injection P as <-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact A|split;[lia|exact Empty]]]].
Qed.

Lemma Yc4G {F}(s t:state 64 F)tab size stride half:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->
YaSd size stride half=true ->evaluate(YaCg size half,s)=(None,t) ->
Ya t(strlit "t")tab /\(exists stop,Yyf t tab stop size stride) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M Hp Low Hi Al Ok Run;destruct(YcW s t(Some(strlit "t"))_ _ Run)as(p & ls & sh & ret & fin & (vs & A & Lookup & Tick) & E & Frame & Loc).
cbn[YGh extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st)in E end.
destruct(Y4k en fin tab size stride half ret M Hp Low Hi Al Ok eq_refl eq_refl E)as(-> & stop & New).
split;[unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exists stop;change(Yyf(Yl t)tab stop size stride);rewrite Frame;exact New.
- intros a Fits;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Ybfa en fin tab _ a M Hp Hi Fits E).
Qed.
End QbI.

Module QaO.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8 Qgt.
Import QbI QY QaI.
Lemma YMd {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:
YyJ s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->YyJ t stop tab size stride owns.
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep)Grows Dom Cell.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->Yaj s tab off v ->Yaj t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold Yd5;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.

Record record_table:= {
record_offset:N;record_key_size:N;record_stride:N;record_half:N
}.
Definition YbIA record row :=
panLang.Store(YUA record(n2w(record_offset row))) (Var Local(strlit "t")).
Definition YzJ {F}(s:state 64 F)(record tab endp:word 64)(row:record_table) :=
Yaj s record(record_offset row)tab /\w2n tab+88<=w2n endp /\
YyJ s endp tab(record_key_size row)(record_stride row)YzC.
Lemma Yd1n {F}(s t:state 64 F)record name tab endp width row:
FLOOKUP(globals s)name=Some(ValWord record) ->Ya s(strlit "t")tab ->
record_offset row+8<=width ->w2n record+width<=w2n tab ->Yyf s tab endp(record_key_size row)(record_stride row) ->
evaluate(YbIA name row,s)=(None,t) ->
YzJ t record tab endp row /\globals t=globals s /\locals t=locals s /\
forall a,a<>(record+n2w(record_offset row))%w ->memory t a=memory s a.
Proof.
intros Rec T Off Base(Hp & Al & Bounds & Layout)Run.
assert(Addr:eval s(YUA name(n2w(record_offset row)))=Some(ValWord(record+n2w(record_offset row))%w)).
{ unfold YUA;cbn[eval extra.OPT_MMAP];rewrite Rec;change(Some(ValWord(record+(n2w(record_offset row)+n2w 0))%w)=Some(ValWord(record+n2w(record_offset row))%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YaR4 s t _(Var Local(strlit "t"))_(Word tab)Addr T Run)as(D & Cell & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(UG:locals t=locals s /\globals t=globals s)by(exact(Ybi _ _ _ _ Run)).
split;[split;[split;[rewrite Dom;exact D|exact Cell]|split;[lia|]]|tauto].
apply(YMd s t endp endp tab _ _ _ Layout ltac:(lia)Dom).
intros k K;unfold Yj;apply Other;intro E;apply(f_equal w2n)in E.
rewrite !Yq in E by(pose proof(w2n_lt endp);lia);lia.
Qed.
End QaO.

Module QdR.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8 Qgt.
Import QbI QY QaI.
Import QaO.
Fixpoint records_in_order {F}(s:state 64 F)(base lo hi:word 64)(rows:list record_table):Prop:=
match rows with
|[]=>w2n lo<=w2n hi
|r::more=>exists tab stop,w2n lo<=w2n tab /\YzJ s base tab stop r /\
w2n stop<=w2n hi /\records_in_order s base stop hi more
end.
Definition YjYQ(base a:word 64)(rows:list record_table):=
forall r,List.In r rows ->a<>(base+n2w(record_offset r))%w.
Definition Yc4K {F}(s t:state 64 F)(base initial last:word 64)rows :=
Yo t last /\aligned 3 last /\w2n initial<=w2n last<=w2n Yy /\
records_in_order t base initial last rows /\
forall a,w2n a+8<=w2n initial ->YjYQ base a rows ->memory t a=memory s a.

Lemma YgF7 {F}(s u t:state 64 F)base tab stop last width row rows:
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
w2n base+width<=w2n tab ->YzJ u base tab stop row ->
memaddrs t=memaddrs u ->
(forall a,w2n a+8<=w2n tab ->a<>(base+n2w(record_offset row))%w ->memory u a=memory s a) ->
Yc4K u t base stop last rows ->Yc4K s t base tab last(row::rows).
Proof.
intros Size Fresh Before(Slot & Range & Layout)Dom Prefix(Hp & Al & End & Built & Frame).
pose proof(Size row(or_introl eq_refl))as Off.
pose proof(w2n_lt tab)as Fit.
assert(Field:memory t(base+n2w(record_offset row))%w=memory u(base+n2w(record_offset row))%w).
{ apply Frame;[rewrite Yq by lia;lia|].
intros r Member E;specialize(Fresh r Member);specialize(Size r(or_intror Member));apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
assert(Head:forall k,k<=80 ->Yj t tab k=Yj u tab k).
{ intros k K;unfold Yj;apply Frame;[rewrite Yq by(pose proof(w2n_lt stop);lia);lia|].
intros r Member E;specialize(Size r(or_intror Member));apply(f_equal w2n)in E;
rewrite !Yq in E by(pose proof(w2n_lt stop);lia);lia. }
split;[exact Hp|split;[exact Al|split;[lia|split]]].
- exists tab,stop;split;[lia|split;[|split;[lia|exact Built]]].
split;[destruct Slot as(D & C);split;[rewrite Dom;exact D|unfold Yj;rewrite Field;exact C]|split;[exact Range|]].
exact(YMd u t stop stop tab _ _ _ Layout ltac:(lia)Dom Head).
- intros a Low Apart;rewrite Frame;[apply Prefix;[exact Low|apply(Apart row);now left]|lia|intros r I;apply(Apart r);now right].
Qed.
End QdR.

Module Qsj.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8.
Import QbI QY QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Definition YasW name row tail:prog 64:=
Seq(YaCg(record_key_size row)(record_half row))(Seq(YbIA name row)tail).
Definition YaQU {F}(name:varname)width rows(p:prog 64):=
forall(s t:state 64 F)(base hp:word 64)ret,
mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists stop,Yc4K s t base hp stop rows.
Definition YcUF n:=n=strlit "ts" \/n=strlit "bs".
Lemma YdQl n:YcUF n ->
forallb(entry_ok n YQr)(functions guestAst)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Lemma YgJb {F} name width rows(row:record_table)tail:
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@YaQU F name width rows tail ->
forall(s t:state 64 F)base tab hp ret,
mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Ya s(strlit "t")tab ->
sourceBase<=w2n tab ->w2n base+width<=w2n tab ->Yyf s tab hp(record_key_size row)(record_stride row) ->
evaluate(Seq(YbIA name row)tail,s)=(Some(panSem.Return ret),t) ->
exists stop,Yc4K s t base tab stop(row::rows).
Proof.
intros Width Dist IH s t base tab hp ret M G T Low Room Created E.
destruct(YcM _ _ _ _ _ _ E)as(u & Write & Tail).
destruct(Yd1n s u base name tab hp width row G T(Width row(or_introl eq_refl))Room Created Write)
as(Stored & Globals & Loc & Other).
destruct Created as(Ptr & Al & End & _).
destruct(IH u t base hp ret(YP _ _ _ _ Write M)ltac:(rewrite Globals;exact G)
ltac:(unfold Yo in *;rewrite Globals;exact Ptr)Al ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(stop & Post).
exists stop;exact(YgF7 s u t base tab hp stop width row rows Width Dist Room Stored
(proj1(evaluate_invariants _ _ _ _ Tail)) (fun a _ X=>Other a X)Post).
Qed.
Lemma YgO2 {F} name width rows(row:record_table)tail:
YcUF name ->YaSd(record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@YaQU F name width rows tail ->@YaQU F name width(row::rows)(YasW name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
unfold YasW in Run.
destruct(YaB(YaCg(record_key_size row)(record_half row))_ _ _ _ eq_refl Run)as(mid & New & Tail).
destruct(Yc4G s mid hp _ _ _ M Ptr Low Limit Al Ok New)as(T & (endp & Created) & Old).
assert(Gmid:FLOOKUP(globals mid)name=Some(ValWord base)).
{ rewrite(Yao name YQr(YdQl name Name)
(YaCg(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ New);exact G. }
destruct(YgJb name width rows row tail Width Dist IH mid t base hp endp ret
(YP _ _ _ _ New M)Gmid T Low Room Created Tail)as(stop & H & A & E & Tables & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact Tables|]]]].
intros a B X;rewrite Frame by assumption;exact(Old a B).
Qed.
End Qsj.

Module Qcq.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8.
Import QbI QY QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj.
Definition YeXS name row tail:prog 64:=DecCall(strlit "t")One(strlit "htab_new")(YGh(record_key_size row)(record_half row))(Seq(YbIA name row)tail).

Lemma YbNz {F}(s t:state 64 F)base lo hi rows:
Yl s=Yl t ->records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Eq;revert lo;induction rows as[|r rs IH];intros lo H;[exact H|].
destruct H as(tab & stop & Begin & Stored & Bound & Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact Bound|exact(IH stop Tail)]]].
change(YzJ(Yl t)base tab stop r);rewrite <-Eq;exact Stored.
Qed.
Lemma YkzL {F} name width rows(row:record_table)tail:
YcUF name ->YaSd(record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@YaQU F name width rows tail ->@YaQU F name width(row::rows)(YeXS name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & mid & fin & A & L & New & Tail & ->).
cbn[YGh extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Y4k en mid hp _ _ _ value M Ptr Low Limit Al Ok eq_refl eq_refl New)as(-> & endp & Created).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in Tail end.
assert(Binding:FLOOKUP(globals pre)name=Some(ValWord base)).
{ change(FLOOKUP(globals mid)name=Some(ValWord base));rewrite(Yao name YQr
(YdQl name Name)(Yh guestFn_htab_new,en)(proj1 M)ltac:(vm_compute;reflexivity)_ _ New);exact G. }
destruct(YgJb name width rows row tail Width Dist IH pre fin base hp endp ret
(YP _ _ _ _ New M)Binding(YaS _ _ _)Low Room Created Tail)as(stop & H & A & E & Tables & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact(YbNz fin(YcP s fin(strlit "t"))base hp stop _ eq_refl Tables)|]]]].
intros a B X;change(memory fin a=memory s a);rewrite Frame by assumption;exact(Ybfa en mid hp _ a M Ptr Limit B New).
Qed.
Fixpoint plan_fields_ok width(rows:list record_table):bool:=match rows with
|[]=>true
|r::rs=>YaSd(record_key_size r)(record_stride r)(record_half r) &&
(record_offset r+8<=?width) && forallb(fun k=>negb(record_offset k=?record_offset r))rs &&
plan_fields_ok width rs end.
Lemma Yif width rows:plan_fields_ok width rows=true ->forall r,List.In r rows ->record_offset r+8<=width.
Proof.
induction rows as[|h tl IH];intros Check r In;[contradiction|];cbn[plan_fields_ok]in Check;
repeat rewrite andb_true_iff in Check;destruct Check as(((_ & B) & _) & C).
destruct In as[<-|In];[now apply N.leb_le|exact(IH C r In)].
Qed.
Lemma YeRH width row rows:plan_fields_ok width(row::rows)=true ->
YaSd(record_key_size row)(record_stride row)(record_half row)=true /\
(forall r,List.In r(row::rows) ->record_offset r+8<=width) /\
(forall r,List.In r rows ->record_offset r<>record_offset row) /\plan_fields_ok width rows=true.
Proof.
intros C;pose proof(Yif width _ C)as Bound;cbn[plan_fields_ok]in C;repeat rewrite andb_true_iff in C.
destruct C as(((Ok & _) & Different) & Good);split;[exact Ok|split;[exact Bound|split;[|exact Good]]].
rewrite forallb_forall in Different;intros r In;specialize(Different r In);apply negb_true_iff,N.eqb_neq in Different;exact Different.
Qed.
Theorem Yh0j {F} name width rows tail:
YcUF name ->plan_fields_ok width rows=true ->@YaQU F name width[]tail ->
@YaQU F name width rows(fold_right(YasW name)tail rows).
Proof.
intros Name;induction rows as[|r rs IH];intros Check End;[exact End|].
destruct(YeRH width r rs Check)as(Ok & B & D & More).
apply(YgO2 name width rs r _ Name Ok B D);exact(IH More End).
Qed.
End Qcq.

Module QBI.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8.
Import QbI QY QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj.
Import Qcq.
Theorem YeXZ {F} name width rows tail(s t:state 64 F)base hp ret:
YcUF name ->plan_fields_ok width rows=true ->mapped s ->
FLOOKUP(globals s)name=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(fold_right(YasW name)tail rows,s)=(Some(panSem.Return ret),t) ->
exists mid stop,Yc4K s mid base hp stop rows /\mapped mid /\memaddrs mid=memaddrs s /\
FLOOKUP(globals mid)name=Some(ValWord base) /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
intros Name;revert s hp;induction rows as[|row rows IH];intros s hp Good M G Ptr Al Low Room Limit Run.
- exists s,hp;split;[split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]]|auto].
- destruct(YeRH _ _ _ Good)as(Ok & Width & Fresh & Checked).
change(evaluate(YasW name row(fold_right(YasW name)tail rows),s)=(Some(panSem.Return ret),t))in Run.
unfold YasW in Run;destruct(YaB(YaCg _ _)_ _ _ _ eq_refl Run)as(after & C & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(u & Write & More).
destruct(Yc4G s after hp _ _ _ M Ptr Low Limit Al Ok C)as(T & (hi & Created) & Old).
assert(Ga:FLOOKUP(globals after)name=Some(ValWord base)).
{ rewrite(Yao name YQr(YdQl name Name)
(YaCg(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ C);exact G. }
destruct(Yd1n after u base name hp hi width row Ga T(Width row(or_introl eq_refl))Room Created Write)
as(Stored & Globals & Loc & Other).
destruct Created as(H & Align & Limit2 & _).
destruct(IH u hi Checked(YP _ _ _ _ Write(YP _ _ _ _ C M))
ltac:(rewrite Globals;exact Ga)ltac:(unfold Yo in *;rewrite Globals;exact H)
Align ltac:(lia)ltac:(lia)ltac:(lia)More)as(mid & stop & Post & Mm & Dom & Gm & Tail).
exists mid,stop;split.
+ apply(YgF7 s u mid base hp hi stop width row rows Width Fresh Room Stored Dom);[|exact Post].
intros a B X;rewrite Other by exact X;exact(Old a B).
+ split;[exact Mm|split;[rewrite Dom,(proj1(evaluate_invariants _ _ _ _ Write)),(proj1(evaluate_invariants _ _ _ _ C));reflexivity|auto]].
Qed.
End QBI.

Module Qbb.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs QtH QkA Qq8.
Import QbI QY QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qlm Qhp QcE Qsj Qcq QBI QhU QbP.
Definition block_rows:list record_table:=[
Build_record_table 8 20 24 128;Build_record_table 16 20 24 128;Build_record_table 24 52 56 128;
Build_record_table 32 20 24 32;Build_record_table 40 52 56 32;Build_record_table 48 32 32 32].
Definition YaC:=Build_record_table 72 20 24 128.
Definition Ye6F off:prog 64:=panLang.Store(YUA(strlit "bs")(n2w off))(panLang.Const(n2w 0)).
Definition YbB7 key e:prog 64:=panLang.Call(Some(Some(Global,strlit key),None))(strlit "alloc")[e].
Definition journal_tail:prog 64:=
Seq(YbB7 "sk_buf" (panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "journal_cap")(panLang.Const(n2w 524288)))
(Seq(YbB7 "journal" (Panop Mul[Var Global(strlit "journal_cap");panLang.Const(n2w 32)]))
(Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))
(Seq(Assign Global(strlit "ts")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))))))).
Definition Ycgz:=Seq(Ye6F 56)(Seq(Ye6F 64)(YasW(strlit "bs")YaC journal_tail)).
Example block_initializer_shape:YAa=Seq(panLang.Store(YUA(strlit "bs")(n2w 0))(Var Global(strlit "ws")))
(fold_right(YasW(strlit "bs"))Ycgz block_rows).
Proof. reflexivity. Qed.
Example block_rows_checked:plan_fields_ok 80 block_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykjh {F} p q:
falls_through p=true ->arena_check YK9 p=true ->arena_check Ybz0 p=true ->
keeps_key(strlit "bs")YQr p=true ->@YdhK F p ->
@YaQU F(strlit "bs")80[]q ->@YaQU F(strlit "bs")80[](Seq p q).
Proof.
intros Fall Align Floor Stable Keep IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(YaB p q s t ret Fall Run)as(mid & Head & Tail).
destruct(YabM s mid p None(w2n hp)Floor M ltac:(exists hp;split;[exact Ptr|lia])Head(or_introl eq_refl))as(h & H & B & End).
destruct(Yp8 _ Y6U _ YaMd p Align s mid None M(ex_intro _ hp(conj Ptr Al))Head Logic.I)as(h2 & P & Ah).
rewrite H in P;injection P as <-.
destruct(IH mid t base h ret(YP _ _ _ _ Head M)
ltac:(rewrite(Yao _ _ block_state_unchanged_by_tables(p,s)(proj1 M)Stable _ _ Head);exact G)H Ah ltac:(lia)ltac:(lia)End Tail)as(stop & P & A & E & _ & Frame).
exists stop;split;[exact P|split;[exact A|split;[lia|split;[change(w2n hp<=w2n stop);lia|]]]].
intros a Bound X;rewrite Frame by(first[lia|exact X]);apply(Keep s mid a M);[exists hp;split;[exact Ptr|lia]|exact Head].
Qed.
Theorem Ygep {F}:@YaQU F(strlit "bs")80[]journal_tail.
Proof.
unfold journal_tail,YbB7;repeat first[apply Ykjh;[reflexivity|reflexivity|reflexivity|reflexivity|first[apply Yfrs|apply YcHm;now right]|]].
intros s t base hp ret M G Ptr Al Low Room Limit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _ <-.
exists hp;split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]].
Qed.
End Qbb.

Module QaD2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Section FixedBuffer.
Variable key:mlstring.
Variable bytes:N.
Hypothesis sized:bytes<=scratchStart.
Definition YbbW:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w bytes)].
Definition Yaql(p:prog 64):=match p with
|Call(Some(Some(Global,k),None))f[Const n]=>bool_decide(k=key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w bytes)
|_=>false end.
Lemma YeeD:Yaql YbbW=true.
Proof. unfold Yaql,YbbW;repeat rewrite Bool.andb_true_iff;repeat split;apply bool_decide_spec;reflexivity. Qed.
Definition YbG3(p:prog 64):=negb(YcLZ p)&&negb(keeps_key key(fun _=>true)p)&&negb(Yaql p).
Hypothesis buffer_only_update:forallb(YaE YbG3(fun _=>true))(functions guestAst)=true.
Hypothesis buffer_alloc_heap_observer:forallb(YaE Yaql writer_family)(functions guestAst)=true /\
forallb(YaE Yaql Yjl)(functions guestAst)=true.
Hypothesis buffer_alloc_callees:forallb(entry_ok key writer_family)(functions guestAst)=true.
Lemma YfxC p:Yaql p=true ->p=YbbW.
Proof.
intro Q;unfold Yaql in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q;
destruct Q as((K & Fn) & N);apply bool_decide_spec in K,Fn,N;subst;reflexivity.
Qed.
Definition YbDf(gs:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP gs key=Some(ValWord w) /\w2n w+bytes<=scratchStart.
Lemma YhPV {F}(s:state 64 F):code s=Yi -> Yf4 s ->YVZ YbDf 0 YbbW s.
Proof.
intros C(hp & Hp & Lo & Fit & Align)r t Run Ok Low(old & Old & OldRange).
unfold YbbW in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)])as[[p[ls rt]]|]eqn:L;[|injection Run as <- <-;contradiction].
destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res fin]eqn:Body.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(G:FLOOKUP(globals fin)key=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(Yao _ _ buffer_alloc_callees(body,entry)C ltac:(apply(YbJG _ _ _ _ _ _ buffer_alloc_callees Yet);reflexivity)_ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as <- <-;contradiction || (exists old;split;assumption)].
destruct(negb _)in Run;[injection Run as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <- <-|injection Run as <- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdK entry fin(n2w bytes)v C eq_refl Body)as(ptr & Start & Space & End & -> & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Start;rewrite Hp in Start;injection Start as <-.
exists hp;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|].
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(unfold scratchStart in sized;change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in End;lia.
Qed.
Theorem Yb7E {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YbDf(globals start) ->forall p s,reached QG.entry_call start p s ->YbDf(globals s).
Proof.
intros M Base Initial;apply(Ydxz[key]YbDf).
- intros g h Same(w & W & Bound);exists w;rewrite(Same _(or_introl eq_refl));auto.
- exact(proj1 M).
- intros p s At Simple;pose proof(YaT YbG3(fun _=>true)buffer_only_update QG.entry_call start p s(proj1 M)eq_refl At)as Good.
unfold YbG3 in Good;rewrite Simple in Good;cbn[negb andb]in Good.
destruct(keeps_key key(fun _=>true)p)eqn:Safe;[left;intros k[<-|[]];exact Safe|right].
assert(Mark:Yaql p=true)by(destruct(Yaql p);[reflexivity|discriminate Good]).
apply YfxC in Mark;subst p;apply YhPV;[exact(YN _ _(proj1 M)_ _ At)|].
exact(YAX Yaql(proj1 buffer_alloc_heap_observer)(proj2 buffer_alloc_heap_observer)
eq_refl eq_refl eq_refl start s YbbW M Base YeeD At).
- exact Initial.
Qed.
Hypothesis starts_zero:declared_literal key(n2w 0)false guestAst=true.
Lemma Yb1i {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->YbDf(globals t).
Proof. intro D;exists(n2w 0);split;[apply(Ybqb key _ guestAst s t false);[discriminate|exact D|exact starts_zero]|change(0+bytes<=scratchStart);exact sized]. Qed.

End FixedBuffer.
End QaD2.

Module Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Definition sk_key:=strlit "sk_buf".
Definition Ybk7:=YbbW sk_key 64.
Definition Yc9R:=Yaql sk_key 64.
Definition YiON:=YbG3 sk_key 64.
Example sk_only_update:forallb(YaE YiON(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sk_alloc_heap_observer:forallb(YaE Yc9R writer_family)(functions guestAst)=true /\
forallb(YaE Yc9R Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example sk_alloc_callees:forallb(entry_ok sk_key writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Definition Ye8x:=YbDf sk_key 64.


Theorem Yc3S {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ye8x(globals start) ->forall p s,reached QG.entry_call start p s ->Ye8x(globals s).
Proof. apply(Yb7E sk_key 64 ltac:(change(64<=2952790016);lia)sk_only_update sk_alloc_heap_observer sk_alloc_callees). Qed.
Lemma YcUi {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->Ye8x(globals t).
Proof. apply(Yb1i sk_key 64 ltac:(change(64<=2952790016);lia)eq_refl). Qed.
End Qby.

Module Qt4.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbU Qbw QnG QJ Qbi.
Import Qagq.
Import Qvl Qdl Qak QfZ Qik.
Import extra.
Lemma Ygog {F}(s:state 64 F)de se le dst size addr:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s le=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=w2n addr ->YKq addr(copy_call de se le)s.
Proof.
intros C D Len Fit Cap q t R;destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(b & u & Edge & Inside)];[exact Logic.I|].
unfold copy_call in Edge;inversion Edge;subst.
match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick)end.
cbn[OPT_MMAP]in Args;rewrite D,Len in Args;destruct(eval s se)as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inside with reached _ ?en _ _=>pose proof(YaCp en dst size addr eq_refl eq_refl Fit Cap)as(Word & Byte)end.
destruct q;cbn[YcaZ];try exact Logic.I;[intros dst0 v0;apply(Word _ _ _ dst0 v0 Inside)|intros dst0;apply(Byte _ _ _ dst0 Inside)].
Qed.
Theorem Yda9 {F}(s:state 64 F)buf addr:
code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n addr ->YeI(Yh guestFn_sk_make)s addr.
Proof.
intros C Buf Cap;assert(Fit:w2n buf+20<dimword 64)by(pose proof(w2n_lt addr);lia).
apply Y9C;change(YKq addr(Seq Yblq(Seq YbQV YcbT))s).
apply Y4m;[exact(Ygog s(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20))buf 20 addr C Buf eq_refl ltac:(vm_compute;reflexivity)ltac:(lia))|].
intros u One;pose proof(Qik.globals_check_sound _ YzT Yblq eq_refl _ _ _ C One)as G.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
apply Y4m;[|intros v Two;apply YYE;[exact Logic.I|intros q t Bad;inversion Bad]].
apply(Ygog u _ _ _(buf+n2w 20)%w 32 addr Cu);[apply Ydy;rewrite G;exact Buf|reflexivity|vm_compute;reflexivity|rewrite Yq by lia;lia].
Qed.
End Qt4.

Module QcTC.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbU Qbw QnG QJ Qbi.
Import Qagq QaP.
Import list.
Definition field_source {F}(s:state 64 F)src key:=eval s(Var src key).
Definition YiJX {F} (width:varkind->varname->option N)(s:state 64 F):=forall src key count v,
width src key=Some count ->field_source s src key=Some v ->list.LENGTH(flatten v)=count.
Lemma YjIe(words:list(word_lab 64))dst addr:
w2n dst+8*list.LENGTH words<=w2n addr ->misses_words addr dst words.
Proof.
revert dst;induction words as[|w tail IH];intros dst Bound;[exact Logic.I|].
cbn[list.LENGTH]in Bound;split;[intro Eq;subst;lia|].
apply IH;change byte.bytes_in_word with(n2w 8:word 64).
rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
Qed.
Fixpoint packed_fields(base:varname) (size:N) (width:varkind->varname->option N)(p:prog 64):bool:=
match p with
|Seq(Store(Op Add[Var Local k;Const off])(Var src key))tail=>
bool_decide(k=base) &&(match width src key with Some count=>w2n off+8*count<=?size|None=>false end)&&packed_fields base size width tail
|panLang.Return _=>true|_=>false end.
Lemma Yj0N {F} base size width p:
packed_fields base size width p=true ->forall(s:state 64 F)ptr addr,
Ya s base ptr ->YiJX width s ->w2n ptr+size<=w2n addr ->YKq addr p s.
Proof.
induction p;intro Check;try discriminate Check;intros s ptr addr Ptr Fields Bound.
2:{ apply YYE;[exact Logic.I|intros q t Bad;inversion Bad]. }
cbn[packed_fields]in Check;repeat match type of Check with context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Check|fail 1]end.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Eq & Fit) & Tail);apply bool_decide_spec in Eq;subst.
lazymatch type of Fit with context[match ?lookup with _=>_ end]=>destruct lookup as[count|]eqn:Width in Fit;[|discriminate Fit]end.
apply N.leb_le in Fit;apply Y4m.
- apply YYE;[|intros q t Bad;inversion Bad].
intros dst val D V;match type of D with eval _(Op Add[_;Const ?i])=_=>change(eval s(increment base i)=Some(ValWord dst))in D;rewrite(Ybc _ _ _ _ Ptr)in D;injection D as <-;
rewrite <-(n2w_w2n i)end.
apply YjIe;rewrite Yq by(pose proof(w2n_lt addr);lia);rewrite(Fields _ _ _ val Width V);lia.
- intros u E;destruct(Ybi _ _ _ _ E)as(L & G).
apply(IHp2 Tail u ptr addr);[unfold Ya;rewrite L;exact Ptr| |exact Bound].
intros source name count' value W;unfold field_source;destruct source;cbn[eval];rewrite L || rewrite G;exact(Fields _ _ _ value W).
Qed.
End QcTC.

Module Qxf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QcTC Qagq QbK Qam Qb1 Qaa Qy7.
Import list.
Import extra.
Definition Yd8g:=(match Yh guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>Skip end).
Definition YfmW(src:varkind)(key:varname):option N:=match src with
|Local=>if decide(key=strlit "balance")then Some 4 else if bool_decide(key=strlit "nonce")||bool_decide(key=strlit "code_hash")then Some 1 else None
|Global=>if decide(key=strlit "empty_trie_root")then Some 1 else None end.
Example account_fields_fit:packed_fields(strlit "a")56 YfmW Yd8g=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yd8f(p:prog 64):=match p with DecCall k One f[Const n]_=>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 56)|_=>false end.
Example account_alloc_writers:forallb(YaE Yd8f writer_family)(functions guestAst)=true /\forallb(YaE Yd8f Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfmU:=[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)].
Example account_declaration:FLOOKUP Yi(strlit "acct_new")=Some(YfmU,(Yh guestFn_acct_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YhuB {F}(s:state 64 F)args ls rt p:code s=Yi ->
lookup_code(code s)(strlit "acct_new")args=Some(p,(ls,rt)) ->
exists(nonce balance hash:panSem.v 64),FLOOKUP ls(strlit "nonce")=Some nonce /\FLOOKUP ls(strlit "balance")=Some balance /\FLOOKUP ls(strlit "code_hash")=Some hash /\
shape_of nonce=One /\shape_of balance=Comb[One;One;One;One] /\shape_of hash=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,account_declaration in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv[YfmU]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
do 3 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Local Opaque Yd8g Yh Yi evaluate.
Theorem YbBB {F}(start s:state 64 F)site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->Yhq start(strlit "empty_trie_root") ->
reached QG.entry_call start site s ->YJ site(strlit "acct_new")args ->
QJ.entry_call s(strlit "acct_new")args p ls rt ->scratchStart<=w2n addr ->
YeI p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Trie At Here Enter Floor;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs & A & L & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C account_declaration L)as ->.
destruct(YhuB _ _ _ _ _ C L)as(nonce & balance & hash & N & B & H & Sn & Sb & Sh).
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yh guestFn_acct_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YAX Yd8f(proj1 account_alloc_writers)(proj2 account_alloc_writers)eq_refl eq_refl eq_refl start en(Yh guestFn_acct_new)M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
pose proof(Yqg _ _ _ _ _ Site Trie)as TE.
apply Y9C;intros q t Path.
assert(Form:Yh guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]Yd8g)by reflexivity.
rewrite Form in Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yet in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaT YY2 Yajs dispatch_readers_closed(Yh guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(YdK st z(n2w 56)v C eq_refl E)as(ptr & Old & Room & End & Ret & _)end.
subst val.
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return _),?z) |- _=>pose proof(YsF _ st _ _(strlit "empty_trie_root")TE E)as(zero & Z)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 56:word 64))with 56 in Room;change(w2n Yy)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>eapply(Yj0N _ _ _ _ account_fields_fit st hp addr)end;[reflexivity| |lia|exact More].
intros src key count val Width Read;unfold YfmW in Width;unfold field_source in Read.
destruct src.
+ cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(key=strlit "balance"))as[->|Diff].
* injection Width as <-;change(FLOOKUP ls(strlit "balance")=Some val)in Read;rewrite B in Read;injection Read as <-.
rewrite length_flatten_eq_size_of_shape,Sb;[reflexivity|rewrite Sb;reflexivity].
* destruct(_ || _)%bool eqn:Name in Width;[injection Width as <-|discriminate Width].
apply Bool.orb_true_iff in Name as[K|K];apply bool_decide_spec in K;subst key;
[change(FLOOKUP ls(strlit "nonce")=Some val)in Read;rewrite N in Read;injection Read as <-;destruct(Ye4 _ Sn)as(w & ->)
|change(FLOOKUP ls(strlit "code_hash")=Some val)in Read;rewrite H in Read;injection Read as <-;destruct(Ye4 _ Sh)as(w & ->)];reflexivity.
+ destruct(decide(key=strlit "empty_trie_root"))as[->|Diff];[injection Width as <-|discriminate Width].
cbn[eval set_var set_locals globals]in Read;rewrite Z in Read;injection Read as <-;reflexivity.
Qed.
End Qxf.

Module Qae1.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Definition account_remaining f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Lemma Yhuf f:account_writer f=true ->f=strlit "acct_new" \/ f=strlit "sk_make" \/ account_remaining f=true.
Proof.
unfold account_writer;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto;right;right;reflexivity.
Qed.
End Qae1.

Module QTn.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Import QbRH Qbc.
Lemma Yg04 {F} (s t:state 64 F)dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
Yg7 t a=Some(w2w w) /\forall other,other<>a ->Yg7 t other=Yg7 s other.
Proof.
intros D V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D,V in Run.
cbn[ValWord]in Run;unfold mem_store_byte in Run;destruct(memory s(byte_align a))as[old]eqn:Old.
destruct(classical_dec(pred_set.IN(byte_align a)(memaddrs s)))as[Dom|];[|discriminate Run].
injection Run as <-;unfold Yg7,mem_load_byte;cbn[memory set_memory be memaddrs];split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[|Bad];[|contradiction];destruct(classical_dec _)as[|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply YfRf;congruence]]|reflexivity].
Qed.
Definition Yals {F} (s:state 64 F)(addr:word64):=exists w,Yg7 s addr=Some w /\w2n w<16.
Lemma Ye9f {F} (s t:state 64 F)dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte dst rhs,s)=(None,t) ->
Yals t a /\forall b,b<>a ->Yals s b ->Yals t b.
Proof.
intros D V Size W;destruct(Yg04 s t dst rhs a w D V W)as(Here & Keep);split.
- exists(w2w w);split;[exact Here|unfold w2w;rewrite w2n_n2w,N.mod_small;[exact Size|change(w2n w<256);lia]].
- intros b Diff(u & B & Small);exists u;rewrite Keep by exact Diff;auto.
Qed.
Lemma Ybzd {F} (s:state 64 F)addr:Yals s addr ->
exists i,i<16 /\eval s(LoadByte(panLang.Const addr))=Some(ValWord(n2w i)).
Proof.
intros(w & Read & Small);exists(w2n w);split;[exact Small|cbn[eval ValWord];fold(Yg7 s addr);rewrite Read;reflexivity].
Qed.
End QTn.

Module Qcf1.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Import wordLang.
Import QTn Qbc.
Definition YcYP hi(w:word 64):=if hi:bool then wordLang.word_sh ast.Lsr w 4 else wordLang.word_op asm.And[w;n2w 15].
Definition YdHA hi i:=match YcYP hi(n2w(N.of_nat i))with Some w=>w2n w<?16|None=>false end.
Example nibble_values_checked:forallb(YdHA true)(List.seq 0 256) && forallb(YdHA false)(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjMA hi w:w2n w<256 ->exists n,YcYP hi w=Some n /\w2n n<16.
Proof.
intro Small;destruct(proj1(andb_true_iff _ _)nibble_values_checked)as[H L].
assert(Table:forallb(YdHA hi)(List.seq 0 256)=true)by(destruct hi;assumption).
rewrite forallb_forall in Table;specialize(Table(N.to_nat(w2n w))ltac:(apply in_seq;lia)).
unfold YdHA in Table;rewrite N2Nat.id,n2w_w2n in Table;destruct(YcYP hi w)as[v|];[exists v;split;[reflexivity|apply N.ltb_lt,Table]|discriminate].
Qed.
Definition YdHx hi k:panLang.exp 64:=if hi:bool then panLang.Shift ast.Lsr(panLang.Var Local k)(panLang.Const(n2w 4))else panLang.Op asm.And[panLang.Var Local k;panLang.Const(n2w 15)].
Lemma YcKa {F} (s:state 64 F)k w hi:Ya s k w ->w2n w<256 ->
exists n,eval s(YdHx hi k)=Some(ValWord n) /\w2n n<16.
Proof.
intros K Small;destruct(YjMA hi w Small)as(n & Calc & B);exists n;split;[|exact B].
destruct hi;cbn[YdHx eval extra.OPT_MMAP];rewrite K;
[change(option_map ValWord(YcYP true w)=Some(ValWord n))|change(option_map ValWord(YcYP false w)=Some(ValWord n))];rewrite Calc;reflexivity.
Qed.
Lemma YdED {F} (s:state 64 F)e v:eval s(panLang.LoadByte e)=Some v ->exists w,v=ValWord w /\w2n w<256.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate;lazymatch goal with |-context[match ?opt with Some _=>_ | None=>_ end]=>destruct opt as[b|]end;try discriminate.
intros[= <-];exists(w2w b);split;[reflexivity|unfold w2w;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt b)as Bound;change(w2n b<256)in Bound;[exact Bound|change(w2n b<18446744073709551616);lia]].
Qed.
End Qcf1.

Module Qxy.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Import QbN QA2 Qcf1 QTn Qbc QdB QZ QaY.
Definition Yx4 {F} (s:state 64 F)dst count:=forall j,j<count ->Yals s(dst+n2w j)%w.
Lemma YcHB {F} (s t:state 64 F)dst j a rhs w:
Yx4 s dst j ->j<dimword 64 ->eval s a=Some(ValWord(dst+n2w j)%w) ->eval s rhs=Some(ValWord w) ->
w2n w<16 ->evaluate(StoreByte a rhs,s)=(None,t) ->Yx4 t dst(j+1).
Proof.
intros Old Room A V B W;destruct(Ye9f s t a rhs _ w A V B W)as(New & Keep).
intros i I;destruct(N.eq_dec i j)as[->|Diff];[exact New|apply Keep].
- intro E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;lia.
- apply Old;lia.
Qed.
Inductive nibble_pairs d:N->prog 64->Prop:=
|pairs_end:nibble_pairs d(2*d)(Assign Local(strlit "i")(increment(strlit "i")(n2w d)))
|pairs_next off key src p:key<>strlit "out" ->key<>strlit "i" ->off+2<=2*d ->nibble_pairs d(off+2)p ->
nibble_pairs d off(Dec key One(LoadByte src)(Seq(StoreByte(Yb4f off)(YdHx true key))
(Seq(StoreByte(Yb4f(off+1))(YdHx false key))p))).
Lemma Ydx7:nibble_pairs 4 0 Yan0 /\nibble_pairs 1 0 Ybhv.
Proof. split;repeat first[apply pairs_end|eapply pairs_next;[discriminate|discriminate|lia|]]. Qed.
Lemma YjMB {F} d off p:nibble_pairs d off p ->forall(s t:state 64 F)dst x,
Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->
2*(x+d)<=dimword 64 ->Yx4 s dst(2*x+off) ->evaluate(p,s)=(None,t) ->Yx4 t dst(2*(x+d)).
Proof.
induction 1 as[|off key src p Dk Ik Limit Pair IH];intros s t dst x D X Room Prefix Run.
- destruct(YcU _ _ _ _ Run)as(w & _ & ->);replace(2*(x+d))with(2*x+2*d)by lia;exact Prefix.
- destruct(YdH _ _ _ _ _ _ Run)as(v & z & Read & Steps & ->).
destruct(YdED s src v Read)as(w & -> & Small).
set(entry:=set_var key(ValWord w)s)in Steps.
assert(Keys:Ya entry key w /\Ya entry(strlit "out")dst /\Ya entry(strlit "i")(n2w x)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K & O & I);destruct(Ya3 _ _ _ _ Steps)as(u & A & Tail).
destruct(Ya3 _ _ _ _ Tail)as(y & B & End).
destruct(YcKa entry key w true K Small)as(hi & Hi & HSmall).
pose proof(YcHB entry u dst(2*x+off)_ _ hi Prefix ltac:(lia) (Ycs4 entry dst x off O I)Hi HSmall A)as P1.
pose proof(YaEA _ _ _ _ A)as L1;pose proof(YaEA _ _ _ _ B)as L2.
assert(Keys:Ya u key w /\Ya u(strlit "out")dst /\Ya u(strlit "i")(n2w x))by(unfold Ya;rewrite L1;auto).
destruct Keys as(Ku & Ou & Iu);destruct(YcKa u key w false Ku Small)as(lo & Lo & LSmall).
replace(2*x+off+1)with(2*x+(off+1))in P1 by lia.
pose proof(YcHB u y dst(2*x+(off+1))_ _ lo P1 ltac:(lia) (Ycs4 u dst x(off+1)Ou Iu)Lo LSmall B)as P2.
replace(2*x+(off+1)+1)with(2*x+(off+2))in P2 by lia.
apply(IH y z dst x);[unfold Ya;rewrite L2;exact Ou|unfold Ya;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
End Qxy.

Module QaIf.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbU Qbw QnG QJ Qbi.
Import Qagq.
Import QKa QA2 Qd3 Qbc Qxy.
Lemma Yks5 {F} d p:nibble_chunk d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->YKq addr p s.
Proof.
induction 1;intros s dst x size addr D X Fit Room Beyond.
- apply YYE;[exact Logic.I|intros q t Bad;inversion Bad].
- intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(b & u & Step & More)];[exact Logic.I|].
inversion Step;subst;lazymatch type of More with reached _ ?st _ _=>eapply(IHnibble_chunk st dst x size addr)end;try eassumption;
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- pose proof(Ycs4 s dst x k D X)as A.
assert(B:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size)by(rewrite Yq by lia;lia).
apply Y4m.
+ apply YYE;[|intros q t Bad;inversion Bad].
intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(2*x+k))%w/8*8)in Eq;lia.
+ intros t Put;pose proof(proj1(YDQ _ _ _ _ _ _ _ A B Put))as L.
apply(IHnibble_chunk t dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Lemma YgLW {F} dst size addr full d p:
nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->
forall x(s:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size -> Ya s(strlit "out")dst ->
YKq addr(While(chunk_guard(strlit "i")(strlit "n")d full)p)s.
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(YXf s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(Yks5 d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(YY6 p Ordinary(dec_clock s)_ _ B)as Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(YhS _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;rewrite word_add_n2w in NI.
pose proof(YhS _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(YhS _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.

Theorem YdHz {F}(s:state 64 F)dst n addr:
Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->
w2n dst+2*w2n n<=w2n addr ->YeI(Yh guestFn_key_to_nibbles)s addr.
Proof.
intros D Nw Fits Beyond;pose proof(w2n_lt addr)as Max;apply Y9C;intros q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
assert(DS:Ya en(strlit "out")dst)by(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor en(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,Ya,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
eapply Y4m;[| |exact More].
- exact(YgLW dst(w2n n)addr true 4 Yan0(proj1 YcYO)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)Beyond 0 en ltac:(lia)Cur DS).
- intros mid Wide;destruct(YeLg true 4 Yan0(w2n n)dst(proj1 YcYO)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)0 en mid ltac:(lia)Cur DS Wide)as(x & Bound & C & DM & _).
apply Y4m.
+ apply(YgLW dst(w2n n)addr false 1 Ybhv(proj2 YcYO)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)ltac:(lia)Beyond x mid Bound C DM).
+ intros z End;apply YYE;[exact Logic.I|intros cmd u Bad;inversion Bad].
Qed.
End QaIf.

Module Qss.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import SourceSemantics.
Definition YNf:=strlit "mpt_nib_scratch".
Example nibble_global_sources:
forallb(YaE(YbG3 YNf 64)(fun _=>true))(functions guestAst)=true /\
(forallb(YaE(Yaql YNf 64)writer_family)(functions guestAst)=true /\
forallb(YaE(Yaql YNf 64)Yjl)(functions guestAst)=true) /\
forallb(entry_ok YNf writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ya00:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global YNf].
Definition Yawm(p:prog 64):=match p with Call _ f args|DecCall _ _ f args _=>
bool_decide(f=strlit "key_to_nibbles") &&negb(match args with[Var Local key;Const n;Var Global buf]=>
bool_decide(key=strlit "key_hash32") &&bool_decide(n=n2w 32)&&bool_decide(buf=YNf)|_=>false end)|_=>false end.
Example dispatch_key_arguments:forallb(YaE Yawm YnV)(functions guestAst)=true /\
excludes_site Yawm YnV YaF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YksV {F}(en s:state 64 F)p args:
code en=Yi ->reached YaF en p s ->YJ p(strlit "key_to_nibbles")args ->args=Ya00.
Proof.
intros C At Here;pose proof(YaT Yawm YnV(proj1 dispatch_key_arguments)
_ _ _ _ C(proj2 dispatch_key_arguments)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yawm]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YNf)|_=>false end)=false)in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qaj.
Local Opaque guestAst.
Theorem Yjdm input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start YaF en ->
reached YaF en site s ->YJ site(strlit "key_to_nibbles")args ->
QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs & A & L & Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yi);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YQ guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YksV en s site args(YN _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Yb1i YNf 64 Small eq_refl _ _ D)as Init.
destruct(Yb7E YNf 64 Small Only Observe Callees start M(Yad _ _ _ D)Init site s All)as(buf & Buf & End).
cbn[Ya00 extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YdHz _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qss.

Module Q6n.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import Qmn QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Definition Y3T f:=YbD3 f &&negb(bool_decide(f=strlit "depth0_prepare")).
Example nested_reservoir_exclusion:forallb(YaE Ycy6 Y3T)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbTx:=match YaX with Seq _(Dec _ _ _ b)=>b|_=>Skip end.
Definition YbdS:=Dec(strlit "msg")One(Yf3 112)YbTx.
Example depth_message_origin:YaX=Seq Skip YbdS.
Proof. reflexivity. Qed.
Example reservoir_message_scope:scoped_slot(strlit "msg")Ycy6 Y3T YbTx=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbTx.
Lemma YaQ9 {F}(en s:state 64 F)ev msg:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
reached YaX en Yb91 s ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At;rewrite depth_message_origin in At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(a & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(other & mid & Edge' & _)];[discriminate Bad|inversion Edge'].
- match goal with R:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(b & v & Step & Tail)];[discriminate Bad|].
unfold YbdS in Step;inversion Step;subst.
pose proof(YeC en ev 112 msg E D Cell)as Read.
match goal with R:eval en _=Some _ |- _=>rewrite Read in R;injection R as <- end.
unfold Ya;rewrite(YbkF(strlit "msg")Ycy6 Y3T nested_reservoir_exclusion
YbTx reservoir_message_scope(set_var(strlit "msg")(ValWord msg)en)s Yb91 C Tail eq_refl).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YkkG {F}(en:state 64 F)ev rec msg:
mapped en ->Ypc en ev rec ->YdJ ev ->Yj en ev 112=panSem.Word msg ->
(rec+n2w 16)%w<>(msg+n2w 48)%w ->Yc5S en ev rec.
Proof.
intros M Root(_ & Cells)V Away s local At _ L.
assert(D:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(YaQ9 en s ev msg(proj1 M)(proj1 Root)D V At)as Local.
unfold Ya in L,Local;rewrite Local in L;injection L as <-;exact Away.
Qed.
End Q6n.

Module QJh.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Q6n Qax.
Definition YaAR(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "prepare_dispatch")|_=>false end.
Example inside_depth_excludes_dispatch:forallb(YaE YaAR Y3T)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Paths.
Context {F:Type}(en:state 64 F)(addr:word 64).
Definition YaUX p:=forall s t,reached YaX en p s ->
evaluate(p,s)=(None,t) ->memory t addr=memory s addr.
Fixpoint YacC(p:prog 64):Prop:=
if excludes_site YaAR Y3T p then True else match p with
|Dec _ _ _ b=>YacC b
|Seq a b=>YacC a /\YacC b /\
(excludes_site YaAR Y3T b=false ->YaUX a)
|Call(Some(None,None))f _=>Y3T f=true
|_=>False end.
Local Opaque Yi evaluate.
Lemma YfQQ p:YacC p ->forall s site t,code s=Yi ->
reached YaX en p s ->reached p s site t ->YaAR site=true ->memory t addr=memory s addr.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn[YacC]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(Ya5 _ _ _ _ R)as[(_ & ->)|(x & u & E & Tail)];try reflexivity;
pose proof(Ye5 _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L & Right & Fr);inversion E;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with |- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Definition depth_authorizations:=match YaX with Seq _(Dec _ _ _(Dec _ _ _(Seq a _)))=>a|_=>Skip end.
Lemma skip_prefix:YaUX Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma YeBx:YaUX depth_authorizations ->YacC YaX.
Proof.
intro Auth;change(True /\ (True /\ (True /\ ((Y3T(strlit "prepare_dispatch")=true) /\ True /\ (true=false ->YaUX(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->YaUX Skip)) /\ (false=false ->YaUX depth_authorizations)) /\ (false=false ->YaUX Skip)).
repeat split;intros;try discriminate;try exact Auth;apply skip_prefix.
Qed.
End Paths.

Theorem Ybvp {F}(en s:state 64 F)ev msg site args:
code en=Yi ->Yj en ev 112=panSem.Word msg ->
YaUX en(ev+n2w 112)%w depth_authorizations ->
reached YaX en site s ->YJ site(strlit "prepare_dispatch")args ->
Yj s ev 112=panSem.Word msg.
Proof.
intros C Init Auth At Here;assert(Mark:YaAR site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold Yj;rewrite(YfQQ en _ YaX(YeBx en _ Auth)
en site s C(reached_root _ _)At Mark);exact Init.
Qed.
End QJh.

Module QpM.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh Q6n.
Definition YbT5 f:=bool_decide(f=strlit "set_delegation")||bool_decide(f=strlit "frame_state_gas_used").
Example authorization_plan:YeM YXo YbT5 depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_keeps_active:keeps_key(strlit "ev")Yme YaX=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbnH {F}(en:state 64 F)ev msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n ev ->
(forall p s args b ls rt,reached YaX en p s ->YJ p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
YeI b(set_locals ls(dec_clock s))(ev+n2w 112)%w) ->
YaUX en(ev+n2w 112)%w depth_authorizations.
Proof.
intros M Ev Cells Value Ext Floor Delegate initial final At Run.
set(addr:=(ev+n2w 112)%w). set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,Yx t=Yx s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:YdX YaX en P depth_authorizations).
{ refine(YxF YaX en P Same YXo YbT5 _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold YXo in Q;apply orb_true_iff in Q as[Pure|Q].
+ exact(Same _ _(Ydf _(@YgZ F)p Pure s t r(YN _ _(proj1 M)_ _ Visit)E)Prior).
+ pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)depth_keeps_active Visit))as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Global Ev).
destruct(YaC4 p Q)as[Eq|[Eq|Eq]];subst p;pose proof(YKN _ _ _ _ _ E Flow)as ->;unfold P in *.
* rewrite(Ysh _ _ _ _ _(w2n ev+200)Ms(Ydy s _ ev 200 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E);
[exact Prior|unfold addr;rewrite Yq by(pose proof(proj1 Cells);lia);lia].
* rewrite(Ysh _ _ _ _ _(w2n ev+192)Ms(Ydy s _ ev 192 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E);
[exact Prior|unfold addr;rewrite Yq by(pose proof(proj1 Cells);lia);lia].
* pose proof(YaQ9 en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yj s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbE s t _ _ _ _(Ybc s _ msg(n2w 48)Local) (YeC s ev 72 w Active D W)E)as(_ & _ & Keep).
rewrite Keep;[exact Prior|intro Eq;apply(f_equal w2n)in Eq;unfold addr in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616 in *;lia);lia].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold YbT5 in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;
pose proof(YN _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs & _ & L & _).
+ assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Yh guestFn_set_delegation,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in *;unfold P in *;rewrite(YgH _ st addr C(Delegate _ _ _ _ _ _ Visit Here Enter) (_,st) (reached_root _ _)ltac:(vm_compute;reflexivity)r t E);exact Prior.
+ assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(Ydf _(@YgZ F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
End QpM.

Module QrW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Definition Ycy:=Yh guestFn_set_delegation.
Definition YS8:=strlit "code".
Definition YbWk(i:N):exp 64:=if i=?0 then Var Local YS8 else increment YS8(n2w i).
Definition prefix_byte i n:prog 64:=StoreByte(YbWk i)(Const(n2w n)).
Definition copy_args:list(exp 64):=[YbWk 3;panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)].
Definition YaT1:prog 64:=Call(Some(None,None))(strlit "memcpy")copy_args.
Definition YUZ:prog 64:=Call(Some(None,None))(strlit "set_code")[Var Local(strlit "authority");Var Local YS8;Const(n2w 23)].
Definition copy_tail:=Seq YaT1 YUZ.
Definition Ybz8:=Seq(prefix_byte 2 0)copy_tail.
Definition YbyM:=Seq(prefix_byte 1 1)Ybz8.
Definition first_tail:=Seq(prefix_byte 0 239)YbyM.
Definition Yafu:=DecCall YS8 One(strlit "alloc")[Const(n2w 24)]first_tail.
Definition Yal1(p:prog 64):=match p with DecCall k One f[Const n]_=>
bool_decide(k=YS8)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition YfES i(e:exp 64):=match e with
|Var Local k=>bool_decide(k=YS8)&&(i=?0)
|Op Add[Var Local k;Const w]=>bool_decide(k=YS8)&&bool_decide(w=n2w i)
|_=>false end.
Definition Ybos i n(p:prog 64):=match p with StoreByte e(Const v)=>YfES i e&&bool_decide(v=n2w n)|_=>false end.
Definition copy_mark(p:prog 64):=match p with Call _ f[e;_;Const n]=>bool_decide(f=strlit "memcpy")&&YfES 3 e&&bool_decide(n=n2w 20)|_=>false end.
Definition YdWs(m:prog 64->bool)(p:prog 64):=match p with Seq a _=>m a|_=>false end.
Example allocation_sources:
forallb(YaE Yal1 writer_family)(functions guestAst)=true /\
forallb(YaE Yal1 Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example header_parents:
Ypz(YdWs(Ybos 0 239))Yafu /\Ypz(YdWs(Ybos 1 1))first_tail /\
Ypz(YdWs(Ybos 2 0))YbyM /\Ypz(YdWs copy_mark)Ybz8 /\
Ypz(Ybos 0 239)first_tail /\Ypz(Ybos 1 1)YbyM /\
Ypz(Ybos 2 0)Ybz8 /\Ypz copy_mark copy_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition code_buffer {F}(s:state 64 F):=exists dst,Ya s YS8 dst /\w2n dst+24<=scratchStart.
Lemma YhA2 {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start first_tail s ->code_buffer s.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yks _ _ _ _ _(proj1 header_parents)C At eq_refl)as(en & Alloc & Step).
pose proof(YAX Yal1(proj1 allocation_sources)(proj2 allocation_sources)
eq_refl eq_refl eq_refl start en Yafu M Base eq_refl Alloc)as(hp & Pointer & Lo & Hi & Align).
unfold Yafu in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(YN _ _ C _ _ Alloc),Yet in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 24)v(YN _ _ C _ _ Alloc)eq_refl H)as(dst & Old & Space & End & -> & _)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64))with 24 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.

Import Qd3.
Section Header.
Context {F:Type}(start:state 64 F).
Definition YaYC p:=forall s,reached QG.entry_call start p s ->code_buffer s.
Context(C:code start=Yi).
Lemma Ye2k m a b:Ypz m(Seq a b) ->m b=true ->a<>b ->
nested_stride YS8 a=Some 0 ->YaYC(Seq a b) ->YaYC b.
Proof.
intros Parents Mark Ne Fr Buf s At;destruct(Yks _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
destruct(Buf en Visit)as(dst & D & End);inversion Edge;subst;try congruence.
exists dst;split;[|exact End].
match goal with H:evaluate(_,_)=(None,_) |- _=>pose proof(YhS _ _ _ Fr en _ D)as Keep;rewrite H,(proj1 WORD_ADD_0)in Keep;exact Keep end.
Qed.
Lemma YdDr m a b:Ypz m(Seq a b) ->m a=true ->a<>b ->
YaYC(Seq a b) ->YaYC a.
Proof.
intros Parents Mark Ne Buf s At;destruct(Yks _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
inversion Edge;subst;[exact(Buf _ Visit)|congruence].
Qed.
Lemma YgLJ:mapped start ->base_addr start=n2w sourceBase ->
YaYC(prefix_byte 0 239) /\YaYC(prefix_byte 1 1) /\YaYC(prefix_byte 2 0) /\YaYC YaT1.
Proof.
intros M Base;destruct header_parents as(P0 & P1 & P2 & P3 & A & B & D & E).
assert(First:YaYC first_tail)by(intros s R;exact(YhA2 start s M Base R)).
assert(Second:YaYC YbyM)by(exact(Ye2k _ _ _ P1 eq_refl ltac:(discriminate)eq_refl First)).
assert(Third:YaYC Ybz8)by(exact(Ye2k _ _ _ P2 eq_refl ltac:(discriminate)eq_refl Second)).
assert(Copy:YaYC copy_tail)by(exact(Ye2k _ _ _ P3 eq_refl ltac:(discriminate)eq_refl Third)).
repeat split;first[exact(YdDr _ _ _ A eq_refl ltac:(discriminate)First)|
exact(YdDr _ _ _ B eq_refl ltac:(discriminate)Second)|
exact(YdDr _ _ _ D eq_refl ltac:(discriminate)Third)|
exact(YdDr _ _ _ E eq_refl ltac:(discriminate)Copy)].
Qed.
End Header.
End QrW.

Module Qtg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QrW.
Definition YbHN a v:=Ybos 0 239(StoreByte a v)||Ybos 1 1(StoreByte a v)||Ybos 2 0(StoreByte a v).
Lemma Y5Z {F} mark a b(start s:state 64 F)p:
Ypz mark(Seq a b) -> mark b=false ->code start=Yi ->
reached QG.entry_call start p s ->mark p=true ->p=a.
Proof.
intros Parent Off C At On;destruct(Yks _ _ _ _ _ Parent C At On)as(en & Visit & Edge).
inversion Edge;subst;congruence.
Qed.
Lemma YeV6 {F}(start s:state 64 F)a e dst addr: mapped start ->
base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached QG.entry_call start(StoreByte a e)s ->YbHN a e=true ->
eval s a=Some(ValWord dst) ->addr<>byte_align dst.
Proof.
intros M Base Floor At Mark Dest.
destruct(YgLJ start(proj1 M)M Base)as(First & Second & Third & Copy).
destruct header_parents as(_ & _ & _ & _ & A & B & D & _).
unfold YbHN in Mark;repeat rewrite Bool.orb_true_iff in Mark;destruct Mark as[[H|H]|H].
all:first[pose proof(Y5Z _ _ _ _ _ _ A eq_refl(proj1 M)At H)as Eq|
pose proof(Y5Z _ _ _ _ _ _ B eq_refl(proj1 M)At H)as Eq|
pose proof(Y5Z _ _ _ _ _ _ D eq_refl(proj1 M)At H)as Eq].
all:rewrite Eq in At;injection Eq as -> ->;
first[destruct(First s At)as[buf[Ptr Bound]]|destruct(Second s At)as[buf[Ptr Bound]]|destruct(Third s At)as[buf[Ptr Bound]]].
- change(FLOOKUP(locals s)YS8=Some(ValWord dst))in Dest;unfold Ya in Ptr;rewrite Ptr in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n buf/8*8)in Eq;lia.
- change(eval s(increment YS8(n2w 1))=Some(ValWord dst))in Dest;
rewrite(Ybc s _ buf _ Ptr)in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 1)%w/8*8)in Eq;
rewrite Yq in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
- change(eval s(increment YS8(n2w 2))=Some(ValWord dst))in Dest;
rewrite(Ybc s _ buf _ Ptr)in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 2)%w/8*8)in Eq;
rewrite Yq in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YeVV {F}(start s:state 64 F)site args b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached QG.entry_call start site s ->copy_mark site=true ->YJ site(strlit "memcpy")args ->
QJ.entry_call s(strlit "memcpy")args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Floor At Mark Here(vs & Args & L & Tick).
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(Y5Z _ _ _ _ _ _ Parent eq_refl(proj1 M)At Mark)as ->.
destruct Here as(_ & <-);destruct(YgLJ start(proj1 M)M Base)as(_ & _ & _ & Copy).
destruct(Copy s At)as(buf & Ptr & Bound).
change(extra.OPT_MMAP(eval s)[increment YS8(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args;
cbn[extra.OPT_MMAP]in Args;rewrite(Ybc s _ buf _ Ptr)in Args;destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YaCp _(buf+n2w 3)%w 20 addr);try reflexivity;
rewrite Yq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qtg.

Module QAV.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QrW Qtg.
Lemma YSz {F}(s:state 64 F)f args b ls rt ev addr:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall i,List.In i[64;72;184;192] -> addr<>(ev+n2w i)%w) ->Yps f=true ->
QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Away Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yeh Ydv3 fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")Yme b=true).
{ apply(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold Yps in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in *;split.
- intros a e q dst v At D V;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YcmS a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(Yd8C a e Check)as(i & I & -> & Sc);destruct(YbyA _ _ _ Sc V)as(w & ->).
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(Ydy q _ ev i(eq_trans G Ev))in D;injection D as <-;split;[|exact Logic.I].
exact(Away i I).
- intros a e q dst At;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.

Definition YckL f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_new";"htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Definition YckK f:= Yps f||bool_decide(f=strlit "acct_new")||bool_decide(f=strlit "sk_make")||YckL f.
Definition Yenc p f:=if bool_decide(f=strlit "memcpy")then copy_mark p else bounded_writers YckK 12 f.
Example delegation_cut_checked:site_writer_check(fun _ _=>false)YbHN Yenc Ycy=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_keeps_active:keeps_key(strlit "ev")Yme Ycy=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfNp input ctxt s0 k en ev addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n addr ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall site s f args b ls rt,reached Ycy en site s ->YJ site f args ->
YckL f=true ->QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr) ->
YeI Ycy en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
apply(YcBF(fun _ _=>false)YbHN Yenc Ycy en addr delegation_cut_checked).
- intros site s f args b ls rt At Here Good Enter;unfold Yenc in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+ apply bool_decide_spec in Eq;subst f;exact(YeVV start s site args b ls rt addr M Base Floor(Yn _ _ _ _ _ _ Root At)Good Here Enter).
+ refine(Yfw0 YckK Ycy en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Entry.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold YckK in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
* pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C delegation_keeps_active Visit))as G.
exact(YSz u g xs q loc sh ev addr(YN _ _ C _ _ Visit) (eq_trans G Ev)Away Fee Entry).
* apply bool_decide_spec in Acct;subst g.
assert(G:Yhq start(strlit "empty_trie_root")).
{ change(Yhq s0(strlit "empty_trie_root"));eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(YbBB start u p xs q loc sh addr M Base G All Call Entry Floor).
* apply bool_decide_spec in Sk;subst g.
destruct(Yc3S start M Base(YcUi _ _ D)p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(YN _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Yda9(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
* exact(Data _ _ _ _ _ _ _ Visit Call Other Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(YeV6 start st a e dst addr M Base Floor
(Yn _ _ _ _ _ _ Root Visit)Mark Dest).
Qed.
End QAV.

Module QMk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QcTC Qagq QbK Qam Qb1 Qaa Qy7.
Import list.
Import extra.
Import Qbz QRT Q8m QasH QXc.
Definition table_fields:=match Yh guestFn_htab_new with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition header_key:=strlit "t".
Definition YcDl(p:prog 64):=match p with Store(Op Add[Var Local k;Const off])_=>bool_decide(k=header_key)&&(w2n off<=?80)|_=>false end.
Definition Yd1l:YbtS:=(FEMPTY |+ (strlit "key_len",One)) |+ (strlit "cap",One).
Example table_field_checks:
forallb(YaE YcDl Yajs)(functions guestAst)=true /\
scoped_slot header_key YcDl Yajs table_fields=true /\
scalar_store_scope YcDl Yajs Yd1l table_fields=true /\
YbXS(fun a e=>YcDl(Store a e))(fun _ _=>false)Yajs table_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_offset a e:YcDl(Store a e)=true ->exists i,w2n i<=80 /\a=increment header_key i.
Proof. intro Q;unfold YcDl in Q;solve_mark_match Q;apply andb_true_iff in Q as(K & B);apply bool_decide_spec in K;subst;apply N.leb_le in B;eauto. Qed.
Lemma Yfdm {F}(s:state 64 F)t addr:
code s=Yi ->Ya s header_key t ->YaO5 Yd1l s ->w2n t+88<=w2n addr ->
YeI table_fields s addr.
Proof.
intros C Ptr Lex End;destruct table_field_checks as(Closed & Scope & Shapes & Direct).
apply(YbXT _ _ _ _ _ _ Direct).
- intros p u f xs b ls rt At Here Read Enter.
pose proof(YN _ _ C _ _ At)as Cu.
pose proof(Yeh YY2 Yajs dispatch_readers_closed u f xs b ls rt Cu Enter Read)as Z.
split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaT YY2 Yajs dispatch_readers_closed _(set_locals ls(dec_clock u))_ st Cu Z Visit)as Bad;discriminate Bad.
- intros a e u dst v At Mark D V.
destruct(YKT _ _ Closed _ _ Shapes s u a e C Lex At Mark v V)as(w & ->).
pose proof(YbkF header_key _ _ Closed table_fields Scope s u _ C At Mark)as Same.
destruct(field_offset _ _ Mark)as(i & B & ->);rewrite(Ybc u _ t _(eq_trans Same Ptr))in D;injection D as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n i),Yq in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a e st dst At Bad;discriminate Bad.
Qed.
Definition Yfdh(p:prog 64):=match p with DecCall k One f[Const n]_=>
bool_decide(k=header_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 88)|_=>false end.
Example table_alloc_sources:forallb(YaE Yfdh writer_family)(functions guestAst)=true /\forallb(YaE Yfdh Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yhgp:=[(strlit "key_len",One);(strlit "cap",One)].
Example table_decl:FLOOKUP Yi(strlit "htab_new")=Some(Yhgp,(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylu7 {F}(s:state 64 F)args ls rt p:code s=Yi ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->exists(l c:panSem.v 64),FLOOKUP ls(strlit "key_len")=Some l /\ FLOOKUP ls(strlit "cap")=Some c /\shape_of l=One /\shape_of c=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,table_decl in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv[Yhgp]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
do 2 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Lemma Yfdo {F}(s:state 64 F)args ls rt p:code s=Yi ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->YaO5 Yd1l(set_locals ls s).
Proof.
intros C L;destruct(Ylu7 s args ls rt p C L)as(l & c & Len & Cap & Sl & Sc).
intros key sh;unfold Yd1l;rewrite !FLOOKUP_UPDATE;
destruct(decide(key=strlit "cap"))as[->|N];[|destruct(decide(key=strlit "key_len"))as[->|N2]];intro E.
- injection E as <-;unfold YH3;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "cap"))=Some One);rewrite Cap;cbn;congruence.
- injection E as <-;unfold YH3;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "key_len"))=Some One);rewrite Len;cbn;congruence.
- rewrite FLOOKUP_EMPTY in E;repeat match type of E with context[if ?x then _ else _]=>destruct x end;congruence.
Qed.
Local Opaque table_fields Yh Yi evaluate.
Theorem YcST {F}(start s:state 64 F)site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start site s ->YJ site(strlit "htab_new")args ->
QJ.entry_call s(strlit "htab_new")args p ls rt ->scratchStart<=w2n addr ->
YeI p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At Here Enter Floor;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs & A & L & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C table_decl L)as ->.
pose proof(Yfdo _ _ _ _ _ C L)as Lex.
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yh guestFn_htab_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YAX Yfdh(proj1 table_alloc_sources)(proj2 table_alloc_sources)eq_refl eq_refl eq_refl start en(Yh guestFn_htab_new)M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
apply Y9C;intros q t Path.
assert(Form:Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]table_fields)by reflexivity.
rewrite Form in Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yet in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaT YY2 Yajs dispatch_readers_closed(Yh guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(YdK st z(n2w 88)v C eq_refl E)as(ptr & Old & Room & End & Ret & _)end.
subst val.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 88:word 64))with 88 in Room;change(w2n Yy)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>assert(Fields:YeI table_fields st addr)end.
{ lazymatch goal with |-YeI _ ?st _=>apply(Yfdm st hp addr)end;
[exact(Ye5 _ en _ _ C Edge)|reflexivity| |lia].
intros key sh Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YH3;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key sh Known). }
destruct Fields as(W & B);destruct q;try exact Logic.I;
[intros dst v;exact(W _ _ _ dst v More)|intro dst;exact(B _ _ _ dst More)].
Qed.
End QMk.

Module QMC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import SourceSemantics.
Import Qss QrW Q6n.
Example delegation_key_arguments:forallb(YaE Yawm Y3T)(functions guestAst)=true /\
excludes_site Yawm Y3T Ycy=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yipl {F}(en s:state 64 F)p args:
code en=Yi ->reached Ycy en p s ->YJ p(strlit "key_to_nibbles")args ->args=Ya00.
Proof.
intros C At Here;pose proof(YaT Yawm Y3T(proj1 delegation_key_arguments)
_ _ _ _ C(proj2 delegation_key_arguments)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yawm]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YNf)|_=>false end)=false)in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qaj.
Local Opaque guestAst.
Theorem YckO input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->
reached Ycy en site s ->YJ site(strlit "key_to_nibbles")args ->
QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs & A & L & Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yi);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YQ guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(Yipl en s site args(YN _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Yb1i YNf 64 Small eq_refl _ _ D)as Init.
destruct(Yb7E YNf 64 Small Only Observe Callees start M(Yad _ _ _ D)Init site s All)as(buf & Buf & End).
cbn[Ya00 extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YdHz _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End QMC.

Module QWv.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Definition YbdN f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256"]).


Lemma YcNN f:YckL f=true ->
f=strlit "htab_new" \/f=strlit "key_to_nibbles" \/YbdN f=true.
Proof.
unfold YckL;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Theorem YjcF input ctxt s0 k en ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached QG.entry_call start YaX en ->Ypc en ev rec ->
w2n rec+104<=w2n ev ->YdJ ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->Yj en ev 112=panSem.Word msg ->
(forall entry,reached YaX en Ycy entry ->forall site s f args b ls rt,
reached Ycy entry site s ->YJ site f args ->YbdN f=true ->
QJ.entry_call s f args b ls rt -> forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
YeI b(set_locals ls(dec_clock s))addr) ->
(forall site s args b ls rt,reached YaX en site s ->YJ site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
YeI b(set_locals ls(dec_clock s))(ev+n2w 112)%w /\
(Ypc s ev rec ->YeI b(set_locals ls(dec_clock s))(rec+n2w 16)%w)).
Proof.
intros D start Depth Root Gap Cells Floor Ext Value Delegate.
intros site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Depth)as C.
pose proof(YN _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Body:reached YaX en Ycy entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Yn _ _ _ _ _ _ Depth Body)as BodyAt.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
assert(W:forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->YeI Ycy entry addr).
{ intros addr Choice;assert(FloorA:scratchStart<=w2n addr).
{ destruct Choice as[Eq|Eq];rewrite Eq;rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
apply(YfNp input ctxt s0 k entry ev addr D BodyAt(eq_trans G(proj1 Root))FloorA).
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Choice as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia.
- intros p u f xs q loc sh Visit Call Class H;pose proof(Yn _ _ _ _ _ _ BodyAt Visit)as All.
destruct(YcNN f Class)as[Eq|[Eq|Other]];[subst f|subst f|exact(Delegate _ Body _ _ _ _ _ _ _ Visit Call Other H addr Choice)].
+ exact(YcST start u p xs q loc sh addr M(Yad _ _ _ D)All Call H FloorA).
+ exact(YckO input ctxt s0 k entry p u xs q loc sh addr D BodyAt Visit Call H FloorA). }
split;[apply W;left;reflexivity|intro _Root;apply W;right;reflexivity].
Qed.
End QWv.

Module Qxk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import Qpq Qtg QhG.
Definition YalT:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition YI0:=Call(Some(None,None))(strlit "keccak256")YalT.
Definition hash_site(p:prog 64):=match p with Call(Some(None,None))f[Var Local a;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256")&&bool_decide(a=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(h=strlit "h")|_=>false end.
Definition hash_tail:=match Yh guestFn_ws_account_leaf with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ b))=>b|_=>Skip end.
Definition hash_seq:=Seq YI0 hash_tail.
Definition Yexp:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]hash_seq.
Definition Yb0g(p:prog 64):=match p with Seq a _=>hash_site a|_=>false end.
Definition YbHE(p:prog 64):=match p with DecCall _ _ _ _ b=>Yb0g b|_=>false end.
Example hash_sources:Ypz hash_site hash_seq /\Ypz Yb0g Yexp.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_sources:forallb(YaE YbHE writer_family)(functions guestAst)=true /\
forallb(YaE YbHE Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YaIT(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256")&&negb(hash_site p)|_=>false end.
Example only_dispatch_hash:forallb(YaE YaIT YnV)(functions guestAst)=true /\
excludes_site YaIT YnV YaF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yiwa {F}(en s:state 64 F)p args:code en=Yi ->reached YaF en p s ->
YJ p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_dispatch_hash)_ _ _ _ C(proj2 only_dispatch_hash)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with YaIT ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Local Opaque hash_tail.
Lemma Yd7k {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YI0 s ->exists dst,Ya s(strlit "h")dst /\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yks _ _ _ _ _(proj1 hash_sources)C At eq_refl)as(mid & Visit & Edge).
change(child_run(Seq YI0 hash_tail)mid YI0 s)in Edge;inversion Edge;subst.
destruct(Yks _ _ _ _ _(proj2 hash_sources)C Visit eq_refl)as(en & Alloc & Step).
pose proof(YAX YbHE(proj1 hash_alloc_sources) (proj2 hash_alloc_sources)
eq_refl eq_refl eq_refl start en Yexp M Base eq_refl Alloc)as(hp & Pointer & Lo & Hi & Align).
unfold Yexp in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(YN _ _ C _ _ Alloc),Yet in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 32)v(YN _ _ C _ _ Alloc)eq_refl H)as(dst & Old & Space & End & -> & _)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64))with 32 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Example early_hash_exclusion:forallb(YaE hash_site YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8B {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site hash_site YIr a=true ->hash_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YbQs {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
hash_site p=true ->reached QG.entry_call s p u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8B Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8B Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8B YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Import Q3z Qw3 Qee Qff QaL.
End Qxk.

Module Qaiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import Qpq Qtg QhG.
Import Qxk Q3z Qw3 Qee Qff QaL Qa0 Qj6 Qpp QtS QaV.
Import list.
Import extra.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yepl {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaF en ->
reached YaF en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(Yiwa en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y5Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YmM 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Yd7k start s M Base All)as(out & Out & Fit).
destruct(YbQs start s YI0 M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n YF<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YalT=Some vs)in A;cbn[YalT extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Yazs entry t Yc3 Yc2 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YxZ,Yh8,YnM;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qaiz.

Module QN5.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import Qaiz QHM.
Section Calls.
Variables(semantic spatial:funname->bool) (write_depth:nat).
Fixpoint call_frame_check(n:nat)(f:funname):bool:=
if semantic f then true else if bounded_writers spatial write_depth f then true else
match n with O=>false|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YeM Yk6(call_frame_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64)(C:code start=Yi).
Variable initial:word_lab 64.
Definition Yl7(s:state 64 F):=memory s addr=initial.
Hypothesis Semantic:forall site f args,semantic f=true ->YJ site f args ->
YcC root start Yl7 site f args.
Hypothesis Spatial:forall site s f args b ls rt,reached root start site s ->YJ site f args ->spatial f=true ->
QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst evaluate.
Lemma Yws(s t:state 64 F):Yx t=Yx s ->Yl7 s ->Yl7 t.
Proof. intros Eq;unfold Yl7;rewrite(f_equal fst Eq:memory t=memory s);auto. Qed.
Theorem Yehg fuel:forall p f args,call_frame_check fuel f=true ->YJ p f args ->
YcC root start Yl7 p f args.
Proof.
induction fuel as[|fuel IH];intros p f args Good Here;cbn[call_frame_check]in Good.
all:destruct(semantic f)eqn:Sem.
1,3:exact(Semantic p f args Sem Here).
all:destruct(bounded_writers spatial write_depth f)eqn:W.
2:discriminate Good.
all:intros s b ls rt r t At Prior Enter E Flow;pose proof(YN _ _ C _ _ At)as Cs.
1,2:pose proof(Yfw0 spatial root start addr C Spatial write_depth p s f args b ls rt At Here W Enter)as Foot;
unfold Yl7 in *;rewrite(YgH _(set_locals ls(dec_clock s))addr Cs Foot(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cs Enter)r t E);exact Prior.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
pose proof Enter as(vs & A & L & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Body:YdX root start Yl7 body).
{ refine(YxF root start Yl7 Yws Yk6(call_frame_check fuel)_ IH body Good).
intros q Pure u o z Site In Run _;apply(Yws u z);[|exact In].
exact(Ydf _(@YgZ F)q Pure u z o(YN _ _ C _ _ Site)Run). }
apply(Body _ _ _ Inside Prior E).
destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Calls.
End QN5.

Module Qaop.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Definition Yi0u f:=bool_decide(f=strlit "keccak256").
Definition Yg30 f:=Yi0u f ||bool_decide(f=strlit "decode_account_from_leaf").
End Qaop.

Module QaMH.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Definition Yc8L(p:prog 64):=
Yk6 p ||YbXY p || match p with Store a e=>Yavh a e|_=>false end.
Definition YeUZ f:=existsb(fun g=>bool_decide(f=g))YbBI.
Definition Yc8K f:= Yajs f ||Yps f ||bool_decide(f=strlit "compute_jumpdests") ||YeUZ f.
Example semantic_dispatch_check:YeM Yc8L Yc8K YaF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfuK ev addr:
YdJ ev ->w2n addr<w2n ev ->
forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w.
Proof.
intros Cells Below i Small _ Eq;apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(proj1 Cells);lia);lia.
Qed.
Lemma YiuH {F}(en s t:state 64 F)ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
reached YaF en(Store a e)s ->Yavh a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold Yavh in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(Yepm en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(YKT Y3e YnV dispatch_frame_nested YaF FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w & ->).
destruct(YaqU a e Frame)as(i & Inside & ->).
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfl(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(Ydy s _ ev i(eq_trans G Ev))in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Away;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(YBi _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.


Theorem Yg4w input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaF en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
YdJ ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
(forall p args,YJ p(strlit "compute_jumpdests")args ->
YcC YaF en(Yl7 addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f YbBI ->YJ p f args ->
YcC YaF en(Yl7 addr(memory en addr))p f args) ->
evaluate(YaF,en)=(r,t) ->Yaf r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@Yl7 F addr(memory en addr))end.
assert(Keep:YdX YaF en P YaF).
{ refine(YxF _ _ P(Yws addr(memory en addr))Yc8L Yc8K _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold Yc8L in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+ exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure s z o(YN _ _ C _ _ Visit)E)Val).
+ apply Yepb in Copy;subst p.
refine(YaYm YaF en P(Yws addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(Yepc start u b ls rt addr M
(Yad _ _ _ D)(Yn _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YN _ _ C _ _ At)as Cu;unfold P,Yl7 in *;
rewrite(YgH b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+ destruct p;try discriminate Direct;unfold P,Yl7 in *;
rewrite(YiuH en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor Away Visit Direct E);exact Val.
- intros p f args H Here;unfold Yc8K in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+ intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(Yeh YY2 Yajs dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:YeI b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaT YY2 Yajs dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,Yl7 in *;rewrite(YgH b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+ intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Away;lia. }
pose proof(YSz s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,Yl7 in *;rewrite(YgH b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+ apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+ unfold YeUZ in Query;apply existsb_exists in Query as(g & In & Eq);apply bool_decide_spec in Eq;subst g;
exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
Theorem Yiv2 input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaF en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
YdJ ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->w2n addr<w2n ev ->
(forall p args,YJ p(strlit "compute_jumpdests")args ->
YcC YaF en(Yl7 addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f YbBI ->YJ p f args ->
YcC YaF en(Yl7 addr(memory en addr))p f args) ->
evaluate(YaF,en)=(r,t) ->Yaf r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Below Bitmap Data Run Flow.
exact(Yg4w input ctxt s0 k en ev msg addr r t
D Root Ev Cells Value Ext Floor(YfuK ev addr Cells Below)Bitmap Data Run Flow).
Qed.
End QaMH.

Module QacV.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qag6 Qat Qj6 QtS Qpp.


Example bitmap_no_error:evm_safe_callee 6(strlit "compute_jumpdests")=true.
Proof. vm_compute;reflexivity. Qed.
End QacV.

Module QatU.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import Qmn QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import QND Qb1L.
Definition YdrB {F}(en:state 64 F)ev rec:=forall p f args,
YDU f=true ->YJ p f args ->
YcC YaX en(fun s=>root_credit s ev rec YSQ)p f args.


Theorem Yirp {F}(en t:state 64 F)ev rec rv:mapped en ->Ypc en ev rec ->
w2n rec+104<=w2n ev ->YdJ ev ->Yc5S en ev rec ->YdrB en ev rec ->
evaluate(YaX,en)=(Some(panSem.Return rv),t) ->Ypc t ev rec.
Proof.
intros M Root Gap Cells Reservoir Calls Run.
set(P:=fun s:state 64 F=>root_credit s ev rec YSQ).
assert(Plan:YdX YaX en P YaX).
{ refine(YxF YaX en P(fun s t Eq=>YF2 s t ev rec YSQ Eq)
YXo YaYj _ _ YaX direct_prepare_plan).
- intros p H;unfold YXo in H;apply orb_true_iff in H as[Pure|H];[exact(Yc20 _ _ _ _ _ _(proj1 M)Pure)|].
apply YaC4 in H;intros s r z At Fund E Flow;apply YaEf;apply YaEf in Fund.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct H as[H|[H|H]];subst p;pose proof(YKN _ _ _ _ _ E Flow)as ->.
+ exact(Yf0I 200 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+ exact(Yf0I 192 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+ exact(YkKg en s z ev rec Ms Fund Cells Reservoir At E).
- intros p f args H Here;apply orb_true_iff in H as[Helper|Reader].
+ exact(Calls p f args Helper Here).
+ apply bool_decide_spec in Reader;subst f;intros s b ls rt r z At Fund(vs & _ & L & _)E Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in *.
exact(YF2 st z ev rec YSQ
(Ydf _(@YgZ F) (Yh guestFn_frame_state_gas_used)eq_refl st z r C E) (YF2 s st ev rec YSQ eq_refl Fund)). }
apply YaEf;exact(Plan en _ t(reached_root _ _) (proj1(YaEf en ev rec)Root)Run Logic.I).
Qed.
Lemma YjO4 {F}(u s:state 64 F)ev rec:mapped u ->Ypc u ev rec ->
w2n rec+104<=w2n ev ->YdJ ev ->
(forall en,reached preparation u YaX en ->Yx en=Yx u ->
Yc5S en ev rec /\ YdrB en ev rec) ->
evaluate(preparation,u)=(None,s) ->Ypc s ev rec.
Proof.
intros M Root Gap Cells Sites Run;pose proof(proj1 M)as Cu.
destruct(QaH.YaQ YI preparation u)as(j & W).
destruct(YCh u s j Cu Run W)as[(Eq & _)|(en & z & value & i & Ce & Mu & Call & Work & Mt & Cost & _ & Edge)].
- exact(YaK1 u s ev rec Eq Root).
- destruct(Sites en Edge Mu)as(Reservoir & Calls).
exact(YaK1 z s ev rec Mt(Yirp en z ev rec value
(path_mapped _ _ _ _ M Edge) (YaK1 u en ev rec Mu Root)Gap Cells Reservoir Calls Call)).
Qed.
End QatU.

Module Qmc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN Qat QcW QaF QaX QhP ProtectedGlobal Qdd QU Qak QaJ QO4 Qdr Qne Qam QQ QT Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbNy {F}(s:state 64 F):=
FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "scratch_ptr").
Lemma Ygco {F}(s t:state 64 F)rec ret:
Ya s(strlit "rec")rec ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord rec) ->
evaluate(Ybgd,s)=(Some(panSem.Return ret),t) ->YbNy t.
Proof.
intros R G E;unfold Ybgd,YaBd in E.
unfold Ya in R.
do 4(let u:=fresh "u" in destruct(YcM _ _ _ _ _ _ E)as(u & Store & Tail);
destruct(Ybi _ _ _ _ Store)as(L & Gl);
rewrite <-L in R;rewrite <-Gl in G;clear E Store L Gl;rename Tail into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval _ _)as[v|]in E;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>apply(YbkU _ _ _ st _ _ _ R)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _ <-.
unfold YbNy;cbn[globals empty_locals set_locals set_var set_kvar set_global set_globals];rewrite !FLOOKUP_UPDATE;cbn;congruence.
Qed.
Definition Yasg(gs:fmap mlstring(panSem.v 64)):=
exists rec,FLOOKUP gs(strlit "cur_cont")=Some(ValWord rec) /\YdS(w2n rec)gs.
Theorem YamZ {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YbNy t /\ Yasg(globals t).
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & z & P & B & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ B)as(vs & pc & ls & sh & val & u & last & _ & _ & New & Tail & ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & b & loc & shape & rv & a & final & Args & L & Alloc & Body & ->).
injection Args as <-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,YyY in L;
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(Yya(n2w 104)alloc_entry _ _ Cu eq_refl Alloc)as(old & fp & _ & Fp & Below & _ & -> & _ & Gl).
set(rec:=Ypx(n2w 104)old)in *.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ entry final _ Body)as(vv & pp & ll & ss & value & cleared & _ & Lookup & Zero & Finish).
pose proof(Yai _ _ _ _ _ _ _ _ _(Ca:code entry=Yi)YX1 Lookup)as ->.
pose proof(YaW6(set_locals ll(dec_clock entry))cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:YbNy final)by exact(Ygco mid final rec ret R Ps Finish).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)Ca).
assert(Kept:forall k,k=strlit "scratch_ptr" \/ k=strlit "frame_mem_ptr" ->
FLOOKUP(globals final)k=FLOOKUP(globals mid)k).
{ intros k[->| ->];refine(globals_check_sound _ _(Yvk _ 0)Ybgd _ mid final _ Cm Finish);vm_compute;reflexivity. }
split;[exact Cursor|];exists rec;split;[rewrite Cursor,(Kept _(or_introl eq_refl));exact Ps|].
change(YdS(w2n rec)(globals final));exists fp,rec;rewrite(Kept _(or_intror eq_refl)),(Kept _(or_introl eq_refl));split.
- change(FLOOKUP(globals cleared)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite G;change(FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gl,FLOOKUP_UPDATE;exact Fp.
- split;[exact Ps|lia].
Qed.
End Qmc.

Module QaK5.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QJ QbB QdH QfD QaQ QlA QbG QaU Qch.

Definition YfDb p:=
match YbMi p with Some child_pair=>true|_=>false end.
Definition YcLi:=match YjZ with
|Seq(If _ yes _)_=>yes
|_=>Skip
end.
Definition Ybo8:=match YjZ with Seq test _=>test|_=>Skip end.
Definition YfCV:=Yi6 YfDb.
Definition YfC2:=Yi6 YfCV.
Definition YbVY:=Yi6 YfC2.
Definition YehD:=Yi6 YbVY.
Definition YehG:=Yi6 YehD.
Definition YehM:=Yi6 YehG.
Definition YehB:=Yi6 YehM.
Definition Yh1a:=Yi6 YehB.

Example checked_child_restore_parents:
Ypz YfDb YcLi /\
Ypz YfCV Ybo8 /\
Ypz YfC2 YjZ /\
Ypz YbVY YI7 /\
Ypz YehD Ybeq /\
Ypz YehG YaZg /\
Ypz YehM Yaer /\
Ypz YehB preparation /\
Ypz Yh1a after_open_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaK5.

Module QOW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QJX QaY QpH.
Local Opaque create_branch YFH Yua evaluate Yi.
Lemma YE6 {F} key f args(s t:state 64 F):
evaluate(Call(Some(Some(Local,key),None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem Yigt {F} (s t:state 64 F)out frame:
code s=Yi ->Ya s(strlit "out")out ->evaluate(create_branch,s)=(None,t) ->
Ya t(strlit "frame")frame ->
exists entry mid,reached create_branch s(Yh guestFn_process_create_message)entry /\
evaluate(Yh guestFn_process_create_message,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya t(strlit "out")out /\memory t=memory mid.
Proof.
intros C O E Fm;rewrite creation_shape in E;pose proof E as Orig.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & rt & v & z & u & Args & Look & Body & Tail & ->).
set(after:=set_var(strlit "dep")v(set_locals(locals s)z))in *.
assert(Entry:QJ.entry_call s(strlit "account_deployable")YI9 b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|intro Z;rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look,Z in Orig;discriminate]]. }
assert(Shapes:shape_of v=One /\shape_of v=rt).
{ rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look in Orig;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Body in Orig;destruct(_ && _)%bool eqn:V;[|discriminate];apply Bool.andb_true_iff in V as(A & B);apply bool_decide_spec in A,B;auto. }
destruct(Ya3 _ _ _ _ Tail)as(a & Cond & Call).
assert(Eq:a=after).
{ rewrite evaluate_eqn in Cond;cbn[evaluate_body]in Cond;destruct(eval after YFH)as[[[w]| |]|];try discriminate Cond.
destruct(negb(bool_decide(w=n2w 0)));[exfalso;exact(Y5r Yua eq_refl _ _ Cond)|].
rewrite evaluate_eqn in Cond;injection Cond;auto. }
subst a;destruct(YqM _ _ _ _ _ Call)as(vals & p & binds & sh & ret & m & A & L & Run & ->).
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Ca D L)as ->.
unfold Ya,YcP in Fm;cbn[set_locals locals]in Fm;rewrite FLOOKUP_pan_res_var_thm in Fm;cbn[set_var set_locals locals]in Fm;rewrite FLOOKUP_UPDATE in Fm;injection Fm as ->.
exists(set_locals binds(dec_clock after)),m;split.
- rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Body|exact(proj1 Shapes)|exact(proj2 Shapes)]]|apply seq_right_run;exact Cond]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(YE6 _ _ _ _ _ Call).
- split;[exact Run|split;[|reflexivity]]. apply YcI;[discriminate|].
unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
Qed.
End QOW.

Module Qanu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Theorem YgvV {F} (s t:state 64 F)rv :
code s=Yi ->eval s YKa=Some(ValWord(n2w 0)) ->
evaluate(YdI,s)=(Some(panSem.Return rv),t) ->
exists entry mid out frame,Ya s(strlit "out")out /\reached YdI s Ycl entry /\
evaluate(Ycl,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,Yj mid frame 208=panSem.Word scratch ->
Yj mid frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->YU8 scratch saved ->YdJH t out scratch rv.
Proof.
intros C Guard E;rewrite(proj2 Ytt)in E.
set(sel:=If YKa create_branch YII).
assert(Route:evaluate(sel,s)=evaluate(YII,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YII,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcE.Yih YII eq_refl _ _ _ Call). }
destruct(YqM _ _ _ _ _ Call)as(vs & p & ls & rt & ret & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycl,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YII in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in *;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in *.
destruct(YbxU post t rv E)as(out & frame & Out & Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached YdI s Ycl entry).
{ rewrite(proj2 Ytt);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycl ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
intros scratch saved S A Sep Align Safe.
exact(YfGa post t out frame scratch saved rv(eq_trans(evaluate_code_invariant _ _ _ _ Exec)C)Out Frame S A Sep Align Safe E).
Qed.
End Qanu.

Module QanP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import Qanu QMi QG Qae QZ.
Import SourceSemantics.
Import HostMemory.
Lemma Ye6l(out frame:word 64) :
w2n out+96<=w2n Yy ->w2n Yy<=w2n frame ->w2n frame+280<=dimword 64 ->
forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w.
Proof.
intros Out Low End i j I J E;pose proof(w2n_lt Yy);apply(f_equal w2n)in E.
cbn[List.In]in I;rewrite !Yq in E by lia;lia.
Qed.
End QanP.

Module QajC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QJX QaY QpH.
Local Opaque create_branch YFH Yua evaluate Yi.
Import QOW QanP Qanu Qae.
Definition Yei8 {F} (s t:state 64 F)out ret body:=
exists entry mid frame,reached YdI s body entry /\evaluate(body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,w2n Yy<=w2n frame ->w2n frame+280<=dimword 64 ->
Yj mid frame 208=panSem.Word scratch ->Yj mid frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->YU8 scratch saved ->YdJH t out scratch ret.
End QajC.

Module QDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import Qft QbD Qap.
Import QcQ QajC.
Definition YfI:=Yh guestFn_frame_open.
Example process_open_site:prefix_target(Yoz(strlit "frame_open"))[]Ycl=
Some(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yax).
Proof. reflexivity. Qed.
Example Y8j:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(YfI,One)).
Proof. vm_compute;reflexivity. Qed.
Example process_decl:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycl,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YfDn {F} root(start s t:state 64 F)tail ret:=
exists body_start last,reached root start tail body_start /\memory body_start=memory s /\
evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Definition Yf0r {F} root(start mid:state 64 F)frame:=
exists entry opened,reached root start YfI entry /\
evaluate(YfI,entry)=(Some(panSem.Return(ValWord frame)),opened) /\
YfDn root start opened mid Yax(ValWord frame).
Lemma YgGU {F} root(start s t:state 64 F)frame:
code start=Yi ->reached root start Ycl s ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->
Yf0r root start t frame.
Proof.
intros C Site Run;destruct(Ygo1 root start s t _ _ _ _ _ _ _(eq_trans(YlG _ _ _ _ Site)C)Site process_open_site Y8j(proj2 child_return_checks)Run)
as(child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists entry,mid;split;[exact Visit|split;[exact Body|exists b,z;auto]].
Qed.
Theorem Yied {F} root(start s t:state 64 F)frame:
code start=Yi ->reached root start creation_body s ->evaluate(creation_body,s)=(Some(panSem.Return(ValWord frame)),t) ->
exists mid,Yf0r root start mid frame /\YfDn root start mid t Yiv(ValWord frame).
Proof.
intros C Site Run;destruct(Ygo1 root start s t _ _ _ _ _ _ _(eq_trans(YlG _ _ _ _ Site)C)Site creation_child_site process_decl creation_returns_child Run)
as(child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists mid;split;[exact(YgGU root start entry mid frame C Visit Body)|exists b,z;auto].
Qed.
End QDD.

Module QabH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG QdH Qmc QcR QbB Qch QaK5 Qaf Qao QaU Qax QfD QaQ Qam QDD.
Definition YaGB(p:prog 64):=match p with
| Seq Skip(Dec k One _(Dec l One _ _))=>bool_decide(k=strlit "msg") && bool_decide(l=strlit "te")
| _=>false end.
Definition Yen0(f:funname):=bool_decide(f=strlit "depth0_prepare").
Definition YcpY(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>Yen0 f|_=>false end.
Example depth_origins:YAm YaGB Yl2 Yen0 /\
YeS YcpY QG.entry_call=[YI7].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma Ylfv {F}(s t:state 64 F)v:evaluate(Yaes,s)=(Some(panSem.Return v),t) ->globals t=globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem YFU {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start YaX en ->YbNy en /\ Yasg(globals en).
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(Ygb _ _ _ D P QG.entry_call start en YaX C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:YcpY p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(Yc9 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(Yks _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(Yks _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(Yks _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(Yks _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
destruct(Yks _ _ _ _ _ G C P8 eq_refl)as(u9 & P9 & X9).
destruct preparation_origins as(_ & Prep & Cont).
destruct(Yks _ _ _ _ _ Prep C P9 eq_refl)as(u10 & P10 & X10).
destruct(Yks _ _ _ _ _ Cont C P10 eq_refl)as(u11 & P11 & X11).
assert(G5:globals s=globals u5)by(unfold Ybeq in X5;inversion X5;subst;reflexivity).
assert(G6:globals u5=globals u6)by(unfold YaZg in X6;inversion X6;subst;reflexivity).
assert(G7:globals u6=globals u7).
{ pose proof(YN _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yaes,One)))by(vm_compute;reflexivity).
unfold Yaer in X7;inversion X7;subst;
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Ylfv _ _ _ H)end. }
assert(G8:globals u7=globals u8)by(inversion X8;subst;reflexivity).
assert(G9:globals u8=globals u9)by(inversion X9;subst;reflexivity).
assert(G10:globals u9=globals u10).
{ unfold Y8Y in X10;inversion X10;subst;match goal with H:evaluate(Skip,_)=(None,_)|-_=>
rewrite evaluate_eqn in H;injection H as <-;reflexivity end. }
change(YbNy s /\ Yasg(globals s));unfold YbNy;rewrite G5,G6,G7,G8,G9,G10.
pose proof(YN _ _ C _ _ P11)as Cu.
unfold YnZ in X11;inversion X11;subst;
match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct En as(vs & Args & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Y8j L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>exact(YamZ st t v Cu H)end.
Qed.
End QabH.

Module QaeG.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QJ Qao Qax Qjb QdH Qj5 Qwu.
Open Scope N_scope.
Definition YeLM f(args:list(exp 64)):=
bool_decide(f=strlit "scratch_release") && negb(YcxO args).
Definition YfOx(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _ =>YeLM f args ||bool_decide(f=strlit "frame_mem_release" \/ f=strlit "mem_init")
|_=>false end.
Example depth_release_check:
forallb(YaE YfOx YbD3)(functions guestAst)=true /\
excludes_site YfOx YbD3 YaX=true /\check_live false YaX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgMb {F}(en s:state 64 F)p args:code en=Yi ->reached YaX en p s ->
YJ p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros C At Here;destruct depth_release_check as(Table & Body & _).
pose proof(YaT _ _ Table _ en _ _ C Body At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
change((true && negb(YcxO args)) || false=false)in Good;
destruct args as[|x[|y tail]];try discriminate Good;destruct x;try discriminate Good;
match goal with k:varkind|-_=>destruct k end;try discriminate Good;
unfold YcxO in Good;destruct(bool_decide _)eqn:Eq in Good;try discriminate Good;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
End QaeG.

Module QU4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd QU QhP Qav QbL Qj5 Qwu QmT Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeuP(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _ =>
bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release")|_=>false end.
Example no_frame_reset:forallb(YaE YeuP YbD3)(functions guestAst)=true /\
excludes_site YeuP YbD3 YaX=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition cursor_keys:=map strlit["frame_mem_ptr";"scratch_ptr"].
Lemma YbPs cap g h:(forall k,List.In k cursor_keys ->FLOOKUP h k=FLOOKUP g k) ->
YdS cap g ->YdS cap h.
Proof. intros Eq(fp & sp & Fp & Sp & O);exists fp,sp;rewrite !Eq by(cbn[cursor_keys List.map List.In];auto);auto. Qed.
Definition YbnW {F}(en:state 64 F)cap lower:=forall st shape tail,
reached YaX en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->
lower<clock st ->YdS cap(globals st).
Lemma YfOy {F}(en:state 64 F)cap lower p s q u:code en=Yi ->
YbnW en cap lower ->reached YaX en p s ->YbYt p s q u ->
YVZ(YdS cap)lower q u.
Proof.
intros C Prior Site(f & args & ls & sh & In & Here & Enter & ->)r t Run Ok Low Ord.
pose proof(YN _ _ C _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold Ycfq in Ex;rewrite D in Ex;pose proof(YbSV _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(YbPs cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YbGq in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YHv)by(right;exact K).
exact(YbUq 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
assert(No:f<>strlit "mem_init" /\ f<>strlit "frame_mem_alloc" /\ f<>strlit "frame_mem_release").
{ destruct no_frame_reset as(Table & Root);pose proof(YaT _ _ Table _ en _ _ C Root Site)as Clean.
clear - Here Clean. destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YeuP]in Clean;
assert(Bad:~(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release"))by
(intro Yes;apply(proj2(bool_decide_spec _))in Yes;congruence);tauto. }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try solve[exfalso;destruct No as(A & B & D0);first[exact(A eq_refl)|exact(B eq_refl)|exact(D0 eq_refl)]].
1,2:apply(YbPs cap(globals s));try exact Ord;
intros k[<-|[<-|[]]];refine(Yvk _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(YdY _ _ _ _ _ _ _ _ YyY Look)as(n & _ & N & ->).
destruct(Yya n(set_locals ls(dec_clock s))t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
destruct Ord as(fp & sp & Fg & Sg & O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as <-;rewrite Fg in Fp;injection Fp as <-;specialize(Room(proj1 O)).
exists fp,(Ypx n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(YdY _ _ _ _ _ _ _ _ Qav.release_lookup Look)as(w & -> & W & ->).
pose proof(YgMb en s p args C Site Here)as ->.
destruct(YeZy YaX en s p _ ls sh w C(proj2(proj2 depth_release_check))Site Here Enter W)
as(st & shape & tail & Mark & Earlier & Frame & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp & sp & Fg & Sg & O);rewrite Sg in Saved;injection Saved as <-.
destruct(Yas6 _ _ _ s t sp v Look Run)as(G & _).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)YVV=Some(ValWord fp));rewrite Frame;exact Fg|auto].
Qed.
End QU4.

Module QVl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbw QN QJ Qaf Qaa QaN QqC QjC QU4 Qdd QqB QdH Qax QiB Qiq Qao Qj5.
Open Scope N_scope.
Definition Ya3K(p:prog 64):=match p with
|DecCall _ _ f _ _|Call _ f _=>existsb(fun g=>bool_decide(f=g))(map strlit["scratch_mark";"compute_jumpdests";"decode_account_from_leaf"])
|_=>false end.
Example depth_observer_excluded:forallb(YaE Ya3K YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_locally_safe:YpF YaX.
Proof. intros k[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Within.
Context {F:Type}(en:state 64 F)(cap lower:N).
Hypothesis Code:code en=Yi.
Hypothesis Prior:YbnW en cap lower.
Lemma YcN9 x:reached YaX en(fst x)(snd x) ->YpF(fst x) ->YVZ(YdS cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbZW YHv(YdS cap)_ lower p s(YN _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply YbPs;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YaiG p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|Writer].
+ exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+ exact(YfOy en cap lower _ _ _ _ Code Prior Site Writer).
Qed.
Lemma Ydrz p s q u:reached YaX en p s ->YpF p ->child_run p s q u ->YVZ(YdS cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YaiG p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|W].
- exact(YcN9(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(YfOy en cap lower _ _ _ _ Code Prior Site W).
Qed.
Lemma Ydry p s q u:reached YaX en p s ->YpF p ->
YdS cap(globals s) ->child_run p s q u ->lower<=clock u ->YdS cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(Ydrz _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(Ydrz _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(Ydrz _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(Ydrz _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YirF: YdS cap(globals en) ->forall p s,reached YaX en p s ->
Ya3K p=true ->lower<=clock s ->YdS cap(globals s).
Proof.
intros Init p s Path Mark Low.
assert(Track:(YpF p /\(lower<=clock s ->YdS cap(globals s))) \/excludes_site Ya3K YlE p=true).
{ clear Mark Low;induction Path.
- left;split;[exact depth_locally_safe|auto].
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(YaiG _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|intro L;apply(Ydry _ _ _ _ Path Safe(Range ltac:(pose proof(YA8 _ _ _ _ H);lia))H L)].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(Yeh Ya3K YlE depth_observer_excluded _ _ _ _ _ _ C Enter(YbnA f In)).
+ right;exact(YDk Ya3K YlE depth_observer_excluded _ _ _ _ C H Closed). }
destruct Track as[(_ & V)|X];[exact(V Low)|].
pose proof(YaT _ _ depth_observer_excluded p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Within.
Theorem YaGC {F}(en s:state 64 F)cap p:code en=Yi ->YdS cap(globals en) ->
reached YaX en p s ->Ya3K p=true ->YdS cap(globals s).
Proof.
intros C Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YirF en cap(clock s)C _ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(YaH _ _ _ _ Visit);lia.
Qed.
End QVl.

Module QaMI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qp3.
Import QqC Qao Qn3 QaZE Qaw Qdw QbL QqB.
Import QjC QiB Qiq.
Import Qax.
Local Opaque Yi guestAst evaluate.
Import Qwj QlA QvJ.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:Yb8L root start lower.
Lemma YgES p s q u:reached root start p s ->YbYt p s q u ->
YVZ Ya2a(lower-1)q u.
Proof.
intros Site(f & args & ls & sh & In & Here & Enter & ->)r t E Ok Low Arena.
pose proof(YN _ _ Code _ _ Site)as C;destruct Enter as(vs & A & L & Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f)in X;[|exact In];unfold Ycfq in X;rewrite D in X.
pose proof(YbSV _ false X _ _ _ E)as Exit.
pose proof(evaluate_clock _ _ _ _ E)as TimeAfter;change(clock t<=clock s-1)in TimeAfter.
refine(YgGJ f vs body ls sh(dec_clock s)t r In Lookup C(eq_trans(YOq _ _ _ _ Site)Base)Arena
(Release p s f args body ls sh Site Here(ex_intro _ vs(conj A(conj L Time)))ltac:(lia)Arena)E _).
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Theorem YkcY x:reached root start(fst x)(snd x) ->YpF(fst x) ->YVZ Ya2a(lower-1)(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YN _ _ Code _ _ Site)as C.
apply(YbZW YHv Ya2a Yg0d(lower-1)p s C Normal).
intros q u Edge;destruct(YaiG p s q u Edge C Normal)as[Safe|W].
- exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YgES _ _ _ _ Site W).
Qed.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:Yb8L root start lower.
Let Valid p(s:state 64 F):=YpF p /\(lower-1<=clock s ->Y7 s).
Let Closed p:=excludes_site heap_observer YlE p=true.
Lemma YdML p s q u:reached root start p s ->YpF p ->child_run p s q u ->
YVZ Ya2a(lower-1)q u.
Proof.
intros Site Pure Edge;destruct(YaiG p s q u Edge(YN _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(YkcY root start lower Code Base Releases(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YgES root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma YkcZ p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower-1<=clock u ->Y7 u).
Proof.
intros Site(Safe & Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YA8 _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YdML _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YdML _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YdML _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YdML _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.

End Reach.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(YaE observer YlE)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:Yb8L root start lower.
Let Valid p(s:state 64 F):=YpF p /\(lower-1<=clock s ->Y7 s).
Let Closed p:=excludes_site observer YlE p=true.
Theorem YjPX:Y7 start ->YpF root ->
forall p s,reached root start p s ->observer p=true ->lower-1<=clock s ->Y7 s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+ destruct(YaiG _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(YkcZ root start lower Code Base Releases _ _ _ _ Path(conj Safe Range)H)].
* right;destruct Writer as(f & args & ls & sh & W & _ & Enter & _).
exact(Yeh observer YlE Excluded _ _ _ _ _ _ C Enter(YbnA f W)).
+ right;exact(YDk observer YlE Excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaT observer YlE Excluded p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Observed.








Local Opaque guestAst Yi evaluate.
End QaMI.
