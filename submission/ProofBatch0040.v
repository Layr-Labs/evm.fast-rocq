From Candidate Require Import ProofBatch0002 ProofBatch0009 ProofBatch0007 ProofBatch0000 ProofBatch0012 ProofBatch0039 ProofBatch0023 ProofBatch0001 ProofBatch0025 ProofBatch0036 ProofBatch0003 ProofBatch0029 ProofBatch0010 ProofBatch0011 ProofBatch0014 ProofBatch0013 ProofBatch0038 ProofBatch0037 ProofBatch0032 ProofBatch0026 ProofBatch0035 ProofBatch0022 ProofBatch0006 ProofBatch0005 ProofBatch0004 ProofBatch0008 ProofBatch0021 ProofBatch0028 ProofBatch0020 ProofBatch0018 ProofBatch0017 ProofBatch0024 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0034.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
Module Qfc.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf Qgj.
Fixpoint checked_frame_control(special:prog 64->bool) (allow:mlstring->bool) (p:prog 64) :=if special p then true else match p with|Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true|Seq a b|If _ a b=>checked_frame_control special allow a&&checked_frame_control special allow b|While _ b|Dec _ _ _ b=>checked_frame_control special allow b|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f|DecCall _ _ f _ b=>allow f&&checked_frame_control special allow b|_=>false end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition YHg p:=forall s t r,reached root start p s ->evaluate(p,s)=(r,t) ->YXt r ->P(Yj s) ->P(Yj t).
Definition Yyp allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->P(Yj s) ->P(Yj t).
Hypothesis Code:code start=Yi.
Lemma Ybl8 g b:YHg b ->YHg(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E Good Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;first[exact(D I Initial)|exact(D Good Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good(D I Initial));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma YNH special allow:Yyp allow -> (forall p,special p=true ->YHg p) ->forall p,checked_frame_control special allow p=true ->YHg p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;try solve[apply Ybl8,IHp,Q].
all:intros st t r R E Good Initial;pose proof(YN _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B Good Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as<- <-;exact(D Good Initial)|];apply(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Initial)|exact(IHp2 B _ _ _ BR E Good Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ _ _ _ _ Q L _ _ v(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact(D Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Env _ _ _ _ _ A L _ _ v(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(D Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good(D Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;exact Initial];destruct(_&&_)%bool;injection E as<- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;exact Initial.
Qed.
End NormalEffects.
End Qfc.
Module QaDx.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qfc Qav.
Local Opaque Yi evaluate.
Section Reach.
Context {F:Type} (mark:prog 64->bool) (allow closure:mlstring->bool) (root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(YaD mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:Yyp root start P allow.
Local Abbreviation check:= (checked_frame_control(fun _=>false)allow).
Lemma Ybl9 target s:check root=true ->P(Yj start) ->reached root start target s ->mark target=true ->P(Yj s).
Proof.
intros Checked Initial Reach Observe.
pose proof(YNH root start P Code(fun _=>false)allow Calls ltac:(intros;discriminate))as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true/\ P(Yj s))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(Yy5 _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Bound].
- destruct(negb _);right;tauto.
- left;eapply YeI;[exact Table|exact C|eassumption|apply Subs].
destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply YeI;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;assumption.
- right;split;[exact Check|]. eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Bound].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Bound). }
destruct Path as[Closed|[_ Safe]];[pose proof(YaR _ _ Table target s target s(YN _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Safe].
Qed.
End Reach.
End QaDx.
Module QJQ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaN Qav.
Local Opaque Yi evaluate.
Fixpoint local_path_check key(callee:funname->bool) (p:prog 64) :=match p with|Dec name _ _ q=>negb(bool_decide(name=key)) &&local_path_check key callee q|Seq a b=>framed key a&&local_path_check key callee a&&local_path_check key callee b|If _ a b=>local_path_check key callee a&&local_path_check key callee b|While _ b=>framed key b&&local_path_check key callee b|DecCall name _ f _ q=>negb(bool_decide(name=key)) &&callee f&&local_path_check key callee q|Call(Some(_,Some _))_ _=>false|Call _ f _=>callee f|_=>true end.
Lemma YblA {F} mark callee key root(start:state 64 F):forallb(YaD mark callee)(functions guestAst)=true ->code start=Yi ->local_path_check key callee root=true ->forall target s,reached root start target s ->mark target=true ->FLOOKUP(locals s)key=FLOOKUP(locals start)key.
Proof.
intros Table Code Checked target s Reach Observe.
assert(Path:excludes_site mark callee target=true \/ (local_path_check key callee target=true/\FLOOKUP(locals s)key=FLOOKUP(locals start)key)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(Yy5 _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn[local_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. rewrite(Ybg _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- left;eapply YeI;[exact Table|exact C|eassumption|].
destruct kind as[[dst[handler|]]|];[discriminate Check|exact Check|exact Check].
- left;eapply YeI;[exact Table|exact C|eassumption|tauto].
- right;split;[tauto|exact Bound].
- right;split;[cbn[local_path_check];apply andb_true_iff;tauto|].
rewrite(Ybg _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaR _ _ Table target s target s(YN _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.
End QJQ.
Module Qok.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qav Qkb.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QJQ Ql1 Qu5.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition YblB(p:prog 64) :=match p with|Call(Some(None,None))f(Var Local k::_) =>bool_decide(f=strlit "htab_set" /\ k=strlit "dst") |_=>false end.
Definition YblC:=Eval vm_compute in grow_preparation 18[strlit "htab_item";strlit "htab_set"].
Definition YblD f:=existsb(fun g=>bool_decide(f=g))YblC.
Example union_local_checked:forallb(YaD YblB YblD)(functions guestAst)=true/\ local_path_check(strlit "dst")YblD union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example union_decl:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End Qok.
Module QmI.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import Qfc.
Import string.
Import QaDx Qok Qef.
Definition YblE(f:mlstring) :=bool_decide(f=strlit "htab_item" \/f=strlit "htab_set").
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi.
Section Union.
Context {F:Type} (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Write:forall entry finish v,reached union_body start setter entry ->evaluate(setter,entry)=(Some(panSem.Return v),finish) ->P(Yj entry)->P(Yj finish).
Lemma YblF:Yyp union_body start P YblE.
Proof.
intros f vs p ls rt Allow Lookup s t v Site Run Initial.
apply bool_decide_spec in Allow as[->| ->].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item).
exact(YNH union_body start P Code(fun _=>false) (fun _=>false)ltac:(intros ff vv pp ll rr H;discriminate H)ltac:(intros p H;discriminate H)item_body eq_refl s t _ Site Run I Initial).
- lookup_merge_table_body Lookup(Yh guestFn_htab_set). exact(Write _ _ _ Site Run Initial).
Qed.
Theorem YblG p s:P(Yj start) ->reached union_body start p s ->YblB p=true ->P(Yj s).
Proof.
assert(Subs:forall f,YblE f=true ->YblD f=true).
{ intros f H;apply bool_decide_spec in H as[->| ->];vm_compute;reflexivity. }
apply(Ybl9 YblB YblE YblD union_body start P(proj1 union_local_checked)Subs Code YblF p s eq_refl).
Qed.
Theorem YblH t v:evaluate(union_body,start)=(Some(panSem.Return v),t) ->P(Yj start)->P(Yj t).
Proof.
intros Run Initial;exact(YNH union_body start P Code(fun _=>false)YblE YblF ltac:(intros p H;discriminate H)union_body eq_refl start t _(reached_root _ _)Run I Initial).
Qed.
End Union.
End QmI.
Module Qpi.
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
Import QN QT QU QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type} (start:state 64 F) (tab:word 64).
Hypothesis M:mapped start.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Args:forall s,reached union_body start setter s ->exists key value,Ya s(strlit "t")tab/\ Ya s(strlit "key")key/\ Ya s(strlit "value")value/\ w2n key+32+7<=w2n tab.
End Union.
End Qpi.
Module QVb.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qok Qef Qkl Qaq QcT QJQ QU.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YblI:list(exp 64):=[Var Local(strlit "dst");RField 1(Var Local(strlit "s"));RField 2(Var Local(strlit "s"))].
Definition YJA:prog 64:=Call(Some(None,None))(strlit "htab_set")YblI.
Definition YblJ(xs:list(exp 64)):=match xs with|[Var Local d;RField i(Var Local x);RField j(Var Local y)] =>bool_decide(d=strlit "dst" /\ i=1/\ x=strlit "s" /\ j=2/\ y=strlit "s") |_=>false end.
Lemma YblK xs:YblJ xs=true ->xs=YblI.
Proof.
destruct xs as[|a[|b[|c[|z zs]]]];try discriminate;destruct a;try discriminate;destruct v;try discriminate;destruct b;try discriminate;destruct b;try discriminate;destruct v;try discriminate;destruct c;try discriminate;destruct c;try discriminate;destruct v;try discriminate.
cbn[YblJ];intro H;apply bool_decide_spec in H as[-> [-> [-> [-> ->]]]];reflexivity.
Qed.
Definition YblL(p:prog 64):=match p with|Call(Some(None,None))f xs=>YJi f&&negb(YblJ xs) |Call _ f _|DecCall _ _ f _ _=>YJi f|_=>false end.
Example union_set_arguments_checked:forallb(YaD YblL YblD)(functions guestAst)=true/\ excludes_site YblL YblD union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YblM p args:YJ p(strlit "htab_set")args ->YblL p=false ->p=YJA/\ args=YblI.
Proof.
destruct p;cbn[YJ];try contradiction;intros[-> ->]Safe.
- destruct o as[[[[k nm]|][h|]]|];cbn[YblL YJi]in Safe;try discriminate Safe.
change(negb(YblJ args)=false)in Safe.
apply negb_false_iff,YblK in Safe;subst;auto.
- discriminate Safe.
Qed.
Local Opaque evaluate Yi.
Theorem YblN {F} (start entry:state 64 F)tab:code start=Yi ->Ya start(strlit "dst")tab ->reached union_body start setter entry ->exists caller key val,reached union_body start YJA caller/\ Ya entry(strlit "t")tab/\Ya entry(strlit "key")key/\Ya entry(strlit "value")val/\ eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\ Yj entry=Yj caller.
Proof.
intros Code Dst Reach.
destruct(Ygm YGh(fun _=>false)YJi(proj1 setter_incoming_checked) (proj2 setter_incoming_checked)union_body start entry setter Code eq_refl eq_refl Reach eq_refl)as(site&caller&At&Edge& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(YblM site args Here(YaR _ _(proj1 union_set_arguments_checked)_ _ _ _ Code(proj2 union_set_arguments_checked)At))as[-> ->].
pose proof(YblA YblB YblD(strlit "dst")union_body start(proj1 union_local_checked)Code(proj2 union_local_checked)_ _ At eq_refl)as Pres.
destruct Enter as(vals&Args&Lookup&Clock);rewrite(YN _ _ Code _ _ At)in Lookup.
destruct(Y2u vals ls rt Lookup)as(d&key&val& -> &T&K&V).
assert(D:eval caller(Var Local(strlit "dst"))=Some(ValWord tab)).
{ change(FLOOKUP(locals caller)(strlit "dst")=Some(ValWord tab));rewrite Pres;exact Dst. }
cbn[YblI extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval caller(RField 1(Var Local(strlit "s"))))eqn:Key;[|discriminate Args].
destruct(eval caller(RField 2(Var Local(strlit "s"))))eqn:Val;[|discriminate Args].
cbn in Args;injection Args as<- -> ->. exists caller,key,val;repeat split;assumption.
Qed.
End QVb.
Module QaDy.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qef QcT QaX QG QaW QY.
Fixpoint scope_route(ds:list lexical_edge)(mark:prog 64->bool)(scope:prog 64):Prop:=match ds with[]=>True|_::rest=>let m:=YLk rest mark in excludes_site(Yiw m(YjT m))(fun _=>true)scope=true/\m scope=false/\ scope_route rest mark scope end.
Theorem YblO {F} ds mark body goal scope(initial start last:state 64 F):unique_route ds mark body goal ->scope_route ds mark scope ->code initial=Yi ->reached QG.entry_call initial scope start ->reached scope start goal last ->exists entry,reached scope start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Scope C Enter R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(((D&P) &Only&_&_) &Tail).
destruct Scope as(Allowed&Off&Rest).
destruct(IH b Tail Rest C Enter R)as(u&At&Steps).
pose proof(YN _ _ C _ _ Enter)as Code.
destruct(Ygm _ _ _ D P scope start u b Code Allowed Off At(YbRI _ _ _ _ Tail))as(parent&x&Site&Run& [Match|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Enter Site)Match)as In.
rewrite Only in In;destruct In as[<-|[]]. exists x;split;[exact Site|exists b,u;auto].
Qed.
End QaDy.
Module QaDz.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import string.
Import Qef Qkl QVb QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Definition YCg:=match Yh guestFn_htab_union_into with|Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YblP:=[binding_tail;seq_first;conditional_yes].
Definition YblQ(p:prog 64):=match p with|Call(Some(None,None))f args=>YJi f&&YblJ args|_=>false end.
Example item_write_route:unique_route YblP YblQ YCg YJA.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YNY:=match YCg with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition item_if:=match YNY with Seq b _=>b|_=>Skip end.
Definition item_guard:=match item_if with If g _ _=>g|_=>Const(n2w 0)end.
Definition YblR:=match YNY with Seq _ a=>a|_=>Skip end.
Lemma YblS:YCg=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item") [Var Local(strlit "src");Var Local(strlit "i")]YNY.
Proof. reflexivity. Qed.
Lemma YblT:YNY=Seq item_if YblR.
Proof. reflexivity. Qed.
Lemma guard_shape:item_if=If item_guard YJA Skip.
Proof. reflexivity. Qed.
Example item_decl:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import QaDy.
Theorem YblU {F} scope(initial start caller:state 64 F)key:code initial=Yi ->reached QG.entry_call initial scope start ->scope_route YblP YblQ scope ->reached scope start YJA caller ->eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->exists x entry finish ret, (exists ls rt,QJ.entry_call x(strlit "htab_item") [Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt/\ entry=set_locals ls(dec_clock x)) /\ reached scope start YCg x/\ reached scope start item_body entry/\ evaluate(item_body,entry)=(Some(panSem.Return ret),finish) /\ caller=set_var(strlit "s")ret(set_locals(locals x)finish) /\ (exists flag,eval caller item_guard=Some(ValWord flag) /\ flag<>n2w 0).
Proof.
intros C0 Entered Scope At Key;pose proof(YN _ _ C0 _ _ Entered)as Code.
destruct(YblO _ _ _ _ _ _ _ _ item_write_route Scope C0 Entered At)as(x&X&p&y&A&Bind&q&z&B&SeqStep&u&last&C&IfStep&Id&End).
change(Some YNY=Some p)in A;injection A as<-.
change(Some item_if=Some q)in B;injection B as<-.
change(Some YJA=Some u)in C;injection C as<-;subst last.
rewrite guard_shape in IfStep;inversion IfStep;subst.
rewrite YblT in SeqStep;inversion SeqStep;subst.
rewrite YblS in Bind;inversion Bind;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YN _ _ Code _ _ X),item_decl in Look;destruct(_&&_)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Enter;destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YN _ _ Code _ _ X),item_decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eq EqLs EqSh;subst body|discriminate Look]end.
exists x,(set_locals ls(dec_clock x)),u,val;split;[do 2 eexists;split;[exact Enter|reflexivity]|].
split;[exact X|split;[eapply reached_child;[exact X|rewrite YblS;eapply bound_run;exact Enter]|]].
split;[exact H9|split;[reflexivity|exists w;split;[exact H5|]]].
intro Z;subst w;discriminate H4.
Qed.
End QaDz.
Module Q86.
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
Import QU QN QT Qab Qe6 QaL Qbg Qt2 Qa1 Qjj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Definition YblV:=match item_body with Seq _ q=>q|_=>Skip end.
Definition YblW:exp 64:=Op Add[Ye9 48;Panop Mul[Var Local(strlit "ordinal");Const(n2w 8)]].
Lemma YblX {F} (s:state 64 F)tab ord index leaf:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 48 ord ->memory s(Yf8 ord index)=Word leaf ->forall v,eval s(panLang.Load One YblW)=Some v ->v=ValWord leaf.
Proof.
intros T I[D O]Cell v L.
pose proof(YdB s tab 48 ord T D O)as Read.
assert(A:eval s YblW=Some(ValWord(Yf8 ord index))).
{ unfold YblW;cbn[eval extra.OPT_MMAP];rewrite Read,I.
change(Some(ValWord(ord+((index*n2w 8)+n2w 0))%w)=Some(ValWord(Yf8 ord index)));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite Cell in L;injection L as<-;reflexivity|discriminate L].
Qed.
Theorem YblY {F} (s t:state 64 F)tab keys stride ord index leaf ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 32 keys ->Yan s tab 8 stride ->Yan s tab 48 ord ->memory s(Yf8 ord index)=Word leaf ->evaluate(YblV,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);ValWord(keys+leaf*stride)%w;v].
Proof.
intros T I[KD KC] [SD SC]O Cell Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl&u&L&E& ->).
change(eval s(panLang.Load One YblW)=Some vl)in L.
pose proof(YblX _ _ _ _ _ T I O Cell vl L)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in*.
assert(Ta:Ya a(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs&u2&S&E2& ->).
change(eval a(Ye9 8)=Some vs)in S.
rewrite(YdB a tab 8 stride Ta SD SC)in S;injection S as<-.
set(b:=set_var(strlit "stride")(ValWord stride)a)in*.
assert(Tb:Ya b(strlit "t")tab)by(apply Yat;[discriminate|exact Ta]).
assert(Lb:Ya b(strlit "leaf")leaf)by(apply Yat;[discriminate|apply YaS]).
assert(Sb:Ya b(strlit "stride")stride)by apply YaS.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk&u3&K&E3& ->).
change(eval b(Op Add[Ye9 32;Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]])=Some vk)in K.
cbn[eval extra.OPT_MMAP]in K;rewrite(YdB b tab 32 keys Tb KD KC),Lb,Sb in K.
change(Some(ValWord(keys+((leaf*stride)+n2w 0))%w)=Some vk)in K;rewrite(proj1 WORD_ADD_0)in K;injection K as<-.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v&u4&V&R& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
exists v;reflexivity.
Qed.
Definition YblZ:=Cmp NotLower(Var Local(strlit "ordinal")) (Ye9 24).
Definition empty_item:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)].
Definition Ybla:prog 64:=panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]).
Theorem Yblb {F} (s t:state 64 F)tab index count ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 24 count ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/ (w2n index<w2n count/\evaluate(YblV,s)=(Some(panSem.Return ret),t)).
Proof.
intros T I[D C]E;change(evaluate(Seq(If YblZ Ybla Skip)YblV,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
unfold YblZ in E;cbn[evaluate_body eval]in E;rewrite I,(YdB _ _ _ _ T D C)in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n index)(w2n count))as[In|Out];cbn[negb]in E.
- change(evaluate(YblV,s)=(Some(panSem.Return ret),t))in E||idtac.
rewrite ?(evaluate_eqn Skip)in E;right;auto.
- change(evaluate(Ybla,s)=(Some(panSem.Return ret),t))in E||idtac.
rewrite ?(evaluate_eqn Ybla)in E;cbn[Ybla evaluate_body eval extra.OPT_MMAP]in E.
change((Some(panSem.Return empty_item),empty_locals s)=(Some(panSem.Return ret),t))in E.
injection E as<- _;left;reflexivity.
Qed.
End Q86.
Module Qpj.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import Qav.
Import string.
Import Qok Qef Qkl QJQ QU.
Import list.
Import asm.
Import QbX QaDz QaDy QVb QG Q86.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition Yblc(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "htab_item")|_=>false end.
Example item_scope_layout:scope_route YblP YblQ union_body/\ forallb(YaD Yblc YblD)(functions guestAst)=true/\ local_path_check(strlit "src")YblD union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Ybld {F} (x:state 64 F)ls rt src:code x=Yi ->Ya x(strlit "src")src ->QJ.entry_call x(strlit "htab_item") [Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt ->exists i,FLOOKUP ls(strlit "t")=Some(ValWord src) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C Src(vals&Args&Look&Clock);cbn[extra.OPT_MMAP eval]in Args;rewrite Src in Args.
destruct(FLOOKUP(locals x)(strlit "i"))as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_&&_)%bool eqn:Good in Look;[|discriminate Look].
injection Look as<- <-;apply andb_true_iff in Good as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of v|- _=>destruct(YfI v(eq_sym H))as(i& ->)end.
eexists;split;reflexivity.
Qed.
End Qpj.
Module QoC.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import string.
Import Qok Qef Qkl QJQ QU.
Import list.
Import asm.
Import QbX QaDz QVb QG Q86.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qpj Qe6 QaL.
Local Opaque evaluate Yi.
Definition Yble {F} (s:state 64 F)tab(accept:word 64 ->Prop) :=exists count,Yan s tab 24 count/\ forall index,w2n index<w2n count ->exists keys stride ord leaf,Yan s tab 32 keys/\Yan s tab 8 stride/\ Yan s tab 48 ord/\memory s(Yf8 ord index)=Word leaf/\accept(keys+leaf*stride)%w.
Theorem Yblf {F}(s t:state 64 F)tab index accept ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yble s tab accept ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;value] /\ accept key.
Proof.
intros T I(count&C&Rows)Run;destruct(Yblb _ _ _ _ _ _ T I C Run)as[E|(In&Body)]; [now left|right]. destruct(Rows index In)as(keys&stride&ord&leaf&K&S&O&Read&Fits).
destruct(YblY _ _ _ _ _ _ _ _ _ T I K S O Read Body)as(v&E).
do 2 eexists;split;[exact E|exact Fits].
Qed.
Theorem Yblg {F}(initial start entry:state 64 F)src dst accept:code initial=Yi ->reached QG.entry_call initial union_body start ->Ya start(strlit "src")src ->Ya start(strlit "dst")dst ->reached union_body start setter entry ->Yble entry src accept ->exists key value,Ya entry(strlit "t")dst/\Ya entry(strlit "key")key/\ Ya entry(strlit "value")value/\ accept key.
Proof.
intros C Scope Src Dst At Placed;pose proof(YN _ _ C _ _ Scope)as Code.
destruct(YblN start entry dst Code Dst At)as(caller&key&value&Site&T&K&V&Project&Frame).
destruct(YblU _ initial start caller key C Scope(proj1 item_scope_layout)Site Project)as(x&en&finish&ret& (ls&rt&Enter& ->) &X&En&Run& -> &flag&Flag&Nonzero).
pose proof(YblA Yblc YblD(strlit "src")union_body start(proj1(proj2 item_scope_layout))Code(proj2(proj2 item_scope_layout))YCg x X eq_refl)as Eq.
assert(Sx:Ya x(strlit "src")src)by(unfold Ya;rewrite Eq;exact Src).
destruct(Ybld x ls rt src(YN _ _ Code _ _ X)Sx Enter)as(i&Tab&Ord).
pose proof(YCM(fun s:state 64 F=>s)(fun _=>false)ltac:(intros f H;discriminate H)item_body eq_refl _ _ _(YN _ _ Code _ _ En)Run)as Fr.
assert(P:Yble(set_locals ls(dec_clock x))src accept).
{ change(Yble(Yj(set_locals ls(dec_clock x)))src accept).
change(Yble(Yj entry)src accept)in Placed.
rewrite Frame in Placed;change(Yble(Yj finish)src accept)in Placed.
rewrite<-Fr;exact Placed. }
destruct(Yblf(set_locals ls(dec_clock x))finish src i accept ret Tab Ord P Run)as[->|(other&v& -> &Fits)].
- change(eval(set_var(strlit "s")empty_item(set_locals(locals x)finish)) (Cmp NotEqual(RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)))=Some(ValWord flag))in Flag;cbn[eval set_var set_locals locals empty_item]in Flag;rewrite FLOOKUP_UPDATE in Flag.
injection Flag as<-;exfalso;apply Nonzero;reflexivity.
- cbn[eval set_var set_locals locals]in Project;rewrite FLOOKUP_UPDATE in Project;injection Project as<-.
exists other,value;repeat split;assumption.
Qed.
End QoC.
Module QaE0.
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
Import QN QT QU QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type} (initial start:state 64 F) (src dst:word 64).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
End Union.
End QaE0.
Module QaE1.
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
Import QU Qtu Qd1 QZ QiF Qad QN QT Qa7 Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QpR Qe6 Qly QaBd QaBe.
Theorem Yblh {F} (s t:state 64 F)tab heap old cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZ5 s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yl s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->exists nodes,Yl t tab 48=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\ forall i,w2n i<=cap ->memory t(Yf8 nodes i)=memory s(Yf8 old i).
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Old Al Lo Hi Fit Large E;unfold Yub in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Ybaz entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
Lemma Ybli {F} (s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZ5 s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->Yl t tab 56=Yl s tab 56.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yub in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Ybb0 entry u tab heap cap stride 56 _ eq_refl C eq_refl Hp Low Lim D Cap Ds S Fit Large R).
Qed.
End QaE1.
Module QaE2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qa1 Qjj QdH QZ QcL.
Import asm.
Import QmZ Qfg Qbg QaP Qf0 QpE QJ.
Import alignment.
Import QU Qtu Qd1 Qjj QZ Qae QiF Qaa Qad Qa1 QaA QN QT Qt2 Qa7 Qbg QaZ Qap Qbe QpR QaBV Qfg QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBV.
Import Parameters SourceSemantics.
Import Qae Qaa QpR Qe6 QaL Qly QeE QqT QaBA QaDn QaBV QaE1 Qm8.
Theorem Yblj {F} (s t:state 64 F)tab heap old order idx cap stride ret:code s=Yi ->Ynf tab old order cap ->Yl s tab 40=Word old ->Yl s tab 48=Word order ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Yl t tab 40=Word nodes/\Yl t tab 48=Word ord/\ aligned 3 nodes/\aligned 3 ord/\w2n heap<=w2n nodes/\Ynf tab nodes ord(2*cap) /\ Yl t tab 56=Yl s tab 56/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(Yb6 nodes i(n2w(8*lane)))=memory s(Yb6 old i(n2w(8*lane)))) /\forall j,w2n j<=cap ->memory t(Yf8 ord j)=memory s(Yf8 order j).
Proof.
intros Code R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run.
pose proof R as(Lo&NR&OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(YdB _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(unfold one;cbn[YHJ eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaYy _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye9 64)=Some n)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdO _ _ _ _ _(fun a b r R=>QcL.YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:YZ5 two tab heap cap stride)by(unfold YZ5;auto).
assert(Test:eval two YzQ=Some(ValWord(n2w 1))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yub,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Guard));exact T2).
pose proof(Yac4 two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yl u tab 64=Yl two tab 64)in K.
assert(Slot:Yan u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbZH two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&R2&_&_&_&NP&OP) &_) &_).
destruct(YbkP two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(copied&Ptr&AN&Above&Copy).
destruct(Yblh two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(slots&OPtr&AOrd&_&OrdCopy).
rewrite NP in Ptr;injection Ptr as<-;rewrite OP in OPtr;injection OPtr as<-.
pose proof R2 as(Lo2&NR2&OR2).
pose proof(YbkO u finish tab idx ret Tu Slot End)as Keep.
assert(Header:forall f,f<64 ->Yl finish tab f=Yl u tab f).
{ intros f SmallF;unfold Yl;apply Keep;intro Eq;apply YdI in Eq;[lia|change(f<18446744073709551616);lia|reflexivity]. }
exists nodes,ord;split;[change(Yl finish tab 40=Word nodes);rewrite Header by lia;exact NP|].
split;[change(Yl finish tab 48=Word ord);rewrite Header by lia;exact OP|].
split;[exact AN|split;[exact AOrd|split;[exact Above|split;[exact R2|]]]].
split;[change(Yl finish tab 56=Yl two tab 56);rewrite Header by lia;exact(Ybli two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)|split].
- intros i lane I L;change(memory finish(Yb6 nodes i(n2w(8*lane)))=memory two(Yb6 old i(n2w(8*lane)))).
rewrite Keep;[exact(Copy i lane I L)|intro Eq;apply(f_equal w2n)in Eq;rewrite YbaZ,!Yq in Eq by(pose proof(w2n_lt ord);lia);lia].
- intros j J;change(memory finish(Yf8 ord j)=memory two(Yf8 order j)).
rewrite Keep;[exact(OrdCopy j J)|intro Eq;apply(f_equal w2n)in Eq;rewrite(YPT ord j(2*cap)OR2 ltac:(lia)),Yq in Eq by(pose proof(w2n_lt nodes);lia);lia].
Qed.
End QaE2.
Module QaE3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab QdH QZ.
Import asm.
Import QmZ Qfg Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QQ QZ Qae QiF Qaa Qad QN QT Qa7 Qbg QaZ Qap Qbe QaBV Qfg QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBV.
Import Parameters SourceSemantics.
Import QHE QaBa Qae QlW QQ Qaa Q8N Qe6 Q4a Q30.
Theorem Yblk {F} (s t:state 64 F)tab old prior nodes order root bytes pos nl cap live tag p n d:mapped t ->sourceBase<=w2n nodes ->aligned 3 nodes ->Ynf tab nodes order(2*cap) ->memaddrs t=memaddrs s ->Yl t tab 56=Yl s tab 56 -> (forall i k,w2n i<=cap ->k<4 ->memory t(Yb6 nodes i(n2w(8*k)))=memory s(Yb6 old i(n2w(8*k)))) -> (forall j,w2n j<=cap ->memory t(Yf8 order j)=memory s(Yf8 prior j)) ->w2n nl<=cap ->w2n(pos+n2w 1)%w<=cap ->YLD s tab old prior root bytes pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->YLD t tab nodes order root bytes pos nl(2*cap)live tag/\insertion_parent live tag(Ymz t nodes)root d p n.
Proof.
intros M Base Al(Lo&NR&OR)Dom H Copy OC BL Count((D&Root) &Tree& (Tag&DT) &Back&Entries)Par.
change(w2n Yy)with 2952790016 in OR;pose proof Tree as(_&_&B&_).
assert(Domain:forall i k,w2n i<=cap ->k<4 ->memaddrs t(Yb6 nodes i(n2w(8*k)))).
{ intros i k Ix K;rewrite(proj2 M);apply Y7L;rewrite YbaZ.
- rewrite Yq by(pose proof(w2n_lt order);lia);lia.
- rewrite Yq by(pose proof(w2n_lt order);lia);change(w2n nodes+8*(4*w2n i+k)<2952790016);lia.
- apply aligned_iff;rewrite Yq by(pose proof(w2n_lt order);lia).
apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+8*(4*w2n i+k))mod 8=0);lia. }
assert(Tr:YLx t nodes root(bytes*n2w 8)%w cap live tag).
{ apply(Ybak s t old nodes root _ cap live tag Tree).
intros i off L In;assert(Ix:w2n i<=cap)by exact(B i L).
assert(Lane:exists k,off=8*k/\ k<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(k& -> &K);split;[exact(Copy i k Ix K)|intros _;exact(Domain i k Ix K)]. }
split.
- split;[split;[rewrite Dom;exact D|rewrite H;exact Root]|split].
+destruct Tr as(O&Top&Bound&Parents);split;[exact O|split;[exact Top|split]].
*intros i L;specialize(Bound i L);lia.
*intros i L Leaf;destruct(Parents i L Leaf)as(Ord&Parent);split;[lia|].
intros Diff;destruct(Parent Diff)as(V&Internal&Grand);split;[exact V|split;[exact Internal|lia]].
+split;[split;[unfold YfZ;change 24 with(8*3);rewrite Copy by lia;exact Tag|exact(Domain nl 3 BL ltac:(lia))]|].
split;[unfold YfZ;change 16 with(8*2);rewrite Copy by lia;exact Back|].
intros j J;destruct(Entries j J)as(i&Val&L);exists i;split;[rewrite OC by lia;exact Val|exact L].
- destruct Par as[R|(V&Cut&Edge)];[left;exact R|right;split;[exact V|split;[exact Cut|]]].
pose proof(Copy p 1(B p V)ltac:(lia))as Left;pose proof(Copy p 2(B p V)ltac:(lia))as Right.
change(8*1)with 8 in Left;change(8*2)with 16 in Right;unfold Ymz,YfZ in*;rewrite Left,Right;exact Edge.
Qed.
End QaE3.
Module QaE4.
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
Import QU Qd1 QQ Qae QiF Qad QN QT Qa7 Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QpR QeE QaBA Qr4 QdQ QaE2 QaE3 Q8N Q4a Q30.
Theorem Ybll {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YdN t tab heap nodes ord count size stride(2*cap) /\ YLD t tab nodes ord root(n2w size)pos nl(2*cap)live tag/\insertion_parent live tag(Ymz t nodes)root d p n.
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End[Greater Bound]BL Fit Large Run.
destruct Lay as(R&KLo&KEnd&P&Width&Len&Str&K&N&Count&O).
pose proof R as(Lo&NR&OR).
destruct(Yblj s t tab heap old order idx cap stride ret(proj1 M)R(proj2 N) (proj2 O)T Head Hp Lim Al AO End Greater Fit Large Run)as(nn&oo&PN&PO&AN&_&Above&R2&Root&Copy&OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Yblk s t tab old order nn oo root(n2w size)pos nl cap live tag p n d(YI _ _ _ _ Run M)ltac:(lia)AN R2 Dom Root Copy OC BL P Stage Par)as(Stage2&Par2).
assert(Slots:YacY s tab size count).
{ split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n Yy)with 2952790016 in Lim.
destruct(YbZJ s t tab heap idx size stride count cap ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Slots(conj Greater Bound)ltac:(lia)Width ltac:(change(dimword 64)with 18446744073709551616;nia)Run)as(nodes&ord&stop&Layout&_).
pose proof Layout as(_&_&_&_&_&_&_&_& [_ Node] &_& [_ Order]).
rewrite Node in PN;injection PN as<-;rewrite Order in PO;injection PO as<-.
split;[exact(proj1(YacC s t tab heap idx cap stride ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run))|exists nodes,ord;auto].
Qed.
End QaE4.
Module QaE5.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QdH.
Import Q6R Qiy Qab.
Import Q8B QnW QpY QaCI.
Lemma Yblm {F G}(s:state 64 F)(t:state 64 G)old nodes bits live tag stored copied n witness d nl key side:YpQ s old bits live tag ->YpQ t nodes bits live tag ->live n ->w2n d<w2n bits ->link_frame s t old nodes bits live tag -> (forall i q,(live i \/i=nl) ->w2n q<w2n bits ->Ydj t(copied i)q=Ydj s(stored i)q) ->Ydj t key d=Ydj s key d ->YWu s old bits live tag stored n witness d nl key side ->YWu t nodes bits live tag copied n witness d nl key side.
Proof.
intros Old New Sub Small Links Stable External(Facts&Query&Copied&Prior).
pose proof(YbcJ s t old nodes bits live tag stored copied n witness d side Old New Sub Small Links(fun i q L _ B=>Stable i q(or_introl L)B)Facts)as Part.
destruct Facts as(Path&_).
assert(Witness:live witness)by(exact(proj1(Ybbn s s old old bits live tag Old n witness ltac:(intros i b _ _;reflexivity)Path Sub))).
split;[exact Part|split;[exact(eq_trans External Query)|split]].
- rewrite(Stable nl d(or_intror eq_refl)Small);exact Copied.
- intros q Before;rewrite(Stable nl q(or_intror eq_refl)ltac:(lia)),(Stable witness q(or_introl Witness)ltac:(lia));exact(Prior q Before).
Qed.
End QaE5.
Module QaE6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qa1 Qjj QdH QZ QcL.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qtu Qd1 QQ Qjj QZ Qae QiF Qaa Qad Qa1 QaA QN QT Qt2 Qa7 Qbg QaZ Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QpR QaL Qly QeE QqT QaBA QaDn Q7T QnD QaDl QaB0 QnW.
Lemma Ybln(tab heap nodes:word 64)cap stride size(i q:word 64):w2n tab+88<=w2n heap ->w2n heap+(2*cap+1)*stride<=w2n nodes ->size<=stride ->w2n i<=cap ->w2n q<size*8 ->byte_align(slot_address heap i stride+n2w(w2n q/8))%w<>(tab+n2w 64)%w.
Proof.
intros Low End Width Bound Q Eq;set(j:=w2n q/8)in*;assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
pose proof(w2n_lt nodes)as Limit.
assert(Slot:w2n(slot_address heap i stride)=w2n heap+w2n i*stride)by(unfold slot_address;apply YA7;nia).
apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n(slot_address heap i stride+n2w j)%w)with(w2n(byte_offset(slot_address heap i stride)j))in Eq.
rewrite YA7 in Eq by nia;rewrite Slot,(Yq tab 64)in Eq by lia;change((w2n heap+w2n i*stride+j)/8*8=w2n tab+64)in Eq;lia.
Qed.
Lemma Yblo {F}(s t:state 64 F)tab heap keys cap stride lanes size:stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->YZ5 s tab heap cap stride ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yy ->aligned 3 keys ->aligned 3 heap ->Yl s tab 32=Word keys ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->forall i q,w2n i<=cap ->w2n q<size*8 ->Ydj t(slot_address heap i stride)q=Ydj s(slot_address keys i stride)q.
Proof.
intros Str Width M T(Hp&Dc&Cap&Ds&St)Base Low SrcEnd Lim Ak Ah Keys Fit Large E;pose proof(proj1 M)as Code.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
exact(YbkK en mid tab heap keys cap stride lanes size ret Str Width M eq_refl Hp Base Low SrcEnd Lim Ak Ah Dc Cap Ds St Keys Fit Large Body).
Qed.
Theorem Yblp {F}(s t:state 64 F)tab heap keys idx cap stride lanes size ret:stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yy ->aligned 3 keys ->aligned 3 heap ->Yl s tab 32=Word keys ->cap<w2n idx ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall i q,w2n i<=cap ->w2n q<size*8 ->Ydj t(slot_address heap i stride)q=Ydj s(slot_address keys i stride)q.
Proof.
intros Str Width M T Head Hp Base Header SrcEnd Lim Ak Ah Keys Grow Fit Large Run;pose proof(proj1 M)as Code.
assert(Low:w2n tab+88<=w2n heap)by lia;assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(YdB _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(unfold one;cbn[YHJ eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaYy _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye9 64)=Some n)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdO _ _ _ _ _(fun a b r R=>QcL.YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:YZ5 two tab heap cap stride)by(unfold YZ5;auto).
assert(Test:eval two YzQ=Some(ValWord(n2w 1))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yub,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Guard));exact T2).
pose proof(Yac4 two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yl u tab 64=Yl two tab 64)in K.
assert(Slot:Yan u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbZH two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&_&_&KeyEnd&_) &_) &_).
pose proof(Yblo two u tab heap keys cap stride lanes size Str Width M T2 H Base Header SrcEnd Lim Ak Ah Keys Fit Large Guard)as Copied.
intros i q I Q;transitivity(Ydj u(slot_address heap i stride)q);[|exact(Copied i q I Q)].
change(Ydj finish(slot_address heap i stride)q=Ydj u(slot_address heap i stride)q).
unfold Ydj;f_equal;apply(YbYn _ _ _ _ _ End);apply(YbkO u finish tab idx ret Tu Slot End).
apply(Ybln tab heap nodes cap stride size i q Low KeyEnd Width I Q).
Qed.
End QaE6.
Module QcH.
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
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qd1 Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae Qaa QpR QeE QnW QaB0 Q7T QaQ QaDp QaDo QHF.
Definition YcI(key:word 64)(size:N):footprint:=fun a=>exists j,j<size/\a=byte_align(byte_offset key j).
Definition Yblq(tab heap key:word 64)(size:N):=forall a,YcI key size a ->w2n a+8<=w2n heap/\Yxq a tab 88.
Lemma YoW key size j:w2n key+size<=dimword 64 ->j<size ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8.
Proof. intros;unfold byte_align;rewrite w2n_align,YA7 by lia;reflexivity. Qed.
Lemma Yblr(tab heap key:word 64)size:w2n key+size+7<=w2n tab ->w2n tab<=w2n heap ->Yblq tab heap key size.
Proof.
intros B H a(j&J& ->);rewrite(YoW key size j)by(pose proof(w2n_lt tab);lia).
unfold Yxq;rewrite(YoW key size j)by(pose proof(w2n_lt tab);lia).
split;[lia|left;lia].
Qed.
Lemma Ybls {F}(s t:state 64 F)tab heap cap stride next ret key size d:code s=Yi ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->Yblq tab heap key size ->w2n d/8<size ->Ydj t key d=Ydj s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run Foot J.
unfold Ydj;f_equal;apply(YbYn _ _ _ _ _ Run).
apply(YbkT s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run).
all:destruct(Foot(byte_align(byte_offset key(w2n d/8)))(ex_intro _(w2n d/8)(conj J eq_refl)))as(Below&Apart).
- exact Below.
- intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(unfold YIr in O;pose proof(w2n_lt heap);intuition subst;lia).
unfold YIr in O;unfold Yxq in Apart;change(w2n(byte_align(byte_offset key(w2n d/8)))=w2n tab+off)in Eq;intuition subst;lia.
Qed.
End QcH.
Module QhM.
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
Import QmZ Qfg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU QQ Qae QiF Qaa QN QT Qa7 QaZ Qap Qbe Qfg QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa Qe6 QeE QdQ QnW QaB0 Q7T QaQ QHF Qm8 QcH QaDi.
Definition YSK(tab keys nodes ord:word 64)cap stride key size:= (w2n key+size<=w2n keys \/w2n keys+(cap+1)*stride<=w2n key) /\ forall a,YcI key size a ->Yxq a tab 88/\Yxq a keys((cap+1)*stride) /\ Yxq a nodes((cap+1)*32) /\Yxq a ord((cap+1)*8).
Lemma Yblt {F}(s:state 64 F)tab keys nodes ord pos size stride cap key:YdN s tab keys nodes ord pos size stride cap ->Yblq tab keys key size ->w2n key+size<=w2n keys ->YSK tab keys nodes ord cap stride key size.
Proof.
intros((Low&NR&OR) &K&KR&_)Foot End;split;[left;exact End|].
intros a Read;destruct(Foot a Read)as(B&H);split;[exact H|].
split;[left;lia|split;left;lia].
Qed.
Lemma Yblu tab keys nodes ord cap stride key size:Ynf tab nodes ord cap ->YSK tab keys nodes ord cap stride key size ->forall j,j<size ->let a:=byte_align(byte_offset key j)in Yxq a keys((cap+1)*stride) /\YbYl tab nodes cap a/\ forall i,w2n i<=cap ->a<>Yf8 ord i.
Proof.
intros R(_&All)j J a;destruct(All a(ex_intro _ j(conj J eq_refl)))as(H&K&N&O).
pose proof R as(Low&NR&OR);split;[exact K|split;[split|]].
- intros off B E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt nodes);lia);destruct H;lia.
- intros i off I B E;apply(f_equal w2n)in E;assert(S:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YsI nodes i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)I ltac:(lia)),S in E;destruct N;lia.
- intros i I E;apply(f_equal w2n)in E;rewrite(YPT _ _ _ OR I)in E;destruct O;lia.
Qed.
Theorem Yblv {F}(s t:state 64 F)tab next size stride keys nodes ord pos cap value key ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdN s tab keys nodes ord pos size stride cap ->YSK tab keys nodes ord cap stride key size ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall d,w2n d<size*8 ->Ydj t key d=Ydj s key d.
Proof.
intros M T V Head Bound Pos Layout Apart Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(Yblu tab keys nodes ord cap stride key size(proj1 Layout)Apart j J)as(K& (H&N) &O).
pose proof Layout as(_&_&_&_&W&_).
unfold Ydj;fold j;f_equal;apply(YbYn _ _ _ _ _ Run).
apply(YbkF s t tab next size stride keys nodes ord pos cap value ret M T V Head Bound Pos Layout Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n(byte_align(byte_offset key j))).
destruct K as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Bound);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- intros(off&In&Eq);apply(N next off Bound ltac:(cbn[List.In]in In;lia));exact Eq.
- apply O;lia.
- apply H;lia.
- apply H;lia.
Qed.
End QhM.
Module QaE7.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad Qt2 Qa7 QaZ Qap Qbe QgI QeE QAI Qfg QtZ QdH.
Import QlW Q6R QlA QQM QEB Q9j QRn Q55 QoS Q4a Q30.
Import alignment.
Import QnW QaCI QpY QnD Q7T QaB0 QaCL Q8N QQl QaBo Q8B QlV QaE5 QTh QaCJ QaCK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdQ QaCM QaBK QaCP QaCV QhM.
Theorem Yblw {F}(s t:state 64 F)tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in Yy9 s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->w2n d<w2n bits ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Y5y,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\YbcM t tab keys nodes order root size stride pos ni nl n p d cap live tag/\ YWu t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(YbcN s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run)as(Ret&Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Result as(_& (_& (Tree2&_) &_) &_).
destruct(YbcL s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run)as(_&_&_&Other&_).
destruct(YbcK s t tab nodes ni d ret T Id Bit Ns Run)as(_&_&Writes).
assert(Bytes:forall a,YbYl tab nodes cap(byte_align a) ->Yio t a=Yio s a).
{ intros a(_&Nodes);apply(YbYn _ _ _ _ _ Run);rewrite Writes,YXg;[reflexivity|].
intros(off&In&Eq);apply(Nodes ni off BI ltac:(cbn[List.In]in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Yblm s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold Ylv;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite<-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap)by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold Ydj;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
apply(YbYm _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YA7 by(pose proof(w2n_lt nodes);nia);lia.
- unfold Ydj;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(Yblu tab keys nodes order cap stride key size Range Sep(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.
Theorem Yblx {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YbcM s tab keys nodes order root size stride pos ni nl n p d cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->Ydj s key d=Some side ->Ydj s(stored nl)d=Some side -> (forall q,w2n q<w2n d ->Ydj s(stored nl)q=Ydj s(stored witness)q) -> (forall x,tag x=bits ->below s nodes tag bits n x ->Ydj s(stored x)d=Some(negb side)) ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size(pos+n2w 1)%w cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored(Layout& (Root&Tree&TL&Back&Entries) &Parent&TI&D8&D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(Ylv s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(YbaP s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&_&Bounds&_);pose proof Done as(_&_&_&_&_&_&_& (NewTree&_) &_).
pose proof Ranges as(Hdr&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(V&_)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> &_)|(V&_)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->Ymz s nodes p n)by(intro V;destruct Parent as[(Z&_)|(_&_&H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YbYl tab nodes cap(YbcY(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply YA7;pose proof(w2n_lt nodes);nia).
change(YbYl tab nodes cap(byte_align(byte_offset(stored i)j)));apply(YbYm _ _ _ _ _ Ranges);lia. }
assert(Away:YbYl tab nodes cap(YbcY key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(Yblu tab keys nodes order cap stride key size Ranges Above(w2n d/8)B))). }
split;[exact Done|rewrite<-word_mul_n2w;exact(Ybcp s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(YdB _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.
Theorem Ybly {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->Ydd s tab(n2w 0)nl cap stride ->YLx s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YWu t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite YA7 by(pose proof(w2n_lt nodes);nia);destruct(proj1 Above);nia. }
pose proof(YbcO s t tab nl size stride keys nodes order pos cap value key ret K SR Sep ltac:(intros j J;apply(proj1(proj1(proj2(Yblu tab keys nodes order cap stride key size Ranges Above j J)))64);lia)M T V Head B Pos Lay Run)as Copy.
destruct(Yba7 s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YLx t nodes root bits cap live tag).
{ apply(Y4g s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ylv;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Ydj t(stored i)q=Ydj s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbcJ s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(Yblv s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybbn s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End QaE7.
Module QaE8.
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
Import QT QU QN Qax QBQ QQ Qjj QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad Qa1 Qt2 Qa7 Qbg QaZ Qap Qbe QgI QeE QAI Qfg Qe6 QaL QtZ QdH.
Import QlW Q6R QlA QEB Q8I QRn Q55 QoS Q4a Q30.
Import alignment.
Import QnW QaCI QpY QnD Q7T QaB0 QaCL Q8N QQl QaBo Q8B.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBK Q6U QaAe QCx QdQ QaBL.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBk QaBh QBn Qab QFG QaCc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC4 QOC QQO QaCG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCH QVX QsX Qy1 Qho Qeg QhM QaE7.
Theorem Yblz {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in Yy9 s tab ni size stride keys nodes order count cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->YEg s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(Yb6 nodes ni(n2w off))).
{ intros off Test;apply(Yba6 entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(YbYR entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yy9 pre tab ni size stride keys nodes order count cap)by exact(YacS s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbcM pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yl z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YbYo entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Ydj pre(stored i)q=Ydj s(stored i)q).
{ intros i q B Q;change(Ydj pre)with(Ydj z);unfold Ydj;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
apply(YbYm _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YA7 by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ylv;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbcJ s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybbn pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored).
apply(Yblx pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Ydj z key d=Some side);unfold Ydj;rewrite Bytes;[exact Query|apply(proj1(proj2(Yblu tab keys nodes order cap stride key size Ranges Above(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Ydj pre(stored nl)q=Ydj pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact K].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
Theorem Ybm0 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbXL entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(Yba7 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEg pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(Yba8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybly entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored).
exact(Yblz pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret(Y1N pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
Theorem Ybm1 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w/\ Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbbE s t YjD nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 nodes T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEQ s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored).
{ apply(Ybm0 u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(YdN(Yj u)tab keys nodes order pos size stride cap)|change(YE5(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydd(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Ymz(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(YEQ(Yj u)nodes bits live tag stored i leaf d side)|change(Ydj(Yj u)key d=Some side)|change(forall q,w2n q<w2n d ->Ydj(Yj u)key q=Ydj(Yj u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(Ybd0 u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yj u));rewrite Fr;exact M)Tu Du Vu I P Tail)as Allocator.
exists p;split.
- change(fresh_layout(Yj t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite<-Final;exact Allocator.
- change(Ywt(Yj t)tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored);rewrite<-Final;exact Post.
Qed.
Theorem Ybm2 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdN s tab keys nodes order pos size stride cap ->Ywt s tab nodes order root size pos cap live tag stored ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->Ybd3 t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yj t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybd1 pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];apply(YbcH fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybbu pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybc8 _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Ybm1 pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(p&Layout&Post).
set(ni:=(next+n2w 1)%w)in*;set(count:=(pos+n2w 1)%w)in*.
split;[change(fresh_layout(Yj t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists(Yrn p ni root),(Ylh live ni next),(YmI tag ni next d bits);split.
+change(Ywt(Yj t)tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored);rewrite Frame;exact Post.
+pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
Theorem Ybm3 {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:Yxu s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YSK tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybd3 t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ybd3 last tab keys nodes order size stride cap pos next).
apply(Ybm2 st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdN(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbcH s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaE8.
Module QaE9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qax Qd1 QQ Qae QiF Qad QN QT Qa7 Qbg Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QpR QeE QdQ Q8N Q4a Q30 QTh QaCL QaE4 Q6U.
Theorem Ybm4 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YbcM t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybll entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &nodes&ord&Layout2&Stage2&Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(Y1N pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
destruct(YbcN pre fin tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done).
split;[exact Ret|exists nodes,ord;exact Done].
Qed.
End QaE9.
Module QaEA.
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
Import QU Qd1 QQ Qae QiF Qaa Qad QN QT Qa7 Qap Qbe QpR QlA QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QpR QeE QdQ QaE2 Q8N Q4a Q30 QaE4 QaE5 QaE6 QaDp QaCI QnD QnW QaB0.
Theorem Ybm5 {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->live n ->w2n d<w2n bits ->YWu s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists ns ord,YdN t tab heap ns ord count size stride(2*cap) /\ YLD t tab ns ord root(n2w size)pos nl(2*cap)live tag/\ insertion_parent live tag(Ymz t ns)root d p n/\ YWu t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(Ybll s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(Yblj s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=Yblp s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Yblm s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Ylv;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- unfold Ydj;f_equal;apply(YbYn _ _ _ _ _ Run).
apply(YbkU s t tab heap cap stride idx ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run).
assert(J:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
unfold byte_align;rewrite w2n_align,Yq by(pose proof(w2n_lt tab);lia);change((w2n key+w2n d/8)/8*8+8<=w2n tab);lia.
- exact Facts.
Qed.
End QaEA.
Module QaEB.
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
Import QT QU QN Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 QaZ Qap Qbe QgI QtZ QdH.
Import Q6R QlA QEB Q4a Q30.
Import alignment.
Import QnW QaCI QnD Q7T QaB0 Q8N Q8B QlV QEB QaE5 QaCL QTh QaCJ QaCK.
Theorem Ybm6 {F}(s t:state 64 F)tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in Yy9 s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->w2n d<w2n bits ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Y5y,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\YbcM t tab keys nodes order root size stride pos ni nl n p d cap live tag/\ YWu t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(YbcN s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run)as(Ret&Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Result as(_& (_& (Tree2&_) &_) &_).
destruct(YbcL s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run)as(_&_&_&Other&_).
destruct(YbcK s t tab nodes ni d ret T Id Bit Ns Run)as(_&_&Writes).
assert(Bytes:forall a,YbYl tab nodes cap(byte_align a) ->Yio t a=Yio s a).
{ intros a(_&Nodes);apply(YbYn _ _ _ _ _ Run);rewrite Writes,YXg;[reflexivity|].
intros(off&In&Eq);apply(Nodes ni off BI ltac:(cbn[List.In]in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Yblm s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold Ylv;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite<-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap)by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold Ydj;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
apply(YbYm _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YA7 by(pose proof(w2n_lt nodes);nia);lia.
- unfold Ydj;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(YbZu tab nodes order cap key size Range Sep Fit(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.
End QaEB.
Module QaEC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qax Qd1 QQ Qae QiF Qad QN QT Qa7 Qbg Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QpR QeE QdQ Q8N Q4a Q30 QTh QaCL Q6U Qr4 QaEA QaEB QaCI QnD.
Theorem Ybm7 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->live n ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YWu s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YbcM t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YWu t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybm5 entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(YacC entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(Y1N pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(Ybm6 pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(or_intror Space)ltac:(pose proof(w2n_lt tab);lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.
End QaEC.
Module QaED.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qax Qd1 QQ Qae QiF Qad QN QT Qa7 Qbg Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QpR QeE QdQ Q8N Q4a Q30 QAI QRn Q55 QQl QaEC QaCI QnD QaCW.
Theorem Ybm8 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YWu s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Ywt t tab nodes ord(Yrn p idx root)size count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Space Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybm7 entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(Ywt fin tab ns ord(Yrn p idx root)size count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(Ybcq pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_&_&_&_&Width&_);exact Width.
- right;exact Space.
- pose proof(w2n_lt tab);lia.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact Key].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End QaED.
Module QaEE.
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
Import QT QU QN Qax Qd1 QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qt2 Qa7 Qbg QaZ Qap Qbe QgI QeE QpR Qr4 QAI QdQ QdH QaBA QDj QFG QTh.
Theorem Ybm9 {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yjl cap stride/\ YjV cap stride).
{ unfold Yjl,YjV;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacY entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZJ entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacC entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacA in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbWf pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (YdB pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(Id&Dom&Hdr).
split;[exact Id|exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w)].
apply(Ybcx pre fin);[|exact(conj Lz Header)].
intros off w SmallOff _[D W];split;[rewrite Dom;exact D|exact(eq_trans(Hdr off SmallOff)W)].
Qed.
Theorem YbmA {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybm9 entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> &ns&ord&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye9 40)=Some(ValWord ns))by(exact(YdB pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbWo ->exists i,Ya pre k i/\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|lia].
- exists nl;split;[apply Yat;[discriminate|exact L]|lia].
- exists n;split;[apply Yat;[discriminate|exact N]|lia].
- exists p;split;[apply Yat;[discriminate|exact P]|lia]. }
exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
apply(Ybcx pre fin);[|exact New].
intros off w Small Keep Slot;exact(YbWx pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End QaEE.
Module QaEF.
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
Import QT QU QN Qax Qd1 QQ QaCW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QpR QAI Qfg QdH.
Import Q6R QlW QaBK QaAe QCx QdQ QaBL QRn Q55 QoS Q4a Q30.
Import alignment.
Import Parameters.
Import Q8N QaCI QnD QnW QQl QaED QeE QpR.
Theorem YbmB {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,Ywt t tab ns ord(Yrn p ni root)size count(2*cap)(Ylh live ni next)(YmI tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbXL entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(Yba7 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(Yba8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybcr entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(or_intror Sep)ltac:(pose proof(w2n_lt tab);lia)M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
assert(Fits:Yjl cap stride/\YjV cap stride).
{ unfold Yjl,YjV;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
exact(Ybm8 pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret(YI _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB Sep ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.
End QaEF.
Module QaEG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qa1 Qjj QdH QZ QcL.
Import asm.
Import QmZ Qbg QaP Qf0 QpE QJ.
Import alignment.
Import QU Qtu Qd1 Qjj QZ Qae QiF Qad Qa1 QaA QN QT Qt2 Qa7 Qbg QaZ Qap Qeu Ql3 Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QpR QaL Qly QeE QqT QaBA QaDn QaE1 Qox QaDm Ql3 Qeu.
Lemma YbmC {F}(s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZ5 s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->Yl t tab 32=Word heap/\exists ord stop,Yl t tab 48=Word ord/\Yn t stop/\w2n ord+(2*cap+1)*8<=w2n stop/\aligned 3 stop.
Proof.
intros Code T(Hp&Dc&Cap&Ds&St)Low Lim Fit Large E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbkN en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds St Fit Large Body)as(((ns&oo&R&Below&Room&K&N&O) &_) &ord&stop&Order&Stop&Bound&Limit&Align).
split;[exact K|exists ord,stop;exact(conj Order(conj Stop(conj Bound Align)))].
Qed.
Theorem YbmD {F} (s t:state 64 F)tab heap old order idx cap stride ret:code s=Yi ->Ynf tab old order cap ->Yl s tab 40=Word old ->Yl s tab 48=Word order ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 heap ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->YQ8 t tab(2*cap).
Proof.
intros Code R Old OldOrd T Head Hp Lim Ah Al AO Size Grow Fit Large Run.
pose proof R as(Lo&NR&OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(YdB _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(unfold one;cbn[YHJ eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaYy _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye9 64)=Some n)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdO _ _ _ _ _(fun a b r R=>QcL.YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:YZ5 two tab heap cap stride)by(unfold YZ5;auto).
assert(Test:eval two YzQ=Some(ValWord(n2w 1))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yub,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Guard));exact T2).
pose proof(Yac4 two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yl u tab 64=Yl two tab 64)in K.
assert(Slot:Yan u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbZH two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&R2&_&_&_&NP&OP) &_) &_).
destruct(YbmC two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(Key&oo&stop&Order&Stop&Bound&As).
destruct(YbkP two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(nn&Ptr&AN&Above&Copy).
destruct(Yblh two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(oo' &PtrO&AO' &_).
rewrite NP in Ptr;injection Ptr as<-;rewrite OP in Order,PtrO;injection Order as<-;injection PtrO as<-.
assert(Gl:globals finish=globals u)by(exact(globals_check_sound _ YC2 YabW eq_refl u finish _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code)End)).
pose proof(YbkO u finish tab idx ret Tu Slot End)as Keep.
assert(Hdr:forall f,f<64 ->Yl finish tab f=Yl u tab f).
{ intros f B;unfold Yl;apply Keep;intro E;apply YdI in E;[lia|change(f<18446744073709551616);lia|reflexivity]. }
change(YQ8 finish tab(2*cap));exists heap,nodes,ord,stop.
rewrite !Hdr by lia;split;[exact Key|split;[exact NP|split;[exact OP|]]].
split;[exact Ah|split;[exact AN|split;[exact AO'|split;[unfold Yn;rewrite Gl;exact Stop|]]]].
exact(conj As Bound).
Qed.
End QaEG.
Module QaEH.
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
Import QT QU QN Qax Qd1 QQ Qjj QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qt2 Qa7 Qbg QaZ Qap Qbe QgI QeE QpR Qr4 QAI QdQ QdH QaBA QDj QFG QTh Qox QaEG Qeu Ql3.
Import alignment.
Import QaEE.
Definition YbmE {F}(s:state 64 F) (keys nodes order:word 64)cap:=aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\ exists hp,Yn s hp/\aligned 3 hp/\w2n order+(cap+1)*8<=w2n hp.
Lemma YbmF {F}(s:state 64 F)tab keys nodes order pos size stride cap:YdN s tab keys nodes order pos size stride cap ->YQ8 s tab cap ->YbmE s keys nodes order cap.
Proof.
intros(_&_&_&_&_&_&_& (_&K) & (_&N) &_& (_&O)) (k&n&o&hp&K0&N0&O0&Ak&An&Ao&Hp&Ah&End).
rewrite K in K0;injection K0 as<-;rewrite N in N0;injection N0 as<-;rewrite O in O0;injection O0 as<-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj Ah End)))))).
Qed.
Lemma YbmG {F}(s:state 64 F)tab keys nodes order pos size stride cap:YdN s tab keys nodes order pos size stride cap ->YbmE s keys nodes order cap ->YQ8 s tab cap.
Proof.
intros(_&_&_&_&_&_&_& (_&K) & (_&N) &_& (_&O)) (Ak&An&Ao&hp&Hp&Ah&End).
exists keys,nodes,order,hp;auto 9.
Qed.
Lemma YbmH {F}(s t:state 64 F)tab cap:globals t=globals s ->(forall off,off=32 \/off=40 \/off=48 ->Yl t tab off=Yl s tab off) ->YQ8 s tab cap ->YQ8 t tab cap.
Proof.
intros G H(k&n&o&hp&K&N&O&Ak&An&Ao&Hp&Ah&End).
exists k,n,o,hp;rewrite !H by auto;unfold Yn in*;rewrite G;auto 10.
Qed.
Theorem YbmI {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdN s tab keys nodes order pos size stride cap ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->YQ8 t tab(2*cap).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Ah An Ao Bound Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yjl cap stride/\ YjV cap stride).
{ unfold Yjl,YjV;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacY entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZJ entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacC entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacA in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbWf pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (YdB pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(Id&Dom&Hdr).
pose proof(YbmD entry z tab heap nodes order idx cap stride _(proj1 M)Ranges(proj2 N)(proj2 O)eq_refl Head Hp Lim Ah An Ao Bound(proj1 Grow)Fit Large Node)as At.
change(YQ8 fin tab(2*cap));refine(YbmH pre fin tab(2*cap)_ _ At).
- exact(globals_check_sound _ YC2 Y5y eq_refl pre fin _ Cp Tail).
- intros off Cases;apply Hdr;lia.
Qed.
Theorem YbmJ {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->YQ8 t tab(2*cap).
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Ah An Ao Bound Run;pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YbmI entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Ah An Ao Bound Call)as Arrays.
destruct(Ybm9 entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> &ns&ord&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye9 40)=Some(ValWord ns))by(exact(YdB pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbWo ->exists i,Ya pre k i/\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|lia].
- exists nl;split;[apply Yat;[discriminate|exact L]|lia].
- exists n;split;[apply Yat;[discriminate|exact N]|lia].
- exists p;split;[apply Yat;[discriminate|exact P]|lia]. }
assert(Final:fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
{ apply(Ybcx pre fin);[|exact New].
intros off w Small Keep Slot;exact(YbWx pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail). }
destruct(YbmF pre tab heap ns ord pos size stride(2*cap) (proj1 New)Arrays)as(Ak&Am&Ao' &stop&Hstop&As' &Space).
change(YQ8 fin tab(2*cap));apply(YbmG fin tab heap ns ord pos size stride _(proj1 Final));split;[exact Ak|split;[exact Am|split;[exact Ao'|]]].
exists stop;split;[unfold Yn;rewrite(globals_check_sound _ YC2 Yvo eq_refl pre fin _(eq_trans(evaluate_code_invariant _ _ _ _ Call)Code)Tail);exact Hstop|auto].
Qed.
End QaEH.
Module QaEI.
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
Import Qae QiF Qaa Qad QN QT Qa7 Qbg Qap Qbe QgI QAI QdH.
Import Q6R QCx.
Import alignment.
Import Parameters.
Import QFG Qox QaEH.
Theorem YbmK {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YQ8 t tab(2*cap).
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Ah An Ao Bound Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(YbmJ pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Ah An Ao Bound Tail).
Qed.
End QaEI.
Module QaEJ.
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
Import Qae QiF Qaa Qad QN QT Qa7 Qbg Qap Qbe QgI QAI QdH.
Import Q6R QCx.
Import alignment.
Import Parameters.
Import QaEE QFG.
Theorem YbmL {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord(pos+n2w 1)%w size stride(2*cap)((next+n2w 1)+n2w 1)%w.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(YbmA pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail).
Qed.
End QaEJ.
Module QaEK.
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
Import QU Qd1 QQ Qae QiF Qad QN QT Qa7 Qap Qbe QpR QlA QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QpR QeE QdQ QaE2 Q8N Q4a Q30 QaE4 QaE5 QaE6 QaCI QnD QcH.
Theorem YbmM {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Yblq tab heap key size ->live n ->w2n d<w2n bits ->YWu s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists ns ord,YdN t tab heap ns ord count size stride(2*cap) /\ YLD t tab ns ord root(n2w size)pos nl(2*cap)live tag/\ insertion_parent live tag(Ymz t ns)root d p n/\ YWu t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(Ybll s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(Yblj s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=Yblp s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Yblm s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Ylv;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(Ybls s t tab heap cap stride idx ret key size d(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End QaEK.
Module QaEL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qd1 Qae QiF Qad Qa7 Qbe QpR.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QeE Qr4 QdQ Q8N Q4a Q30 QTh QaCL Q6U QaCI QnD.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QAI QRn Q55 QQl QcH QhM QaEK QaE7.
Lemma YbmN tab heap nodes ord cap stride key size:Yblq tab heap key size ->w2n key+size<=w2n heap ->w2n heap<=w2n nodes ->w2n nodes<=w2n ord ->YSK tab heap nodes ord cap stride key size.
Proof.
intros Q End NS OS;split;[now left|intros a J]. destruct(Q a J)as(B&H).
split;[exact H|split;[left;exact B|split;left;lia]].
Qed.
Theorem YbmO {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Yblq tab heap key size ->w2n key+size<=w2n heap ->live n ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YWu s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YbcM t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YWu t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbmM entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(YacC entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(Y1N pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(Yblw pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(Yblt _ _ _ _ _ _ _ _ _ _ Layout2 Foot Space)ltac:(pose proof(w2n_lt heap);lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.
Theorem YbmP {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Yblq tab heap key size ->w2n key+size<=w2n heap ->Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YWu s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Ywt t tab nodes ord(Yrn p idx root)size count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Space Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbmO entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(Ywt fin tab ns ord(Yrn p idx root)size count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(Yblx pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_&_&_&_&Width&_);exact Width.
- eapply YbmN;[exact Foot|exact Space|lia|destruct Range as(_&NR&_);lia].
- pose proof(w2n_lt heap);lia.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact Key].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End QaEL.
Module QpN.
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
Import QT QU QN Qax Qd1 QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad Qa1 Qt2 Qa7 Qbg QaZ Qap Qbe QgI QeE QpR QAI Qfg Qe6 QaL QdH.
Import QlW Q6R QaBK QaAe QCx QdQ QaBL QRn Q55 QoS Q4a Q30.
Import alignment.
Import Parameters.
Import Q8N QaCI QnD QnW QQl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qho QFG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBk Q8B QaBh QBn Qab QaBo QaCc QaEI Qox QaEJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC4 QOC QQO QaCG QaCH QVX QsX Qy1 Q7T.
Import Qo9 Qeg QcH QhM QaE7 QaEL.
Definition YpU tab heap keys nodes ord cap stride key size:=Yblq tab heap key size/\ w2n key+size<=w2n heap/\YSK tab keys nodes ord cap stride key size.
Theorem YbmQ {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,Ywt t tab ns ord(Yrn p ni root)size count(2*cap)(Ylh live ni next)(YmI tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbXL entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(Yba7 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(Yba8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybly entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(proj2(proj2 Sep))ltac:(pose proof(w2n_lt heap);pose proof(proj1(proj2 Sep));lia)M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
assert(Fits:Yjl cap stride/\YjV cap stride).
{ unfold Yjl,YjV;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
exact(YbmP pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret(YI _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB(proj1 Sep) (proj1(proj2 Sep))ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.
Theorem YbmR {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,Yxu t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
destruct(YbmQ s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YbmL s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
exists nodes2,order2;split;[exact Layout|exists(Yrn p ni root),(Ylh live ni next),(YmI tag ni next d bits);split;[exact Routed|]].
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.
Theorem YbmS {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,Yxu t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YQ8 t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbbE s t YjD nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 nodes T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEQ s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Yxu fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(YbmR u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yn(Yj u)heap)|change(YdN(Yj u)tab keys nodes order pos size stride cap)|change(YE5(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydd(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Ymz(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(YEQ(Yj u)nodes bits live tag stored i leaf d side)|change(Ydj(Yj u)key d=Some side)|change(forall q,w2n q<w2n d ->Ydj(Yj u)key q=Ydj(Yj u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YQ8 fin tab(2*cap)).
{ apply(YbmK u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yn(Yj u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yj u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YQ8(Yj t)tab(2*cap));rewrite<-Final;exact Frame];change(Yxu(Yj t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.
Theorem YbmT {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdN s tab keys nodes order pos size stride cap ->Ywt s tab nodes order root size pos cap live tag stored ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->Ybky t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yj t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybd1 pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];apply(YbcH fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybbu pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybc8 _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(YbmS pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YQ8(Yj t)tab(2*cap));rewrite Frame;exact Storage];change(Yxu(Yj t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem YbmU {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:Yxu s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybky t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ybky last tab heap keys nodes order size stride cap pos next).
apply(YbmT st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdN(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbcH s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QpN.
Module QhU.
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
Import QN QT QU QQ QaQ Qad Qaa QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qeg Qae Qkb Qab QaS Qho.
Import alignment.
Import QjR Qph QaE8 QpN.
Definition YJV {F} (s:state 64 F) (heap tab:word 64)size stride:=exists keys nodes order half pos next,let cap:=2*half in Yxu s tab keys nodes order size stride cap pos next/\ 0<w2n next<=cap/\w2n next=2*w2n pos/\1<=half/\ aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\w2n order+(cap+1)*8<=w2n heap.
Definition YJk {F} (s:state 64 F) (heap tab:word 64)size stride(P:word 64 ->word 64 ->word 64 ->N ->Prop) :=exists keys nodes order half pos next,let cap:=2*half in P keys nodes order cap/\ Yxu s tab keys nodes order size stride cap pos next/\ 0<w2n next<=cap/\w2n next=2*w2n pos/\1<=half/\ aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\w2n order+(cap+1)*8<=w2n heap.
Theorem YbmV {F} (s t:state 64 F)tab heap key value ret size stride lanes P:YJk s heap tab size stride P -> (forall oldk oldn oldo cap ns ord,P oldk oldn oldo cap ->w2n heap<=w2n ns ->w2n heap<=w2n ord ->P heap ns ord(2*cap)) ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->YlI size ->stride=8*lanes -> (forall keys nodes ord cap pos next,Yxu s tab keys nodes ord size stride cap pos next ->P keys nodes ord cap ->YpU tab heap keys nodes ord cap stride key size) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\ w2n heap<=w2n stop<=w2n Yy/\ YJk t stop tab size stride P.
Proof.
intros(keys&nodes&order&half&pos&next&Protected&Ready&Bounds&Twice&Min&Ak&An&Ao&End)Growth Hp Ah Limit Base Width Lanes Query M T K V Run.
set(cap:=2*half)in*.
pose proof Ready as((((TL&NR&ORoom) &KL&_) &_) &_).
change(w2n Yy)with 2952790016 in ORoom.
pose proof(Query keys nodes order cap pos next Ready Protected)as Regions.
assert(Front:YaJ(w2n heap)(globals s))by(exists heap;split;[exact Hp|lia]).
destruct(YIQ(w2n heap)s t _ M Front Run Logic.I)as(stop&Ptr&Grows&Fits).
destruct(Y2t s t _ M(ex_intro _ heap(conj Hp Ah))Run Logic.I)as(h&Other&Al).
rewrite Ptr in Other;injection Other as<-. exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]].
assert(Next:w2n((next+n2w 1)+n2w 1)%w=w2n next+2).
{ rewrite !Yq by(change(dimword 64)with 18446744073709551616;try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);lia. }
assert(Count:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hit:Yxu t tab keys nodes order size stride cap pos next ->YJk t stop tab size stride P).
{ intro R;exists keys,nodes,order,half,pos,next;split;[exact Protected|split];[exact R|].
repeat split;try assumption;unfold cap in*;lia. }
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(YbmU s t tab heap keys nodes order pos size stride lanes cap next value key ret Ready ltac:(lia)Edge ltac:(lia)Hp Limit ltac:(lia)Ak An Ao Ah End Lanes ltac:(unfold cap;lia)Regions M T V K Width Run)as[Same|(ns&ord&New&Storage)];[exact(Hit Same)|].
destruct(Ybl3 _ _ _ _ _ _ _ _ _ _ New Storage)as(hp&HP&AK&AN&AO&Room).
unfold Yn in HP;rewrite Ptr in HP;injection HP as<-.
exists heap,ns,ord,cap,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
+pose proof New as((((NT&NN&NO) &NK&KN&_) &_) &_).
assert(HN:w2n heap<=w2n ns)by(exact(N.le_trans _ _ _(N.le_add_r _ _)KN)).
eapply Growth;[exact Protected|exact HN|exact(N.le_trans _ _ _ HN(N.le_trans _ _ _(N.le_add_r _ _)NN))].
+split;[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in*;lia.
- destruct(Ybm3 s t tab keys nodes order pos size stride cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia) (proj2(proj2 Regions))ltac:(pose proof(proj1(proj2 Regions));pose proof(w2n_lt heap);lia)M T V K Width Run)as[Same|New];[exact(Hit Same)|].
exists keys,nodes,order,half,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Protected|split];[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in*;lia.
Qed.
Theorem YbmW {F} (s t:state 64 F)tab heap key value ret size stride lanes:YJV s heap tab size stride ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->YlI size ->stride=8*lanes -> (forall keys nodes ord cap pos next,Yxu s tab keys nodes ord size stride cap pos next ->YpU tab heap keys nodes ord cap stride key size) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\ w2n heap<=w2n stop<=w2n Yy/\ YJV t stop tab size stride.
Proof.
intros(keys&nodes&ord&half&pos&next&Layout)Hp Ah Lim Base Width Str Query M T K V Run.
eassert(Entry:YJk s heap tab size stride(fun _ _ _ _=>True)).
{ exists keys,nodes,ord,half,pos,next;auto. }
destruct(YbmV s t tab heap key value ret size stride lanes _ Entry ltac:(intros;exact Logic.I)Hp Ah Lim Base Width Str(fun k n o c p nx R _=>Query k n o c p nx R)M T K V Run)as(stop&Ptr&Al&Grows&ks&ns&os&h&p&n&_&Post).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Grows|]]].
exists ks,ns,os,h,p,n;exact Post.
Qed.
End QhU.
Module Qau.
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
Import QN QT QU QQ QaQ Qad Qaa QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qhk.
Import Qha QgV Qeg Qdr QdQ QeE Qae Qn3 Qkb Qab Qho.
Import alignment.
Import QiP.
Import QHF.
Definition YU(base:word 64)bytes(other:word 64)len:=w2n base+bytes<=w2n other \/w2n other+len<=w2n base.
Definition YD(base:word 64)bytes(a:word 64) :=w2n base<=w2n a/\w2n a+8<=w2n base+bytes.
Lemma YbmX base bytes a heap:88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(heap:word 64) ->YD base bytes a ->exists out:word 64,w2n base<=w2n out+80/\w2n out+96<=w2n base+bytes/\ cells(Y2l out(n2w 0)(n2w 0))a.
Proof.
intros Low Size Room(Start&End);pose proof(w2n_lt heap)as Top;pose proof(w2n_lt a)as Fit.
destruct(N.le_gt_cases(w2n a+16)(w2n base+bytes))as[First|Last].
- exists(n2w(w2n a-80));assert(Off:w2n(n2w(w2n a-80):word 64)=w2n a-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|left;apply w2n_11;rewrite Yq,Off;lia]].
- exists(n2w(w2n a-88));assert(Off:w2n(n2w(w2n a-88):word 64)=w2n a-88)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|right;apply w2n_11;rewrite Yq,Off;lia]].
Qed.
Definition YoY base bytes tab keys nodes ord cap stride:=YU base bytes tab 88/\YU base bytes keys((cap+1)*stride) /\ YU base bytes nodes((cap+1)*32) /\YU base bytes ord((cap+1)*8).
Lemma YbmY {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:mapped s ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> ((YeB s tab/\Ydd s tab(n2w 0)next cap stride/\w2n next<=cap/\w2n pos<cap/\ YdN s tab keys nodes ord pos size stride cap) \/ (YlI size/\Yxu s tab keys nodes ord size stride cap pos next/\ 0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))) ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->YoY base bytes tab keys nodes ord cap stride ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,YD base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Size Fits(HT&KS&NS&OS)Run a Own.
destruct(YbmX _ _ _ _ Base Size Fits Own)as(out&Low&End&Cell).
refine(Ybkp s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+intros c Includes;destruct Includes as[->| ->];unfold Yxq;rewrite Yq by(pose proof(w2n_lt heap);lia);unfold YU in KS,NS,OS;repeat split;lia.
+destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
End Qau.
Module QOw.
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
Import QiF QN QT Qa7 Qap Qbe QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QaQ QHF QcH QpN.
Definition YbmZ tab keys nodes ord cap stride:footprint:=fun a=>~Yxq a tab 88 \/ ~Yxq a keys((cap+1)*stride) \/ ~Yxq a nodes((cap+1)*32) \/ ~Yxq a ord((cap+1)*8).
Lemma Ybma keys bytes key size:w2n key+size<=dimword 64 ->(forall a,YcI key size a ->Yxq a keys bytes) ->w2n key+size<=w2n keys \/w2n keys+bytes<=w2n key \/bytes=0 \/size=0.
Proof.
intros Fit Apart;destruct(N.le_gt_cases(w2n key+size)(w2n keys))as[L|L];[now left|right].
destruct(N.le_gt_cases(w2n keys+bytes)(w2n key))as[R|R];[now left|right].
destruct(N.eq_dec bytes 0)as[->|B];[now left|];destruct(N.eq_dec size 0)as[->|S];[now right|exfalso].
set(b:=N.max(w2n keys)(w2n key));set(j:=b-w2n key).
assert(J:j<size/\w2n key+j=b/\w2n keys<=b<w2n keys+bytes)by(unfold j,b;lia).
specialize(Apart _(ex_intro _ j(conj(proj1 J)eq_refl)));unfold Yxq in Apart.
rewrite(YoW key size j Fit(proj1 J))in Apart;lia.
Qed.
Lemma Ybmb tab heap keys nodes ord cap stride key size:0<size ->size<=stride ->w2n key+size<=dimword 64 -> (forall a,YcI key size a ->w2n a+8<=w2n heap) ->YiR(YcI key size)(YbmZ tab keys nodes ord cap stride) ->YpU tab heap keys nodes ord cap stride key size.
Proof.
intros Width S Fit Below Apart.
assert(Ranges:forall a,YcI key size a ->Yxq a tab 88/\ Yxq a keys((cap+1)*stride) /\Yxq a nodes((cap+1)*32) /\Yxq a ord((cap+1)*8)).
{ intros a Own;specialize(Apart a Own);unfold YbmZ in Apart.
repeat split;apply NNPP;intro Bad;apply Apart;tauto. }
assert(J:size-1<size)by lia.
pose proof(Below _(ex_intro _(size-1)(conj J eq_refl)))as End.
rewrite(YoW key size(size-1)Fit J)in End.
split;[intros a Own;split;[exact(Below a Own)|exact(proj1(Ranges a Own))]|split;[lia|split;[|exact Ranges]]].
destruct(Ybma keys((cap+1)*stride)key size Fit(fun a H=>proj1(proj2(Ranges a H))))as[L|[R|[Z|Z]]];try tauto;nia.
Qed.
End QOw.
Module QgU.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qeg Qae Qkb Qab.
Import alignment.
Import QiP.
Import QHF QhU Qau QOw QcH.
Definition Yxb(owns:word 64 ->N ->Prop)tab stride keys nodes ord cap:=forall base bytes,owns base bytes ->YoY base bytes tab keys nodes ord cap stride.
Lemma contained_outside base bytes a other len:YD base bytes a ->YU base bytes other len ->Yxq a other len.
Proof. unfold YD,YU,Yxq;intros[? ?] [?|?];[left|right];lia. Qed.
Theorem Ybmc {F} (s t:state 64 F)tab heap key value ret size stride lanes(owns:word 64 ->N ->Prop):YJk s heap tab size stride(Yxb owns tab stride) -> (forall base bytes,owns base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap) -> (forall a,YcI key size a ->exists base bytes,owns base bytes/\YD base bytes a) ->w2n key+size<=dimword 64 ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->YlI size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\ YJk t stop tab size stride(Yxb owns tab stride)) /\ forall base bytes a,owns base bytes ->YD base bytes a ->memory t a=memory s a.
Proof.
intros Entry Bounds Query Fit Hp Ah Limit Base Width Str M T K V Run.
split.
- eapply YbmV;[exact Entry| |exact Hp|exact Ah|exact Limit|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+intros ks ns os cap ns' os' Sep Nodes Order b len Hb.
destruct(Sep b len Hb)as(Header&_);destruct(Bounds b len Hb)as(_&_&End).
split;[exact Header|split;[left;exact End|split;left;lia]].
+intros ks ns os cap pos next Ready Sep.
pose proof Ready as(((_&_&_&_&Small&_) &_) &_).
apply Ybmb;[unfold YlI in Width;lia|exact Small|exact Fit| |].
*intros a H;destruct(Query a H)as(b&len&Hb& [_ End]);specialize(Bounds b len Hb);lia.
*intros a H;destruct(Query a H)as(b&len&Hb&Own).
destruct(Sep b len Hb)as(A&B&C&D);unfold YbmZ.
pose proof(contained_outside _ _ _ _ _ Own A);pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
- intros b len a Hb Cell;destruct Entry as(ks&ns&os&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
destruct(Bounds b len Hb)as(Low&Size&Below).
pose proof Ready as((((Floor&NR&ORoom) &_) &_) &_).
eapply YbmY with(tab:=tab)(heap:=heap)(keys:=ks)(nodes:=ns)(ord:=os)(cap:=2*half)(stride:=stride)(pos:=pos)(size:=size)(next:=next)(key:=key)(value:=value); [exact M|exact Hp|lia|exact Limit| |exact T|exact K|exact V| |exact Low|exact Size|exact Below|exact(Sep b len Hb)|exact Run|exact Cell].
+lia.
+right;split;[exact Width|split;[exact Ready|]];lia.
Qed.
End QgU.
Module Qek.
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
Import QN QT QU QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV Qeg Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qau QcH.
Section ProtectedUnion.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N) (owns:word 64 ->N ->Prop).
Definition Ycg key:=w2n key+size<=dimword 64/\ forall a,YcI key size a ->exists b len,owns b len/\YD b len a.
Definition Ybmd(s:state 64 F) :=forall t:state 64 F,memaddrs t=memaddrs s -> (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) ->Yble t src Ycg.
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:YlI size.
Hypothesis Str:stride=8*lanes.
End ProtectedUnion.
End Qek.
Module Qp4.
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
Import QN QT QaQ Qad Qaa QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab Qho.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qau Qek QZ Qe6 QaL QcH.
Lemma Ybme(keys leaf:word 64)size stride lanes cap:aligned 3 keys ->stride=8*lanes ->size<=stride ->w2n leaf<=cap ->w2n keys+(cap+1)*stride<dimword 64 ->let key:=(keys+leaf*n2w stride)%w in w2n key+size<=dimword 64/\ forall a,YcI key size a ->YD keys((cap+1)*stride)a.
Proof.
intros A Step Width Index End key.
assert(I:w2n leaf*stride+stride<=(cap+1)*stride)by nia.
assert(E:w2n key=w2n keys+w2n leaf*stride).
{ unfold key;rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq by lia;reflexivity. }
apply aligned_iff in A;change(w2n keys mod 8=0)in A.
assert(R:((cap+1)*stride)mod 8=0)by(rewrite Step;replace((cap+1)*(8*lanes))with(((cap+1)*lanes)*8)by ring;apply N.mod_mul;discriminate).
split;[lia|]. intros a(j&J& ->);unfold YD;rewrite(YoW key size j)by lia.
lia.
Qed.
Theorem Ybmf {F} (s:state 64 F)src keys nodes ord size stride lanes cap pos next(owns:word 64 ->N ->Prop):Yxu s src keys nodes ord size stride cap pos next ->w2n next<=cap ->aligned 3 keys ->stride=8*lanes ->owns src 88 ->owns keys((cap+1)*stride) ->owns ord((cap+1)*8) ->Ybmd src size owns s.
Proof.
intros((Lay&_) &root&live&tag& (Index&_) &Live)Next Al Step Header KeyArray OrdArray.
destruct Lay as((NR&ORoom&Fit) &Tab&Nodes&Pc&Small&_&Str&Ks&_&Count&Order).
destruct Index as(_&_&_&_&_&_&_&_&Rows).
change(w2n Yy)with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->Yan s src off v ->Yan t src off v).
{ intros off v B[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Same src 88 _ Header);[exact V|]].
unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In)as(leaf&Read&Valid).
specialize(Live leaf Valid);exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord((cap+1)*8)_ OrdArray);[exact Read|].
unfold YD,Yf8;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Ybme keys leaf size stride lanes cap Al Step Small ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia))as(End&Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
End Qp4.
Module Qkk.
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
Import QN QT QaQ Qaa QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qeg QdQ Qkl Qkb Qab Qho.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qau Qek QaL Qp4 Qfg Qm8 Qiy QoS QpY QnW QlV QnD QlA QZ.
Definition Yr5 tab ks ns ord cap stride(b:word 64)len:= (b=tab/\len=88) \/ (b=ks/\len=(cap+1)*stride) \/ (b=ns/\len=(cap+1)*32) \/(b=ord/\len=(cap+1)*8).
Theorem Ybmg {F}(s t:state 64 F)tab ks ns ord size stride lanes cap pos next:Yxu s tab ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->YlI size ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,Yr5 tab ks ns ord cap stride b len ->YD b len a ->memory t a=memory s a) ->Yxu t tab ks ns ord size stride cap pos next.
Proof.
intros((Layout&Head) &root&live&tag& (Idx&Part&Prefix) &Bound)Nx Al Step Width Dom Endian Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YD;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(Yb6 ns i(n2w off))=memory s(Yb6 ns i(n2w off))).
{ intros i off Live O;pose proof(Bound i Live)as Valid;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YD;rewrite(YsI ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
split.
- split.
+pose proof(proj1 Layout)as Range;unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
- exists root,live,tag;split;[|exact Bound].
pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y4g s t ns ns root _ cap live tag Tree);intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YD;rewrite(YPT ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:YpQ s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(Ybbo s t ns ns bits live tag Tree0(fun i=>QnD.slot_address ks i stride)(fun i=>QnD.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Ylv;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Ybme ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:QnD.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold QnD.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Ydj,Yio,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto].
Qed.
End Qkk.
Module Qde.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qdr QdQ QeE Qae Qkl Qkb Qab.
Import alignment.
Import QfT QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC QgU Qau QhU.
Definition YBI {F}(s:state 64 F) (heap tab:word 64)size stride(owns:word 64 ->N ->Prop):=exists ks ns ord half,let cap:=2*half in YdN s tab ks ns ord(n2w 0)size stride cap/\ Ydd s tab(n2w 0)(n2w 1)cap stride/\YeB s tab/\1<=half/\ aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n heap/\ Yxb owns tab stride ks ns ord cap.
Theorem Ybmh {F}(s t:state 64 F)tab heap size stride owns key value ret:YBI s heap tab size stride owns -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->Yn s heap ->w2n heap<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yn t heap/\YJk t heap tab size stride(Yxb owns tab stride) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)Bounds Hp Limit M T K V Run.
set(cap:=2*half)in*.
destruct(YbXP s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(G&Ready).
split;[unfold Yn;rewrite G;exact Hp|split].
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact Sep|split].
+apply YbdM;[lia|exact Ready].
+repeat split;try assumption;change(2<=2*half);lia.
- intros b len a O Own;destruct(Bounds _ _ O)as(Low&Size&Fits).
pose proof Lay as((Floor&NR&ORoom) &_).
eapply YbmY with(tab:=tab)(heap:=heap)(pos:=n2w 0)(next:=n2w 1)(size:=size) (keys:=ks)(nodes:=ns)(ord:=ord)(cap:=cap)(stride:=stride)(key:=key)(value:=value); [exact M|exact Hp|lia|exact Limit|unfold cap;lia|exact T|exact K|exact V| |exact Low|exact Size|exact Fits|exact(Sep b len O)|exact Run|exact Own].
left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
Qed.
End Qde.
Module Qvz.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panProps.
Import Ast.
Import QT QU QN QBQ Qjj QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QaK Qa1 QaA Qix Qt2 Qa7 Qbg Qap Qbe QgI Qfg Qe6 QaL QtZ QdH QaAW QaAV.
Lemma Ybmi {F} (s t:state 64 F)a e addr w:eval s a=Some(ValWord addr) ->eval s e=Some(Val w) ->evaluate(panLang.Store a e,s)=(None,t) ->memaddrs s addr/\ memory t addr=w/\ (forall x,x<>addr ->memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,W in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN addr(memaddrs s)))as[inside|];[|discriminate E].
injection E as<-. split;[exact inside|]. cbn[memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma Ybmj {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret value:Ynf tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yan s tab 48 order ->memory s(Yb6 nodes idx(n2w 8))=value ->evaluate(YaYd,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes idx(n2w 8))=value.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YaZM _ _ _ _ _ _ R Ix P)as(A&B' &C&E&_).
pose proof(YbWz s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
rewrite Mem;[exact Pos|apply YbWm;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low&NR&OR);change(w2n Yy)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(YsI nodes idx(n2w 8)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Yf8,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YaY3 tab nodes cap idx(n2w 8));[destruct R as(Lo&NR&OR);unfold Yw4;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
Theorem Ybmk {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:Ynf tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->evaluate(YaZ6,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes idx(n2w 8))=value.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Ye9 40)=Some v)in Read;rewrite(YdB _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(YacL one u tab nodes order idx cap(n2w 0) (panLang.Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(Yc4 _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(YacL u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(Ye9 24)=Some v)in Read.
assert(CountZ:Yan z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(YdB _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(Yc4 _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(YacL pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yan endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yl z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(Yb6 nodes idx(n2w 8))=value).
{ exact(proj1(proj2(Ybmi u z _(Var Local(strlit "value"))_ _(YEC u _ _ _(n2w 8)Bu Iu)Vu S8))). }
destruct(YbT pre endst _(Var Local(strlit "pos"))_ _(YEC pre _ _ _(n2w 16)Bp Ip)P S16)as(_&_&Other).
change(memory fin(Yb6 nodes idx(n2w 8))=value).
eapply(Ybmj endst fin tab nodes idx bytes pos order cap ret value Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply YbWm;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem Ybml {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yy9 s tab idx size stride keys nodes order pos cap ->evaluate(Y3y,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes idx(n2w 8))=value.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(YdB _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(YdO _ _ _ _ _(YnG YaZ4 eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZ5 two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(Ybmk u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
End Qvz.
Module Q94.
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
Import QT QU QN Qax QBQ QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QaK Qa1 QaA Qa7 Qbg QaZ Qap Qbe QqT QgI QeE Qfg Qe6 QaL QtZ QdQ QdH QCx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qy1 Qdr QsX Qab.
Import Qvz.
Theorem Ybmm {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes next(n2w 8))=value.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEg entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbXE entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ2 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydd pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdN pre tab keys nodes order pos size stride cap).
{ unfold YdN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:Yy9 pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R&KL&KR&W&S&L&StrideSlot&KeySlot&NodeSlot&LengthSlot&OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yy9;repeat first[assumption|split|lia]. }
pose proof(Ybml pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
exact Result.
Qed.
Lemma Ybmn {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes idx(n2w 8))=value.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y7P entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
pose proof(Ybmm entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as Cell.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yc4 _ _ _ _ _ _ Tail)as(fin&Store&End).
pose proof(Yqg _ _ _ End)as EndState.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Lp:Ya pre(strlit "nl")idx)by apply YaS.
destruct(YbT pre fin _(Var Local(strlit "nl"))_ _(Ybj pre _ _(n2w 56)Tp)Lp Store)as(_&_&Other).
change(memory u(Yb6 nodes idx(n2w 8))=value);rewrite EndState;change(memory fin(Yb6 nodes idx(n2w 8))=value).
rewrite Other;[exact Cell|].
destruct Layout as((Low&NR&OR) &_);intro Eq;apply(f_equal w2n)in Eq.
rewrite(YsI nodes idx(n2w 8)cap ltac:(pose proof(w2n_lt order);lia)Ix ltac:(reflexivity)),Yq in Eq by(pose proof(w2n_lt order);lia).
change(w2n(n2w 8:word 64))with 8 in Eq;lia.
Qed.
Theorem Ybmo {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeB s tab ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t(Yb6 nodes idx(n2w 8))=value.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab(n2w 0)idx cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdN st0 tab keys nodes order pos size stride cap)by(change(YdN z tab keys nodes order pos size stride cap);unfold YdN,Yan,Yl;rewrite Dom,Mem;exact Layout).
exact(Ybmn st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Q94.
Module Qbj.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT.
Open Scope N_scope.
Import Ast.
Import string.
Import Qef QaX QG Qab.
Definition local_destination(dst:option varname):option(varkind*varname):=match dst with Some n=>Some(Local,n)|None=>None end.
Definition YFM {F}(s:state 64 F)(dst:option varname)(ret:panSem.v 64):=match dst with Some n=>locals s|+ (n,ret)|None=>locals s end.
Lemma Ydh {F}(s t:state 64 F)dst f args:evaluate(Call(Some(local_destination dst,None))f args,s)=(None,t) ->exists body ls sh ret u,QJ.entry_call s f args body ls sh/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\ Yj t=Yj u/\locals t=YFM s dst ret.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
exists p,ls,sh,v,u;split;[exists vs;auto|split;[exact B|]].
destruct dst;cbn[local_destination]in E.
- destruct(is_valid_value _ _ _ _)in E;[injection E as<-;split;reflexivity|discriminate E].
- injection E as<-;split;reflexivity.
Qed.
End Qbj.
Module QzI.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Import Qkl.
Local Abbreviation Ybmp:= (Yh guestFn_htab_new).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition Ybmq:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new") [panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition Ybmr:prog 64:=Call(Some(None,None))(strlit "htab_set") [Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Definition Y5r:=Seq Ybmq Ybmr.
End QzI.
Module Q56.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qok Qef Qkl QaX.
Import asm.
Import QzI.
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Definition Ybms:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into") [Var Local(strlit "binner");RField 2(Var Local(strlit "s"))].
Definition YKP:exp 64:=Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition Y3c:prog 64:=panLang.Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))).
Definition Y2q:=panLang.Seq(If YKP Y5r Y3c)Ybms.
Local Opaque Yi evaluate.
End Q56.
Module QZU.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qok Qef Qkl QaX.
Import asm.
Import Q56 Qab.
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Definition Ybmt:=Dec(strlit "binner")One(panLang.Const(n2w 0))Y2q.
Definition get_outer:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get") [Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]Ybmt.
Example Ybmu:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(YqM,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End QZU.
Module QaEM.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT.
Open Scope N_scope.
Fixpoint local_returns(p:prog 64):option(list(exp 64)):=match p with|Skip=>Some[] |panLang.Return e=>Some[e] |Seq a b|If _ a b=>match local_returns a,local_returns b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end|Dec _ _ _ p|DecCall _ _ _ _ p=>local_returns p|_=>None end.
Local Opaque evaluate.
Theorem Ybmv {F} p xs:local_returns p=Some xs ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists expr st,List.In expr xs/\ reached root start(panLang.Return expr)st/\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn[local_returns]in Check;try discriminate Check;intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Body].
- destruct(local_returns p1)as[lefts|];[|discriminate Check];destruct(local_returns p2)as[rights|];[injection Check as<-|discriminate Check].
destruct(evaluate(p1,st0))as[[r|]u]eqn:First.
+injection Run as -> <-. destruct(IHp1 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))First)as(x&st&In&R&E).
exists x,st;split;[apply in_or_app;left;exact In|auto].
+destruct(IHp2 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First))Run)as(x&st&In&R&E).
exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(local_returns p1)as[lefts|];[|discriminate Check];destruct(local_returns p2)as[rights|];[injection Check as<-|discriminate Check].
destruct(eval st0 e)as[[[w]| | ]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Branch.
destruct(negb _)eqn:Z in Run,Branch.
+destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto].
+destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body].
repeat split;assumption.
- injection Check as<-;destruct(eval st0 e)eqn:E;[|discriminate Run];destruct(_<=?_)in Run;[injection Run as ->_|discriminate Run].
exists e,st0;split;[now left|auto].
Qed.
End QaEM.
Module QFU.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT.
Open Scope N_scope.
Import Ast.
Import string.
Import Qok Qef Qkl QaX.
Import asm.
Import Q56 Qab QZU QaEM Qjj.
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Definition Ybmw:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition Ybmx:exp 64:=Op Add[Ye9 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].
Definition Ybmy:exp 64:=panLang.RStruct[panLang.Const(n2w 1);panLang.Load One Ybmx].
Example lookup_returns:local_returns YqM=Some[Ybmw;Ybmw;Ybmy].
Proof. reflexivity. Qed.
Lemma Ybmz {F} p(s t:state 64 F)ret:local_returns p=Some[Ybmw;Ybmw;Ybmy] ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists st val,reached p s(panLang.Return Ybmy)st/\ eval st(panLang.Load One Ybmx)=Some val/\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof.
intros Returns Run;destruct(Ybmv _ _ Returns p s s t ret(reached_root _ _)Run)as(e&st& [<-|[<-|[<-|[]]]] &At&Read);try solve[left;injection Read as<-;reflexivity].
right;change(eval st(panLang.RStruct[panLang.Const(n2w 1);panLang.Load One Ybmx])=Some ret)in Read.
remember(panLang.Load One Ybmx)as expr in Read;cbn[eval extra.OPT_MMAP]in Read.
destruct(eval st expr)as[v|]eqn:Val in Read;[|discriminate Read];subst expr.
injection Read as<-;exists st,v;auto.
Qed.
Lemma YHP {F}(s t:state 64 F)ret:evaluate(YqM,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists st val,reached YqM s(panLang.Return Ybmy)st/\ eval st(panLang.Load One Ybmx)=Some val/\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof. exact(Ybmz YqM s t ret lookup_returns). Qed.
End QFU.
Module QaEN.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qfc Qav.
Import string.
Import QaDx Qef QJQ QaX.
Import asm.
Import Qab QZU QFU QaDx Qfc QJQ QsX Qef.
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Definition Ybn0:=match YqM with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Ybn1(f:mlstring):=bool_decide(f=strlit "memeq").
Definition Ybn2(p:prog 64):=match p with panLang.Return(panLang.RStruct[panLang.Const one;panLang.Load One _])=>bool_decide(one=n2w 1)|_=>false end.
Example hit_frame_checks:forallb(YaD Ybn2 Ybn1)(functions guestAst)=true/\ local_path_check(strlit "t")Ybn1 Ybn0=true/\local_path_check(strlit "leaf")Ybn1 Ybn0=true/\ checked_frame_control(fun _=>false)Ybn1 Ybn0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybn3 {F}(start st:state 64 F):code start=Yi ->reached Ybn0 start(panLang.Return Ybmy)st ->FLOOKUP(locals st)(strlit "t")=FLOOKUP(locals start)(strlit "t") /\ FLOOKUP(locals st)(strlit "leaf")=FLOOKUP(locals start)(strlit "leaf") /\Yj st=Yj start.
Proof.
intros Code At;destruct hit_frame_checks as(Closed&T&Leaf&Frame).
split;[exact(YblA Ybn2 Ybn1 _ _ _ Closed Code T _ _ At eq_refl)|split].
- exact(YblA Ybn2 Ybn1 _ _ _ Closed Code Leaf _ _ At eq_refl).
- refine(Ybl9 Ybn2 Ybn1 Ybn1 Ybn0 start(fun s=>s=Yj start)Closed(fun _ x=>x)Code _ _ _ Frame eq_refl At eq_refl).
intros f vs p ls rt H L entry finish v Reach Run Initial.
apply bool_decide_spec in H;subst f;lookup_merge_table_body L(Yh guestFn_memeq).
rewrite(YVr entry finish _(YN _ _ Code _ _ Reach)Run);exact Initial.
Qed.
End QaEN.
Module Q0c.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qef QU QaX.
Import asm.
Import Qab QZU QFU Qef QaBh QaEN Qax.
Import lemmas.
Import Qdr.
Local Abbreviation YqM:= (Yh guestFn_htab_get).
Local Abbreviation Ybn4:= (Yh guestFn_htab_find_leaf).
Local Opaque evaluate Yi.
Lemma Ybn5 {F}(s t:state 64 F)tab key ret:code s=Yi ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->YeB s tab ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Ybn4,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YaZC en z tab v eq_refl Empty Call)as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x)in*end.
assert(L:Ya cont(strlit "leaf")(n2w 0))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite L in Tail.
change(evaluate(panLang.Return Ybmw,cont)=(Some(panSem.Return ret),u))in Tail||idtac.
rewrite(evaluate_eqn(panLang.Return _))in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u))in Tail.
now injection Tail.
Qed.
End Q0c.
Module QaEO.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qef QU QaX.
Import asm.
Import Qab QZU QFU QsX Qef Qiy QaBh QaEN Qt2 QaCH Qax QaL Qfg.
Import lemmas.
Local Abbreviation YqM:= (Yh guestFn_htab_get).
Local Abbreviation Ybn4:= (Yh guestFn_htab_find_leaf).
Local Opaque Yi evaluate.
Lemma Ybn6 {F}(s:state 64 F)tab nodes leaf result:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->Yan s tab 40 nodes ->eval s(panLang.Load One Ybmx)=Some(ValWord result) ->memory s(Yb6 nodes leaf(n2w 8))=Word result.
Proof.
intros T L[D N]Read.
assert(A:eval s Ybmx=Some(ValWord(Yb6 nodes leaf(n2w 8)))).
{ unfold Ybmx;cbn[eval extra.OPT_MMAP];rewrite(YdB _ _ _ _ T D N),L.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=Some(ValWord(Yb6 nodes leaf(n2w 8))));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in Read;rewrite A in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)in Read;[|discriminate Read];destruct(memory s(Yb6 nodes leaf(n2w 8)))eqn:H;injection Read as<-;reflexivity.
Qed.
Lemma Ybn7 next stop a b:lookup_path next stop a b ->stop b.
Proof. intro Path;induction Path;assumption. Qed.
Theorem Ybn8 {F}(s t:state 64 F)tab key bytes nodes root live tag ptr:code s=Yi ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->YpQ s nodes(bytes*n2w 8)%w live tag ->live root ->(forall i,live i ->i<>n2w 0) ->evaluate(YqM,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),t) ->exists leaf,live leaf/\tag leaf=(bytes*n2w 8)%w/\ memory s(Yb6 nodes leaf(n2w 8))=Word ptr.
Proof.
intros C K T B N R Tree Top NZ Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&ret&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Ybn4,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(YbcI en z tab bytes nodes root live tag key ret eq_refl eq_refl B N R Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Ybn7 _ _ _ _ Path)as[Zero|Terminal];[contradiction(NZ leaf Valid)|].
pose proof(Yzz en z _ C Call)as Frame.
set(cont:=set_var(strlit "leaf")(ValWord leaf)(set_locals(locals s)z))in*.
assert(InitialFrame:Yj cont=Yj s)by exact Frame.
change(evaluate(Ybn0,cont)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),u))in Tail.
destruct(Ybmz Ybn0 cont u _ eq_refl Tail)as[Bad|(st&val&Site&Read&Eq)];[discriminate Bad|injection Eq as<-].
destruct(Ybn3 cont st(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Site)as(Tst&Leaf&Fr).
assert(Tab:Ya st(strlit "t")tab)by(unfold Ya;rewrite Tst;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(L:Ya st(strlit "leaf")leaf)by(unfold Ya;rewrite Leaf;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Slot:Yan st tab 40 nodes)by(change(Yan(Yj st)tab 40 nodes);rewrite Fr,InitialFrame;exact N).
exists leaf;split;[exact Valid|split;[exact Terminal|]];pose proof(Ybn6 st tab nodes leaf ptr Tab L Slot Read)as Cell.
change(memory(Yj st)(Yb6 nodes leaf(n2w 8))=Word ptr)in Cell;rewrite Fr,InitialFrame in Cell;exact Cell.
Qed.
End QaEO.
Module Qvg.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qfc.
Import string.
Import Qok Qef Qkl QU QaX.
Import asm.
Import Q56 Qab QZU QFU Qfc QsX Qef Qu5 Qiy QaBh QaEN QaL Qfg.
Import lemmas.
Import Q0c Qdr QaEO QbX.
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Definition Ybn9(f:mlstring):=bool_decide(f=strlit "htab_find_leaf" \/f=strlit "memeq").
Lemma Ysl {F}(s t:state 64 F)v:code s=Yi ->evaluate(YqM,s)=(Some(panSem.Return v),t) ->Yj t=Yj s.
Proof.
intros C Run;refine(YNH YqM s(fun st=>st=Yj s)C(fun _=>false)Ybn9 _ ltac:(intros p H;discriminate H)YqM eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs p ls rt H L entry finish r At E Initial;apply bool_decide_spec in H as[->| ->].
- lookup_merge_table_body L(Yh guestFn_htab_find_leaf).
rewrite(Yzz entry finish _(YN _ _ C _ _ At)E);exact Initial.
- lookup_merge_table_body L(Yh guestFn_memeq).
rewrite(YVr entry finish _(YN _ _ C _ _ At)E);exact Initial.
Qed.
Definition YbnA {F}(s:state 64 F)(t:word 64)(owns:word 64->Prop):=exists bytes nodes root live tag,Yan s t 0 bytes/\Yan s t 40 nodes/\ Yan s t 56 root/\YpQ s nodes(bytes*n2w 8)%w live tag/\live root/\ (forall i,live i ->i<>n2w 0) /\ forall i v,live i ->tag i=(bytes*n2w 8)%w ->memory s(Yb6 nodes i(n2w 8))=Word v ->owns v.
Lemma YbnB {F}(s t:state 64 F)tab key value owns:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->YbnA s tab owns ->evaluate(YqM,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->owns value.
Proof.
intros C T K(bytes&nodes&root&live&tag&B&N&R&Tree&Top&NZ&Row)Run.
destruct(Ybn8 s t tab key bytes nodes root live tag value C K T B N R Tree Top NZ Run)as(i&Valid&Terminal&Read);exact(Row i value Valid Terminal Read).
Qed.
Definition YmE {F}(s:state 64 F)tab owns:=YeB s tab \/YbnA s tab owns.
Lemma YJ0 {F}(s t:state 64 F)tab key value owns:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->YmE s tab owns ->evaluate(YqM,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->owns value.
Proof.
intros C T K[Empty|Rows]Run;[pose proof(Ybn5 s t tab key _ C K T Empty Run);discriminate|].
exact(YbnB s t tab key value owns C T K Rows Run).
Qed.
Local Opaque evaluate Yi.
End Qvg.
Module QqF.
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
Import QN QT QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkb Qab Qho.
Import alignment.
Import QiP.
Import Qfg Qvg.
Definition Yvv {F}(s:state 64 F) (nodes bits next:word 64) (owns:word 64 ->Prop):=forall i v,0<w2n i<w2n next ->YfZ s nodes i 24 bits ->YfZ s nodes i 8 v ->owns v.
Lemma YbnC {F}(s:state 64 F)tab ks ns ord size stride cap pos next owns:Yxu s tab ks ns ord size stride cap pos next ->Yvv s ns(n2w(size*8))next owns ->YbnA s tab owns.
Proof.
intros(_&root&live&tag& (Index&_) &Bound)Rows.
destruct Index as(_&_&Len&_&Nodes&_&Root& (Tree&Top&NZ&_) &_).
exists(n2w size),ns,root,live,tag;split;[exact Len|split;[exact Nodes|split;[exact Root|split;[exact Tree|split;[exact Top|]]]]].
split;[intros i L E;specialize(Bound i L);subst i;change(0<0<w2n next)in Bound;lia|].
intros i v L Term Value;apply(Rows i v(Bound i L));[|exact Value].
rewrite<-word_mul_n2w,<-Term;exact(proj1(proj1(Tree i L))).
Qed.
Lemma YbnD {F}(s t:state 64 F)old new bits next owns:Yvv s old bits next owns -> (forall i lane,0<w2n i<w2n next ->(lane=1 \/lane=3) ->memory t(Yb6 new i(n2w(8*lane)))=memory s(Yb6 old i(n2w(8*lane)))) ->Yvv t new bits next owns.
Proof.
intros Rows Copy i v I Tag Val;apply(Rows i v I);unfold YfZ in*.
- pose proof(Copy i 3 I(or_intror eq_refl))as H;change(8*3)with 24 in H;congruence.
- pose proof(Copy i 1 I(or_introl eq_refl))as H;change(8*1)with 8 in H;congruence.
Qed.
Lemma YbnE {F}(s:state 64 F)nodes bits next(after:word 64)owns:w2n after=w2n next+1 ->Yvv s nodes bits next owns -> (forall v,YfZ s nodes next 24 bits ->YfZ s nodes next 8 v ->owns v) ->Yvv s nodes bits after owns.
Proof.
intros End Rows New i v Bound Tag V;destruct(N.eq_dec(w2n i)(w2n next))as[E|E].
- apply w2n_11 in E;subst i;auto.
- apply(Rows i v);[lia|exact Tag|exact V].
Qed.
End QqF.
Module QaEP.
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
Import QN QT QU QaQ QiF Qef Qbg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkb Qab.
Import alignment.
Import QiP.
Import Qfg QqF QP7 Q6I Q5a QDj QAI Qjj.
Lemma YbnF tab nodes order cap ni nl n p i off v:Ynf tab nodes order cap ->w2n i<=cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap -> (off=24 \/(off=8/\ i<>ni/\ i<>p)) -> ~List.In(Yb6 nodes i(n2w off),v)(YTo tab nodes ni nl n p).
Proof.
intros(Floor&Room&End)I Ni Nl Nn P Fields Writes.
assert(O:off<32)by lia.
assert(H:forall j k,w2n j<=cap ->k<32 ->Yb6 nodes j(n2w k)=Yb6 nodes i(n2w off) ->i=j/\off=k).
{ intros j k J K Eq;exact(YbYP nodes order cap i j off k Room I J O K(eq_sym Eq)). }
assert(Sep:Yw4 tab nodes cap)by(unfold Yw4;pose proof(w2n_lt order);split;[lia|split;[lia|now left]]).
assert(Dtab:(tab+n2w 56)%w<>Yb6 nodes i(n2w off)).
{ apply(YBb tab nodes cap i _ 56 Sep I);[rewrite w2n_n2w,N.mod_small;[lia|change(off<18446744073709551616);lia]|lia]. }
cbn[YTo List.In]in Writes.
repeat destruct Writes as[Pair|Writes];try contradiction;pose proof(f_equal(@fst(word 64)(word 64))Pair)as Eq;cbn[fst]in Eq;first[exact(Dtab Eq)|match type of Eq with Yb6 _ ?j(n2w ?k)=_=>destruct(H j k ltac:(assumption)ltac:(lia)Eq);intuition congruence end].
Qed.
Theorem YbnG {F}(s t:state 64 F)tab nodes order cap ni nl n p ret bits next owns:Ynf tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap -> ~YfZ s nodes ni 24 bits ->(p=n2w 0 \/~YfZ s nodes p 24 bits) ->Yvv s nodes bits next owns ->Ya s(strlit "t")tab ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->Yvv t nodes bits next owns.
Proof.
intros R Bound Ni Nl Nn P New Parent Rows T Read Bi Bl Bn Bp Run i v Id Tag V.
pose proof(YbYW s t tab nodes ni nl n p ret T Read Bi Bl Bn Bp Run)as Effect.
assert(Keep:forall off,(off=24 \/(off=8/\ i<>ni/\ i<>p)) ->memory t(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros off Field;destruct(Effect(Yb6 nodes i(n2w off)))as[Same|(w&_&Write)];[exact Same|].
exfalso;exact(YbnF tab nodes order cap ni nl n p i off w R ltac:(lia)Ni Nl Nn P Field Write). }
unfold YfZ in Tag,V;rewrite(Keep 24(or_introl eq_refl))in Tag.
apply(Rows i v Id Tag);unfold YfZ;rewrite<-Keep;[exact V|right;split;[reflexivity|]].
split;intro E;subst i;[exact(New Tag)|destruct Parent as[Z|Diff];[subst p;change(0<0<w2n next)in Id;lia|exact(Diff Tag)]].
Qed.
End QaEP.
Module QaEQ.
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
Import QN QT QU QQ QaQ Qad Qaa QiF Qef Qbg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV QdQ QeE Qae Qkb Qab.
Import alignment.
Import QiP.
Import QaL.
Import QpR QqF Q94 QaBK QaE2 Qd1 QBQ QeE QEB QZ.
Theorem YbnH {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret owns:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->Yvv s nodes(n2w(size*8))next owns ->owns value ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Yvv t nodes(n2w(size*8)) (next+n2w 1)%w owns.
Proof.
intros M T V Head Ix P Layout Rows New Run.
destruct(Yba7 s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as(Old&_).
pose proof(Ybmm s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as Stored.
pose proof Layout as((_&_&Room) &_);change(w2n Yy)with 2952790016 in Room.
apply(YbnE t nodes(n2w(size*8))next _ owns).
- apply Yq;change(dimword 64)with 18446744073709551616;lia.
- apply(YbnD s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v _ R;unfold YfZ in R;rewrite Stored in R;injection R as<-;exact New.
Qed.
Theorem YbnI {F} (s t:state 64 F)tab heap old order idx cap stride ret bits owns:code s=Yi ->Ynf tab old order cap ->Yl s tab 40=Word old ->Yl s tab 48=Word order ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->Yjl cap stride ->YjV cap stride ->w2n idx=cap+1 ->Yvv s old bits idx owns ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes,Yl t tab 40=Word nodes/\Yvv t nodes bits idx owns.
Proof.
intros C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Edge Rows Run.
destruct(Yblj s t tab heap old order idx cap stride ret C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run)as(nodes&ord&Ns&_&_&_&_&_&_&Copy&_).
exists nodes;split;[exact Ns|apply(YbnD s t old nodes bits idx owns Rows)].
intros i lane Range Cases;apply Copy;lia.
Qed.
Theorem YbnJ {F}(s t:state 64 F)tab nodes order next cap bit bits ret owns:Ynf tab nodes order cap ->w2n next<=cap ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEg s tab next(n2w cap) ->Yan s tab 40 nodes ->Yvv s nodes bits next owns ->bit<>bits ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->Yvv t nodes bits(next+n2w 1)%w owns.
Proof.
intros R Ix C T B Head Ns Rows Diff Run.
destruct(YbYR s t tab nodes order next cap bit ret R Ix C T B Head Ns Run)as(_&Tag&_&Old&_).
destruct R as(_&_&Room);change(w2n Yy)with 2952790016 in Room.
apply(YbnE t nodes bits next _ owns).
- apply Yq;change(dimword 64)with 18446744073709551616;lia.
- apply(YbnD s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v E;unfold YfZ in Tag,E;congruence.
Qed.
End QaEQ.
Module QaER.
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
Import QT QU QN Qax QBQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qt2 Qa7 Qbg Qap Qbe QgI QAI QtZ QdH.
Import Q6R QlW QEB Q4a Q30 QaEP QaEQ QqF.
Theorem YbnK {F}(s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret owns:let bits:=(n2w size*n2w 8)%w in Yy9 s tab ni size stride keys nodes order count cap ->YLx s nodes root bits cap live tag ->w2n nl<=cap ->~live ni ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEg s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Yvv s nodes bits ni owns ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Yvv t nodes bits(ni+n2w 1)%w owns.
Proof.
intros bits Layout Tree BL Fresh Sub Par Strict Head Code Bit T L N P Rows Run.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&Top&Bound&_).
assert(Small:w2n d<w2n bits)by(pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(YbYR entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&_).
pose proof(YbnJ entry z tab nodes order ni cap d bits(ValWord ni)owns Ranges BI Code eq_refl eq_refl Head Ns Rows ltac:(intro E;rewrite E in Small;lia)Call)as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bound p Valid)]).
pose proof Ranges as(_&_&End);change(w2n Yy)with 2952790016 in End.
apply(YbnG pre fin tab nodes order cap ni nl n p ret bits(ni+n2w 1)%w owns Ranges ltac:(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia)BI BL(Bound n Sub)BP).
- change(~YfZ z nodes ni 24 bits);unfold YfZ in Internal;intro E;unfold YfZ in E;rewrite Internal in E;injection E as Eq;rewrite Eq in Small;lia.
- destruct Par as[(-> &_)|(Valid&Cut&_)];[now left|right].
pose proof(proj1(proj1(Ordered p Valid)))as Tag;change(~YfZ z nodes p 24 bits);unfold YfZ.
rewrite Other by(first[exact BP|intro E;subst p;contradiction|lia]);change(~YfZ s nodes p 24 bits);unfold YfZ in Tag|- *;rewrite Tag;intro E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Kept.
- apply Yat;[discriminate|exact T].
- apply(YdB pre tab 40 nodes ltac:(apply Yat;[discriminate|exact T]));[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|change(Yl z tab 40=Word nodes);rewrite Header by lia;exact(proj2 Ns)].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaER.
Module QaES.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH QZ.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qax Qd1 QQ QZ Qae QiF Qaa Qad QN QT Qa7 Qbg Qap Qbe QpR QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QpR QaL QeE QdQ Q8N Q4a Q30 QTh QaE4 Q6U QaEQ QqF QaCK.
Theorem YbnL {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret bits owns:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->w2n idx=cap+1 ->Yvv s old bits idx owns ->d<>bits ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->exists nodes,Yan t tab 40 nodes/\Yvv t nodes bits(idx+n2w 1)%w owns.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Edge Rows Diff Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybll entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &nodes&ord&Layout2&Stage2&Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(Y1N pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout as(Ranges&_&_&_&_&_&_&_& [_ Old] &_& [_ Ord]).
destruct(YbnI entry z tab heap old order idx cap stride(ValWord idx)bits owns C Ranges Old Ord eq_refl Head Hp Lim Al AO End ltac:(lia)Fit Large Edge Rows Call)as(ns&Stored&Kept).
pose proof Layout2 as(R2&_&_&_&_&_&_&_&Slot&_).
assert(Same:ns=nodes)by(pose proof(proj2 Slot)as S;change(Yl z tab 40=Word nodes)in S;congruence).
subst ns.
destruct(YbcL pre fin tab nodes ord idx(2*cap)d ret R2 ltac:(lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Slot Tail)as(_&Tag&Header&Other&_).
exists nodes;split.
- change(Yan fin tab 40 nodes);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Slot)|rewrite Header by lia;exact(proj2 Slot)].
- apply(YbnE fin nodes bits idx _ owns).
+apply Yq;destruct R2 as(_&_&B);change(w2n Yy)with 2952790016 in B;change(dimword 64)with 18446744073709551616;lia.
+apply(YbnD pre fin nodes nodes bits idx owns Kept);intros i lane I Case;apply Other;[lia|intro E;subst i;lia|lia].
+intros v E;unfold YfZ in E,Tag;congruence.
Qed.
End QaES.
Module QaET.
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
Import QmZ Qbg QaP Qf0 QpE QJ.
Import alignment.
Import QU QiF QN QT Qt2 Qa7 Qbg Qap Qbe QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QaCL QqF QaEP QAI.
Theorem YbnM {F}(s t:state 64 F)tab keys nodes ord root size stride pos ni nl n p d cap live tag next owns ret:let bits:=(n2w size*n2w 8)%w in YbcM s tab keys nodes ord root size stride pos ni nl n p d cap live tag ->live n ->w2n d<w2n bits ->w2n next<=cap+1 ->w2n nl<=cap ->Yvv s nodes bits next owns ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->Yvv t nodes bits next owns.
Proof.
intros bits((R&BI&_&_&_&_&_&_&_&NS&_) & (_& (Tree&Top&Bounds&_) &_) &Parent& (Node&_) &_)Live Strict End BL Rows T I L N P Run.
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
apply(YbnG s t tab nodes ord cap ni nl n p ret bits next owns R End BI BL(Bounds n Live)BP).
- intro E;unfold YfZ in Node,E;rewrite Node in E;injection E as Eq;rewrite Eq in Strict;lia.
- destruct Parent as[(-> &_)|(Valid&Cut&_)];[now left|right].
pose proof(proj1(proj1(Tree p Valid)))as Tag;unfold YfZ in Tag;intro E;unfold YfZ in E;rewrite Tag in E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Rows.
- exact T.
- exact(YdB s tab 40 nodes T(proj1 NS)(proj2 NS)).
- exact I.
- exact L.
- exact N.
- exact P.
- exact Run.
Qed.
End QaET.
Module QaEU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qax Qd1 QQ Qae QiF Qaa Qad QN QT Qa7 Qbg Qap Qbe QpR QlA QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QlW QQ Qaa QpR QeE QdQ Q8N Q4a Q30 QAI QQM QaE9 Q9j QRn Q55 QaES QaET QqF.
Theorem YbnN {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret owns:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yjl cap stride ->YjV cap stride ->w2n idx=cap+1 ->Yvv s old(n2w size*n2w 8)%w idx owns ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Yvv t nodes(n2w size*n2w 8)%w(idx+n2w 1)%w owns/\YE5 t tab nodes ord(Yrn p idx root)(n2w size)count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Edge Rows Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybm4 entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &moved&ord&Layout& (Root&Tree&Leaf&Back&Entries) &Parent&Internal&D8&D16).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(D:w2n d<w2n((n2w size:word 64)*n2w 8)%w)by(pose proof Stage as(_& (Tr&_) &_);pose proof(proj1(proj2(Tr n Sub)));lia).
destruct(YbnL entry z tab heap keys old order root size pos nl idx cap stride live tag p n d(ValWord idx) (n2w size*n2w 8)%w owns M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Edge Rows ltac:(intros E;rewrite E in D;lia)Call)as(ns&S&Kept).
assert(NS:ns=moved)by(destruct Layout as(_&_&_&_&_&_&_&_&_& [_ X] &_);destruct S as[_ Y];rewrite X in Y;now injection Y).
subst ns;exists moved,ord;split.
{ apply(YbnM pre fin tab heap moved ord root size stride pos idx nl n p d(2*cap)live tag(idx+n2w 1)%w owns ret).
- exact(conj Layout(conj(conj Root(conj Tree(conj Leaf(conj Back Entries))))(conj Parent(conj Internal(conj D8 D16))))).
- exact Sub.
- exact D.
- destruct Layout as((_&_&Room) &_);change(w2n Yy)with 2952790016 in Room;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- exact Kept.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail. }
change(YE5 fin tab moved ord(Yrn p idx root)(n2w size)count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w)).
apply(YbaP pre fin tab moved ord heap size stride(2*cap)root count idx nl n p d live tag ret Layout Root Tree NZ ltac:(lia)ltac:(intro E;rewrite E in Bound;lia)IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(Ylv z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Entries.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaEU.
Module QaEV.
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
Import QT QU QN Qax QBQ Qd1 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QpR QAI Qfg QaL QtZ QdH.
Import Q6R QlW QaBK Q6U QaAe QCx QdQ QaBL QoS Q4a Q30.
Import alignment.
Import Parameters.
Import Q8N QeE QpR QaCc QaEJ QaCb QaER QaEU QaEQ QqF.
Theorem YbnO {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap root next n p d live tag value ret owns:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->0<w2n next<=cap ->w2n pos<cap ->2<=cap -> (forall i,live i ->0<w2n i<w2n next) ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "value")value ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Yvv s nodes bits next owns ->owns value ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Yan t tab 64(ni+n2w 1)%w/\exists ns,Yan t tab 40 ns/\Yvv t ns bits(ni+n2w 1)%w owns.
Proof.
intros ni count bits Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Bound Pos Min Before Sub Par Strict Hp Lim KB An Ao End M T Bit V N P Rows New Run.
assert(Free:~live next)by(intro H;specialize(Before next H);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i H E;specialize(Before i H);subst i;change(0<0<w2n next)in Before;lia).
assert(LZ:next<>n2w 0)by(intro E;rewrite E in Bound;change(0<0<=cap)in Bound;lia).
split.
{ pose proof(Before n Sub)as BN;assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
assert(Floor:w2n tab+88<=w2n heap)by(destruct Ranges as(Floor&NR&OR);lia).
assert(Header:exists c,Ydd t tab(n2w 0)(ni+n2w 1)%w c stride).
{ destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(YbmL s t tab heap keys nodes order pos size stride cap next n p d(Word value)ret(conj Lay Head)Hp Floor Lim Min Edge Pos ltac:(lia)BP M T Bit V N P Run)as(ns&ord&_&Done);eauto.
- destruct(Ybd0 s t tab keys nodes order pos size stride cap next n p d(Word value)ret(conj Lay Head)ltac:(lia)Pos ltac:(lia)BP M T Bit V N P Run)as(_&Done);eauto. }
destruct Header as(c&H);apply H;right;left;reflexivity. }
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7P entry z tab next size stride keys nodes order pos cap(Word value)id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbXL entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(Yba7 entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(Yba8 entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YbnH entry z tab next size stride keys nodes order pos cap value(ValWord next)owns M eq_refl eq_refl Head B Pos Lay ltac:(rewrite<-word_mul_n2w;exact Rows)New Call)as More.
change(Yvv pre nodes(n2w(size*8))ni owns)in More;rewrite<-word_mul_n2w in More.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- assert(Fits:Yjl cap stride/\YjV cap stride).
{ unfold Yjl,YjV;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
destruct(YbnN pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret owns(YI _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)ltac:(lia)More Tail)as(ns&ord&Done&_&_&_&_&Node&_).
exists ns;split;[exact Node|exact Done].
- assert(S:Yy9 pre tab ni size stride keys nodes order count cap)by(apply Y1N;[exact Layout|lia]).
assert(H:YEg pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(Code:code pre=Yi)by exact(proj1(YI _ _ _ _ Call M)).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
pose proof(Ybcz pre fin tab keys nodes order count size stride cap ni next n p d ret(conj Layout Next)ltac:(lia)B(Bounds n Sub)BP Code Tp Dp(YaS _ _ _)Np Pp Tail)as((_&_&_&_&_&_&_&_&Ns&_) &_).
exists nodes;split;[exact Ns|].
exact(YbnK pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret owns S Tr B ltac:(intro I;specialize(Before ni I);lia)Sub Pr Strict H Code Dp Tp(YaS _ _ _)Np Pp More Tail).
Qed.
End QaEV.
Module Qpa.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad Qt2 Qa7 Qap Qbe QgI QeE QAI QaL QdH.
Import QlW Q6R Q4a Q30.
Import alignment.
Import QnW QnD QaBo Q8B.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdQ.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBk QaBh QBn Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaEV QqF.
Definition Yhr {F}(s:state 64 F)tab bits owns:=exists nodes next,Yan s tab 40 nodes/\Yan s tab 64 next/\Yvv s nodes bits next owns.
Theorem YbnP {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->Yvv s nodes bits next owns ->owns value ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->Yhr t tab bits owns.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Rows New Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbbE s t YjD nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 nodes T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:Ya u(strlit "value")value)by(unfold Ya;rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Post:Yhr fin tab bits owns).
{ assert(Result:Yan fin tab 64(ni+n2w 1)%w/\exists ns,Yan fin tab 40 ns/\Yvv fin ns bits(ni+n2w 1)%w owns).
{ apply(YbnO u fin tab heap keys nodes order pos size stride cap root next i p d live tag value ret owns);try assumption;try lia.
all:first[change(YdN(Yj u)tab keys nodes order pos size stride cap)|change(YE5(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydd(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Ymz(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(Yn(Yj u)heap)|change(Yvv(Yj u)nodes bits next owns)];rewrite Fr;assumption. }
destruct Result as(Next&ns&Slot&Keep);exists ns,(ni+n2w 1)%w;auto. }
change(Yhr(Yj t)tab bits owns);rewrite<-Final;exact Post.
Qed.
End Qpa.
Module QaEW.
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
Import QN QT QU QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkb Qab.
Import alignment.
Import QiP.
Import Qfg QqF QP7 Qjj Qam QaBy Qvz QQO.
Theorem YbnQ {F}(s t:state 64 F) (nodes order:word 64)cap idx value ret bits next owns:w2n nodes+(cap+1)*32<=w2n order ->w2n next<=cap+1 ->w2n idx<=cap ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->Ya s(strlit "value")value ->Yvv s nodes bits next owns ->owns value ->evaluate(YQf,s)=(Some(panSem.Return ret),t) ->Yvv t nodes bits next owns.
Proof.
intros Room Bound Ix Nodes Leaf V Rows New Run.
change(evaluate(Seq(Store Ybbh(Var Local(strlit "value"))) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
assert(A:eval s Ybbh=Some(ValWord(Yb6 nodes idx(n2w 8)))).
{ unfold Ybbh;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
destruct(Ybmi s u Ybbh(Var Local(strlit "value"))_(Word value)A V Write)as(_&Written&Old).
change(Yvv u nodes bits next owns);intros i v I Tag Val;unfold YfZ in*.
destruct(decide(Yb6 nodes i(n2w 8)=Yb6 nodes idx(n2w 8)))as[Eq|Diff].
- rewrite Eq,Written in Val;injection Val as<-;exact New.
- apply(Rows i v I);unfold YfZ.
+rewrite<-Old;[exact Tag|]. intro E.
destruct(YbYP nodes order cap i idx 24 8 Room ltac:(lia)Ix ltac:(lia)ltac:(lia)E);discriminate.
+rewrite<-Old by exact Diff;exact Val.
Qed.
End QaEW.
Module QaEX.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad Qt2 Qa7 Qbg Qap Qbe QgI QeE QdH.
Import Q6R.
Import alignment.
Import QnD QQl Q8B.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdQ.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBh Qab QaCc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QOC QQO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QqF Qpa QaEW.
Theorem YbnR {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdN s tab keys nodes order pos size stride cap ->Ywt s tab nodes order root size pos cap live tag stored ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->Yvv s nodes bits next owns ->owns value ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->Yhr t tab bits owns.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T V Key Len Width Leaf Live Tag A Path Rows NewValue Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Lp:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vp:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(Ybd1 pre fin tab keys nodes order pos size stride cap next leaf(Word value)ret(conj Lay Head)ltac:(lia)Tp Lp Vp Up)as(Layout&Header).
pose proof Layout as(_&_&_&_&_&_&_&_&Ns&_).
pose proof Lay as((_&NR&_) &_&_&_&_&_&_&_&Os&_).
change(Yhr(Yj t)tab bits owns);rewrite Frame.
exists nodes,next;split;[exact Ns|split;[apply Header;right;left;reflexivity|]].
exact(YbnQ pre fin nodes order cap leaf value ret bits next owns NR ltac:(lia)ltac:(lia) (YdB pre tab 40 nodes Tp(proj1 Os)(proj2 Os))Lp Vp Rows NewValue Up).
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybc8 _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
change(Yhr(Yj t)tab bits owns);rewrite Frame.
exact(YbnP pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path Rows NewValue New).
Qed.
End QaEX.
Module QaEY.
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
Import QT QU QN Qax QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad Qa1 Qt2 Qa7 Qbg Qap Qbe QgI QeE Qe6 QaL QdH.
Import Q6R.
Import alignment.
Import QnD Q7T Q8B.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdQ.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBh Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QOC QQO QaCG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCH QVX QsX Qy1 Qho Qeg QqF Qpa QaEX.
Theorem YbnS {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret owns:Yxu s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->YlI size ->Yvv s nodes(n2w size*n2w 8)%w next owns ->owns value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhr t tab(n2w size*n2w 8)%w owns.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Limit Base An Ao BeforeEnd M T V K Width Rows New Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yhr last tab(n2w size*n2w 8)%w owns).
apply(YbnR st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns).
- change(YdN(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbcH s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Limit.
- exact Base.
- exact An.
- exact Ao.
- exact BeforeEnd.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold Ya,st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- change(Yvv(Yj st0)nodes(n2w size*n2w 8)%w next owns);rewrite F0;exact Rows.
- exact New.
- exact End.
Qed.
End QaEY.
Module Qth.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qbg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qeg Qae Qkl Qkb Qab.
Import alignment.
Import QfT QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC QgU QhU Q94 QqF Qpa QaEY Qde QaL Qvg.
Lemma YbnT {F}(s:state 64 F)tab ns next bits owns:Yan s tab 40 ns ->Yan s tab 64 next ->Yhr s tab bits owns ->Yvv s ns bits next owns.
Proof.
intros[_ N] [_ H] (other&bound& [_ A] & [_ B] &Rows).
rewrite N in A;rewrite H in B;injection A as<-;injection B as<-;exact Rows.
Qed.
Lemma YbnU {F}(s:state 64 F)tab hp size stride P owns:YJk s hp tab size stride P ->Yhr s tab(n2w size*n2w 8)%w owns ->YmE s tab owns.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&_)Rows;right.
pose proof Ready as(((_&_&_&_&_&_&_&_&Ns&_) &Head) &_).
apply(YbnC s tab ks ns ord size stride(2*half)pos next owns Ready).
rewrite<-word_mul_n2w;apply(YbnT s tab ns next _ owns Ns);[apply Head;right;left;reflexivity|exact Rows].
Qed.
Theorem YbnV {F}(s t:state 64 F)tab heap size stride segments key value ret owns: (YBI s heap tab size stride segments \/ (YJk s heap tab size stride(Yxb segments tab stride) /\ Yhr s tab(n2w size*n2w 8)%w owns)) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YlI size ->owns value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhr t tab(n2w size*n2w 8)%w owns.
Proof.
intros[Empty|(Table&Rows)]Hp Limit Base M T K V Width New Run.
- destruct Empty as(ks&ns&ord&half&Lay&Head&Empty&Min&_).
set(cap:=2*half)in*.
destruct(YbXP s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(_&Layout&Done&_).
pose proof(Ybmo s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as Stored.
destruct Layout as(_&_&_&_&_&_&_&_&Ns&_).
exists ns,(n2w 2);split;[exact Ns|split;[apply Done;right;left;reflexivity|]].
intros i v I Tag Val;change(0<w2n i<2)in I;assert(E:i=n2w 1)by(apply word_eq_w2n;change(w2n i=1);lia).
subst i;unfold YfZ in Val;rewrite Stored in Val;injection Val as<-;exact New.
- destruct Table as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as(((_&Floor&_&_&_&_&_&_&Ns&_) &Head) &_).
exact(YbnS s t tab heap ks ns ord pos size stride(2*half)next value key ret owns Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Limit ltac:(lia)An Ao End M T V K Width(YbnT s tab ns next _ owns Ns(Head 64 next(or_intror(or_introl eq_refl)))Rows)New Run).
Qed.
End Qth.
Module QZI.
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
Import QN QT QU QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV Qeg Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qde QVb.
Section UnionLifecycle.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N) (owns:word 64 ->N ->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:YlI size.
Hypothesis Str:stride=8*lanes.
End UnionLifecycle.
End QZI.
Module QrA.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qde Qth QZI Qpa.
Lemma YbnW {F}(s:state 64 F)tab bits(P Q:word 64 ->Prop): (forall ptr,P ptr ->Q ptr) ->Yhr s tab bits P ->Yhr s tab bits Q.
Proof.
intros Move(ns&next&N&H&Rows);exists ns,next;split;[exact N|split;[exact H|]].
intros i v I Tag Value;apply Move;exact(Rows i v I Tag Value).
Qed.
End QrA.
Module QAp.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab Qh1.
Import alignment.
Import Qox QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qau Qde Qh1.
Theorem YbnX {F}(s t:state 64 F)tab size stride half ret(owns:word 64 ->N ->Prop):let cap:=2*half in mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w cap) ->1<=half ->(cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->size<=stride -> (cap+1)*stride<dimword 64 ->(forall b len,owns b len ->w2n b+len<=w2n tab) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\exists stop,Yn t stop/\aligned 3 stop/\ w2n tab<=w2n stop/\YBI t stop tab size stride owns.
Proof.
intros cap M Hp Base Limit A K C Min Fit Str Width Room Before Run.
assert(Cap:2<=cap)by(unfold cap;lia).
assert(Norm:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
destruct(YbXC s t tab size stride cap ret M Hp Base Limit((proj1(aligned_iff 3 tab))A)K C Cap Fit Str Width Room Run)as(Id&ks&ns&ord&Lay&Head&Empty).
pose proof(YbdR s t tab _ _ ret(proj1 M)Hp Limit K C ltac:(rewrite Norm;exact Fit)Run)as Storage.
rewrite Norm in Storage;destruct Storage as(k&n&o&stop&K0&N0&O0&Ak&An&Ao&Ptr&Al&End).
pose proof Lay as((Low&NR&ORoom) &KF&KN&_&_&_&_& [_ Ks] & [_ Ns] &_& [_ Os]).
rewrite Ks in K0;rewrite Ns in N0;rewrite Os in O0;injection K0 as<-;injection N0 as<-;injection O0 as<-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]]].
exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
intros b len O;specialize(Before b len O);unfold YoY;repeat split;left;lia.
Qed.
End QAp.
Module Qnl.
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
Import QN QT QaQ Qaa QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qdr QdQ Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek QaL Qp4 QZ Qkk Qde QrA Qth.
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->forall b len,Yr5 tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor&Nodes&_) &KeyFloor&Keys&_)End b len Cases;destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma YbnY {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:YBI s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YBI t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall off,off<=80 ->Yl t tab off=Yl s tab off).
{ intros off O;unfold Yl;apply Same;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold YeB;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
End Qnl.
Module QaEZ.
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
Import QT QU QN QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa QN QT Qa7 Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab Qho QFG Qeg Qhg Qdr Qqd QfT Qv1 Qjz QvN QiP Qaa.
Definition YKJ {F}(s:state 64 F)tab keys nodes order cap rows:= (rows=0/\ YeB s tab/\fresh_layout s tab keys nodes order(n2w 0)32 32 cap(n2w 1)) \/exists pos next,Yxu s tab keys nodes order 32 32 cap pos next/\ 1<=w2n pos<=rows/\w2n next=2*w2n pos.
Theorem YbnZ {F}(s t:state 64 F)tab keys nodes order cap rows total key value ret:YKJ s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YBZ tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YKJ t tab keys nodes order cap(rows+1) /\ (forall cell,Y5Y tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Capacity Fits Sep Addr M T V K Run;destruct Index as[(-> &Empty&Lay&Head)|(pos&next&Ready&Count&Frontier)].
- destruct(YbXP s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run)as(_&One).
split;[right;exists(n2w 1),(n2w 2);split;[apply(YbdM t tab keys nodes order 32 32 cap ltac:(lia)One)|change((1<=1<=0+1) /\2=2*1);lia]|].
exact(YbdC s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run).
- assert(Width:YlI 32)by(right;reflexivity).
split;[|exact(YbdK s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)].
right;destruct(Ybd5 s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)as[Same|New].
+exists pos,next;split;[exact Same|lia].
+exists(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact New|].
assert(P:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;lia).
assert(N:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;lia).
rewrite P,Yq by lia;lia.
Qed.
End QaEZ.
Module QaEa.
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
Import QT QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qfg QdH.
Import Q6R QlW QlA.
Import alignment.
Import QnW QpY QnD Q7T Q6C Q8B Qho QFG Q6R Qm8 Qbe QlV.
Theorem Ybna {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:Yxu s tab keys nodes order size stride cap pos next -> (YbZq order cap buf \/w2n buf+bytes<=w2n tab) ->Yeh s t(w2n buf)bytes ->memaddrs t=memaddrs s ->be t=be s ->Yxu t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& (Index&Part&Prefix) &Before)Above Outside Dom Endian.
pose proof Lay as((Lo&NR&OR) &Low&Room&P&Width&_);unfold YbZq in Above.
assert(Frame:forall a,indexed_cell tab nodes order cap a ->memory t a=memory s a).
{ intros a Cell;apply Outside;destruct Cell as[off B|i off BI B|j J].
- rewrite Yq by(pose proof(w2n_lt nodes);lia);lia.
- rewrite(YsI nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia)BI ltac:(rewrite w2n_n2w,N.mod_small;[exact B|change(off<18446744073709551616);lia])).
rewrite w2n_n2w,N.mod_small by(change(off<18446744073709551616);lia);lia.
- rewrite(YPT order j cap OR J);lia. }
assert(New:YE5 t tab nodes order root(n2w size)pos cap live tag)by(apply(YbY9 s t _ _ _ _ _ _ _ _ _ Index);intros a C;split;[apply Frame;exact C|rewrite Dom;auto]).
split.
- apply(Ybcx s t);[|exact(conj Lay Head)];intros off w B _(D&V);split;[rewrite Dom;exact D|unfold Yl;rewrite Frame;[exact V|apply indexed_header;exact B]].
- exists root,live,tag;split;[split;[exact New|]|exact Before].
pose proof Index as(_&_&_&_&_&_&_& (Tree&_&Bounds&_) &_);rewrite word_mul_n2w in Tree.
apply(Ybbo s t nodes nodes(n2w(size*8))live tag Tree(fun i=>slot_address keys i stride)(fun i=>slot_address keys i stride));try assumption.
+intros i b V H;unfold Ylv;rewrite Frame;[reflexivity|apply indexed_node;[exact(Bounds i V)|destruct b;reflexivity]].
+intros i q V Leaf Q;pose proof(Bounds i V)as B;pose proof(N.mul_le_mono_r _ _ stride B)as Prod.
assert(SS:size*8<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small in Q by exact SS.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Slot:w2n(slot_address keys i stride)=w2n keys+w2n i*stride)by(unfold slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(slot_address keys i stride)j)=w2n(slot_address keys i stride)+j)by(apply YA7;pose proof(w2n_lt nodes);nia).
assert(Cell:memory t(byte_align(byte_offset(slot_address keys i stride)j))=memory s(byte_align(byte_offset(slot_address keys i stride)j))).
{ apply Outside;unfold byte_align;rewrite w2n_align;change(w2n(byte_offset(slot_address keys i stride)j)/8*8+8<=w2n buf \/w2n buf+bytes<=w2n(byte_offset(slot_address keys i stride)j)/8*8);lia. }
unfold Ydj,Yio,mem_load_byte;rewrite Dom,Endian;fold j;change(byte_offset(slot_address keys i stride)j)with(slot_address keys i stride+n2w j)%w in Cell;rewrite Cell;reflexivity.
Qed.
Theorem Ybnb {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:Yxu s tab keys nodes order size stride cap pos next ->YbZq order cap buf ->Yeh s t(w2n buf)bytes ->memaddrs t=memaddrs s ->be t=be s ->Yxu t tab keys nodes order size stride cap pos next.
Proof.
intros Ready Above;apply Ybna;[exact Ready|left;exact Above].
Qed.
End QaEa.
Module QaEb.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxe QaQ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDF(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y7K frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDM _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QaZ QaY QgI Qf0 QbC QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8R QKW QjB Qa8S.
Lemma Ybnc {F} (s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n<dimword 64 ->eval s(fst(fst Ya15))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybj _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem Ybnd {F} (s t:state 64 F)base n i:code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(Y3m,s)=(None,t) ->exists end_,Ya t(strlit "i")(n2w end_) /\end_<=n/\n-end_<136/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ forall frame,YiR(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(clock s)as remaining eqn:Rank;revert s t i Rank.
induction remaining as[remaining IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->C Nw I B Le Fit E;unfold Y3m in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ybnc s n i Nw I Le Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as<-;exists i;pose proof(N.mod_le(i+136)(dimword 64)ltac:(discriminate));split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ys8 hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YHL]) (Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya5 _ _ _ _ Body)as(v&Call&Next).
pose proof(Yil _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
destruct(Yc5 _ _ _ _ Next)as(w&V& ->);rewrite(Ybj _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock next<=clock s-1)in Fuel.
set(j:=(i+136)mod dimword 64)in*.
assert(J:Ya next(strlit "i")(n2w j))by(unfold j;rewrite<- (@w2n_n2w 64(i+136)),n2w_w2n;exact Inext).
destruct(IH(clock next)ltac:(lia)next t j eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)J ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k&Id&Bound&Small&Later&Keep).
exists k.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YbIp(dec_clock s)v(local_arg "stp")YHL base C B Call frame D Own).
Qed.
End QaEb.
Module QDB.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaQ QT QN QU.
Open Scope N_scope.
Import QaY QgI Qf0 Qa1 QaB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaA QjB Qr7 Qbe.
Import Qfe ProtectedGlobal Qa4.
Import alignment.
Import QgF Qa8T QN QwJ QaEb.
Lemma Ybne {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1E,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(YdO Y3m Ya1B entry last ret(fun a b v R=>Ys8 Y3m eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybnd entry u st n 0 C Ns Z S ltac:(lia)Fit Loop)as(blocks&Idx&Le&Small&Other&W).
pose proof(YbU(strlit "keccak_pad")_(@YbM F _ 6)Y3m eq_refl entry u None C Loop)as Gu.
refine(YbJE u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbJ3 frame st Rs(proj1 P))Own).
Qed.
Theorem Ybnf {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0m Ya1E))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaG Ya0m _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbJC entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(Yil _ _ _ _ Clear)as Lu.
refine(Ybne u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbIs entry u _ _ W frame(proj1 P)Own).
Qed.
End QDB.
Module QVE.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaQ QT QN QU.
Open Scope N_scope.
Import QaY QgI Qf0 QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaA Qr7 Qbe.
Import Qfe ProtectedGlobal.
Import alignment.
Import QgF QN QaQ QDB.
Lemma Ybng {F} (s t:state 64 F)src len dst st pad out(n:word 64):code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw As Ap Rs Rp Ro E frame P Own.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(Ybnf entry mid st pad out(w2n n)rv C St Pad _ _(w2n_lt n)As Ap Rs Rp Ro R frame P Own)end.
all:rewrite ?n2w_w2n;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ybnh {F} (s t:state 64 F)src len dst st pad out n a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
apply(Ybng s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(Yjx a(memory s a))).
- unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QVE.
Module QaEc.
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
Import QT QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa QN QT Qa7 QaZ Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab QFG Qdr QiP Qaa QZ QaY QgF QaEZ QaEa Qbe QVE QaQ Qfe.
Lemma Ybni {F}(s t:state 64 F)tab keys nodes order cap rows:YKJ s tab keys nodes order cap rows ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->memory t a=memory s a) ->YKJ t tab keys nodes order cap rows.
Proof.
intros Index Dom Endian Keep;destruct Index as[(Rows&Empty&Lay)|(pos&next&Ready&Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo&R&Hi).
assert(Header:forall off,off<88 ->Yl t tab off=Yl s tab off).
{ intros off O;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold YeB;rewrite Header by lia;exact Empty|].
apply(Ybcx s t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D&V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(Ybna s t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)Ready); [right;change(0+w2n tab<=w2n tab);lia|intros a[Bad|Good];[change(w2n a+8<=0)in Bad;lia|apply Keep;exact Good]|exact Dom|exact Endian].
Qed.
Lemma Ybnj {F}(s t:state 64 F)src len dst st pad out n a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad Out Len As Ap S P O Hash;pose proof(w2n_lt a)as Limit.
apply(Ybng s t src len dst st pad out n C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash(Yjx a(memory s a))).
- unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Ybnk {F}(s t:state 64 F)tab keys nodes order cap rows src len dst st pad out n:YKJ s tab keys nodes order cap rows ->code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->YKJ t tab keys nodes order cap rows.
Proof.
intros Index C St Pad Out Len As Ap S P O Hash;destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&B&_).
apply(Ybni s t tab keys nodes order cap rows Index D B);intros a Above.
exact(Ybnj s t src len dst st pad out n a C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash).
Qed.
End QaEc.
Module QaEd.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qk5 Qao Qa8 Qa09.
Definition YAj:=match Ya6F with DecCall _ _ _ _(Dec _ _ _(Seq(While g b)_))=>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Import Parameters SourceSemantics.
Import Qbn.
Definition row_work:=4621034542786344334083133964418385287093167.
Lemma Ybnl {F}:@Yb1 F YA(snd YAj)row_work.
Proof. apply(YdY Yamu Yamv);vm_compute;reflexivity. Qed.
End QaEd.
Module QaEe.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJP Qao Qa09 QaEd.
Import Parameters SourceSemantics.
Import QQ Qdo Qfj QhC Qbn.
Lemma Ybnm {F} guard body base key scale stride byte b: (forall(s t:state 64 F)r,evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7H byte(indexed_address base key scale))=Some v) ->nested_stride base body=Some 0 ->nested_stride key body=Some stride ->0<stride*scale<=32 -> @Yb1 F YA body b ->let cost:=YA(While guard body)in @Yb1 F YA(While guard body) (cost+(cost+b)*Yko(stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y5u base key scale stride st).
assert(bound:h<=cost+(cost+b)*rank s).
{ eapply(Yos YA guard body(fun st k=>mapped st/\ k=rank st)b); [|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(price(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all:destruct(read _ _ _ B ltac:(auto))as[val V];destruct(Ya7I _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhI _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhI _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhI _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
unfold rank,Y5u;rewrite(Yvy _ _ _ _ _ scale p' i'),Ya9f.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya26;assumption.
}
unfold rank,Y5u in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yko;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Lemma Ybnn {F}(s t:state 64 F)r:evaluate(snd YAj,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7H false(indexed_address(strlit "slice_arr")(strlit "i")16))=Some v.
Proof.
intros E Active;change(snd YAj)with(match snd YAj with Seq a b=>Seq a b|p=>p end)in E.
lazymatch type of E with _=>set(a:=match snd YAj with Seq a _=>a|_=>panLang.Skip end);set(b:=match snd YAj with Seq _ b=>b|_=>panLang.Skip end);change(evaluate(Seq a b,s)=(r,t))in E end.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn a)in E;unfold a in E;cbn[snd YAj Ya6F Yh guestFn_nodedb_build body evaluate_body extra.OPT_MMAP]in E.
destruct(eval s(Ya7H false(indexed_address(strlit "slice_arr")(strlit "i")16)))as[v|]eqn:V;[eauto|].
change(eval s(panLang.Load One(indexed_address(strlit "slice_arr")(strlit "i")16))=None)in V.
change(eval s(panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]))=None)in V;rewrite V in E;destruct Active as[->| ->];discriminate.
Qed.
Lemma Ybno {F}:let g:=fst YAj in let b:=snd YAj in @Yb1 F YA(While g b) (YA(While g b)+(YA(While g b)+row_work)*Yko 16).
Proof.
apply(Ybnm _ _(strlit "slice_arr")(strlit "i")16 1 false row_work); [apply Ybnn|reflexivity|reflexivity|split;reflexivity||discriminate|apply Ybnl].
Qed.
End QaEe.
Module QaEf.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao QaEd.
Import Parameters SourceSemantics.
Import QcQ QQ Qdo Qfj Qbn Qay QaEe Qaa.
Definition row_loop:=While(fst YAj)(snd YAj).
Definition counted_database_work n:=YA row_loop+(YA row_loop+row_work)*N.min n(Yko 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->source_work YA row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-YvP w2n st(strlit "i")).
assert(P:k<=YA row_loop+(YA row_loop+row_work)*rank s).
{ refine(Yos YA _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)row_work _ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(Ybnl(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(YhI(strlit "n")(snd YAj)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhI(strlit "i")(snd YAj)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(YxL _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yq by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YI _ _ _ _ Run Map)|];split;[exact Same|rewrite(YxL _ _ _ _ Step);reflexivity]. }
pose proof(@Ybno F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yko 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QaEf.
Module QaEg.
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
Import QT QU QN QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaA QN QT Qa7 Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab Qhg Qqd QiP QaY QaEZ Qbe QaQ QaEc QaA Qa0B.
Theorem Ybnp {F}(s t:state 64 F)tab keys nodes order cap rows total key value tab_exp key_exp val_exp:YKJ s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YBZ tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->eval s tab_exp=Some(ValWord tab) ->eval s key_exp=Some(ValWord key) ->eval s val_exp=Some(Val value) ->evaluate(discard "htab_set"[tab_exp;key_exp;val_exp],s)=(None,t) ->YKJ t tab keys nodes order cap(rows+1) /\ (forall cell,Y5Y tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Room Cap Sep Fit M T K V E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&rv&z&Args&Look&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[injection Look as P L R;subst p ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(LocalT:Ya entry(strlit "t")tab)by reflexivity.
assert(LocalV:FLOOKUP(locals entry)(strlit "value")=Some(Val value))by reflexivity.
assert(LocalK:Ya entry(strlit "key")key)by reflexivity.
destruct(YbnZ entry z tab keys nodes order cap rows total key value rv ltac:(apply(Ybni s entry tab keys nodes order cap rows Index);reflexivity)Row Room Cap Sep Fit M LocalT LocalV LocalK Call)as(New&Frame).
split;[apply(Ybni z _ tab keys nodes order cap(rows+1)New);reflexivity|exact Frame].
Qed.
End QaEg.
Module QaEh.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaA QN QT Qa7 QaZ Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab QiP QaY QaEZ Qbe QaQ QaEc QaA QaEg QaEd QhC QaZ Qa4 Qdd QU QbC.
Definition Ybnq:=indexed_address(strlit "slice_arr")(strlit "i")16.
Definition db_src:=panLang.Load One Ybnq.
Definition db_len:=panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]):exp 64.
Definition db_key:=Var Global(strlit "mpt_hash_scratch"):exp 64.
Definition Ybnr:=discard "keccak256"[db_src;db_len;db_key].
Definition db_set:=discard "htab_set"[Var Local(strlit "t");db_key;Ybnq].
Definition Ybns:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Example db_row_shape:snd YAj=Seq Ybnr(Seq db_set Ybns).
Proof. reflexivity. Qed.
Theorem Ybnt {F}(s t:state 64 F)tab keys nodes order cap rows total base st pad out:YKJ s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->Ya s(strlit "i")(n2w rows) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->evaluate(snd YAj,s)=(None,t) ->YKJ t tab keys nodes order cap(rows+1) /\ (forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a).
Proof.
intros Index Row Room Cap M T Base I St Pad Out As Ap S P O E;rewrite db_row_shape in E.
destruct(Ya5 _ _ _ _ E)as(mid&Hash&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Hset&Inc).
destruct(YbP _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&rt&v&w&Args&_&_&_&Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args];destruct(eval s db_len)as[len|]eqn:L;[|discriminate Args].
destruct(YgT _ _ _ L)as(n& ->).
pose proof(Ybnk s mid tab keys nodes order cap rows db_src db_len db_key st pad out n Index(proj1 M)St Pad Out L As Ap S P ltac:(lia)Hash)as Im.
pose proof(f_equal(@locals 64 F)Eq)as Loc;change(locals mid=locals s)in Loc.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(YbU(strlit "mpt_hash_scratch")_(YbM(strlit "mpt_hash_scratch")6)Ybnr eq_refl s mid _(proj1 M)Hash);exact Out. }
pose proof(w2n_lt tab)as Limit;destruct(Ybnp mid z tab keys nodes order cap rows total out(panSem.Word(Yg1 base(n2w rows)16)) (Var Local(strlit "t"))db_key Ybnq Im Row Room Cap ltac:(right;lia)ltac:(lia) (YI _ _ _ _ Hash M)ltac:(cbn[eval];rewrite Loc;exact T)Key ltac:(apply Yvy;unfold Ya;rewrite Loc;assumption)Hset)as(New&Outside).
destruct(Yc5 _ _ _ _ Inc)as(value&_& ->).
split;[apply(Ybni z _ tab keys nodes order cap(rows+1)New);reflexivity|].
intros a S0 P0 O0 Before;change(memory z a=memory s a);rewrite(Outside a(or_introl Before)).
exact(Ybnj s mid db_src db_len db_key st pad out n a(proj1 M)St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End QaEh.
Module QBk.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qf0 Qd0.
Lemma Ybnu {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) -> (forall s t,P s ->evaluate(body,s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Inv].
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfU body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step _ _(Tick _ Inv)B)Run).
Qed.
End QBk.
Module QaEi.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab QiP QaEZ Qbe QaQ QaEd Qa4 QU QtK QaEh QaEf Qdo QcQ Qd0.
Theorem Ybnv {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a:mapped s ->YKJ s tab keys nodes order cap 0 ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")total ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->2*w2n total+2<=cap ->cap<dimword 64 ->evaluate(row_loop,s)=(None,t) ->memory t a=memory s a/\ YKJ t tab keys nodes order cap(w2n total).
Proof.
intros Map Index Zero Count Tab Base St Pad Out Ast Apad S P O Before Room Cap Run.
set(Inv:=fun(z:state 64 F)i=>mapped z/\ YKJ z tab keys nodes order cap i/\ Ya z(strlit "i")(n2w i) /\ Ya z(strlit "n")total/\ Ya z(strlit "t")tab/\ Ya z(strlit "slice_arr")base/\ FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\ FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ memory z a=memory s a).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|reflexivity|apply conj];assumption||reflexivity).
assert(Loop:forall z u i,Inv z i ->i<=w2n total ->evaluate(row_loop,z)=(None,u) ->memory u a=memory s a/\ YKJ u tab keys nodes order cap(w2n total)).
{ intros z;remember(clock z)as fuel;revert z Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z ->u i(M&Idx&Ix&Nn&T&B&Ks&Kp&Ko&Mem)Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst YAj))as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Fuel in E;[discriminate|apply N.eqb_neq in Fuel].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YAj,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(YfU(snd YAj)eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n total).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Eq;subst v;discriminate On))as(j&n&J&Nw&H).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in Nw.
rewrite Ix in J;rewrite Nn in Nw;injection J as<-;injection Nw as<-;rewrite w2n_n2w,N.mod_small in H by(pose proof(w2n_lt total);lia);exact H. }
destruct(Ybnt(dec_clock z)mid tab keys nodes order cap i(w2n total)base st pad out Idx Lt Room Cap M T B Ix Ks Kp Ko Ast Apad ltac:(lia)ltac:(lia)ltac:(lia)R)as(New&Earlier).
pose proof(evaluate_clock _ _ _ _ R)as C;change(clock mid<=clock z-1)in C.
apply(IH(clock mid)ltac:(lia)mid eq_refl u(i+1));[|lia|exact E].
unfold Inv;refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(_)))))))))).
+exact(YI _ _ _ _ R M).
+exact New.
+pose proof(YhI(strlit "i") (snd YAj)1 eq_refl(dec_clock z)_ Ix)as A;rewrite R,word_add_n2w in A;exact A.
+pose proof(YhI(strlit "n") (snd YAj)0 eq_refl(dec_clock z)_ Nn)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+pose proof(YhI(strlit "t") (snd YAj)0 eq_refl(dec_clock z)_ T)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+pose proof(YhI(strlit "slice_arr") (snd YAj)0 eq_refl(dec_clock z)_ B)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+rewrite(YbU _ _(YbM(strlit "keccak_st")6) (snd YAj)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ks.
+rewrite(YbU _ _(YbM(strlit "keccak_pad")6) (snd YAj)eq_refl(dec_clock z)mid None(proj1 M)R);exact Kp.
+rewrite(YbU _ _(YbM(strlit "mpt_hash_scratch")6) (snd YAj)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ko.
+rewrite(Earlier a S P O Before);exact Mem.
- injection E as<-;split;[exact Mem|].
assert(Not:i=w2n total).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(YQu z(Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x&y&X&Y&Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as<-;injection Y as<-;rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt total);lia);lia. }
subst i;exact Idx. }
exact(Loop s t 0 Start ltac:(lia)Run).
Qed.
End QaEi.
Module QaEj.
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
Import Qam QN QT.
Open Scope N_scope.
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QaB Qaa QQ Qaj Qdb QcL.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaO QgI Qf0 QtU QbX QdV QgM.
Import QgO Qax Qad QiF Qae Qbg.
Lemma Ybnw {F} vs pc ls rt(s t:state 64 F)ret:lookup_code Yi(strlit "alloc")vs=Some(pc,(ls,rt)) ->code s=Yi ->evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros L C Run;pose proof L as Shape;unfold lookup_code in Shape;rewrite Yey in Shape.
destruct(_&&_)%bool eqn:B in Shape;[|discriminate];apply Bool.andb_true_iff in B as[_ OK];apply bool_decide_spec in OK.
inversion OK as[|? arg ? rest Eq Nil];subst;inversion Nil;subst;destruct arg as[[bytes]| |];try discriminate Eq.
injection Shape as<- <- <-;lazymatch type of Run with evaluate(_,?st)=_=>destruct(Yd8 st t bytes ret C eq_refl Run)as(p&_&_&_&_&Mem&_);exact Mem end.
Qed.
Definition Ybnx {F}(p:prog 64):=forall(s t:state 64 F)tab ret,mapped s ->Ya s(strlit "t")tab ->w2n tab+88<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Lemma Ybny {F} e:@Ybnx F(panLang.Return e).
Proof.
intros s t tab ret M T Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate];destruct(_<=? _)in E;[injection E as _<-;reflexivity|discriminate].
Qed.
Lemma Ybnz {F} k sh e q:k<>strlit "t" ->@Ybnx F q ->@Ybnx F(Dec k sh e q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&_&Body& ->).
exact(IH(set_var k v s)z tab ret M(Yat _ _ _ _ _ Ne T)Fit Body).
Qed.
Lemma Ybo0 {F} k sh args q:k<>strlit "t" ->@Ybnx F q ->@Ybnx F(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;pose proof(Ybnw _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "t")tab)by(apply Yat;[exact Ne|exact T]).
intros cell Low;change(memory last cell=memory s cell);rewrite(IH bound last tab ret(YI _ _ _ _ Call M)Tb Fit Body cell Low);change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Lemma prefix_store {F} e off q:off<88 ->@Ybnx F q -> @Ybnx F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab ret M T Fit Run cell Low;destruct(Yc4 _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(Ybr _ _ _ _ Put)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
rewrite(IH u t tab ret(YI _ _ _ _ Put M)Tu Fit Tail cell Low).
eapply(YtE s u _ _(tab+n2w off)%w(w2n tab)M(Ybj _ _ _ _ T));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma prefix_read {F} a q:falls_through a=true ->YmY no_reads a=true ->QaN.framed(strlit "t")a=true -> @Ybnx F q ->@Ybnx F(Seq a q).
Proof.
intros Flow Read Frame IH s t tab ret M T Fit E;destruct(YaG _ _ _ _ _ Flow E)as(u&A&B).
pose proof(YgH _(@Yh3 F)_ Read _ _ _(proj1 M)A)as MG.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(QaN.Ybg _ _ Frame _ _ _ A Logic.I);exact T).
intros cell Low;rewrite(IH u t tab ret(YI _ _ _ _ A M)Tu Fit B cell Low),(f_equal fst MG:memory u=memory s);reflexivity.
Qed.
Lemma Ybo1 {F}:@Ybnx F constructor_tail.
Proof.
unfold constructor_tail,Yh;cbn[guestFn_htab_new body].
repeat first[apply Ybny|apply Ybnz;[discriminate|]|apply Ybo0;[discriminate|]|lazymatch goal with|- Ybnx(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(prefix_store e off q);[vm_compute;reflexivity|]end|apply prefix_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem Ybo2 {F}(s t:state 64 F)tab ret:mapped s ->Yn s tab ->w2n tab<=w2n Yy ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Hp Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st mid(n2w 88)val(proj1 M)eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n tab+88<=w2n(Yac tab(n2w 88)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
intros cell Low;change(memory last cell=memory s cell);rewrite(Ybo1 bound last tab ret(YI _ _ _ _ Call M) (YaS _ _ _)ltac:(pose proof(w2n_lt(Yac tab(n2w 88)));lia)Body cell Low).
change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End QaEj.
Module QE3.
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
Import QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEj QaS.
Definition Ybo3 {F}(p:prog 64):=forall(s t:state 64 F)a,mapped s ->YaJ(w2n a+8)(globals s) ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma Ybo4 {F} kind key f args:(f=strlit "htab_new" \/f=strlit "alloc") -> @Ybo3 F(Call(Some(Some(kind,key),None))f args).
Proof.
intros Fn s t a M(hp&Hp&Low&Hi)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
assert(Mem:memory z a=memory s a).
{ rewrite(proj1 M)in L;destruct Fn as[-> | ->].
- assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[|discriminate L]. injection L as P _ _;subst pc.
exact(Ybo2(set_locals ls(dec_clock s))z hp _ M Hp Hi Run a Low).
- rewrite(Ybnw vs pc ls rt(dec_clock s)z _ L(proj1 M)Run);reflexivity. }
destruct kind;exact Mem.
Qed.
Lemma Ybo5 {F} key e:@Ybo3 F(Assign Global key e).
Proof.
intros s t a M Hp Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e);[|discriminate Run].
destruct(is_valid_value _ _ _ _);[injection Run as<-;reflexivity|discriminate Run].
Qed.
End QE3.
Module Qfn.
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
Import QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qad QaS Qo8 Qbq QcL QaB QdV Qaa QE3 Qag.
Definition YVF(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "trap_with")||bool_decide(f=strlit "htab_new").
Definition YRF key w:exp 64:=Op Add[Var Global key;panLang.Const w].
Definition Ybo6 {F}(key:varname)(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64),mapped s ->YaJ(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n a+8<=w2n ptr ->w2n ptr<=w2n Yy ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma Ybo7 {F} key p:@Ybo3 F p ->@Ybo6 F key p.
Proof. intros P s t a ptr M F0 K Lo Hi Run;exact(P s t a M F0 Run). Qed.
Lemma Ybo8 {F} key w e:w2n w<128 ->@Ybo6 F key(Store(YRF key w)e).
Proof.
intros Small s t a ptr M H K Low High E.
apply(YtE s t(YRF key w)e(ptr+w)%w(w2n ptr)M).
- unfold YRF;cbn[eval extra.OPT_MMAP];rewrite K;change(Some(ValWord(ptr+(w+n2w 0))%w)=Some(ValWord(ptr+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite<- (n2w_w2n w)at 1;rewrite Yq;[lia|change(w2n Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia].
- exact E.
- lia.
Qed.
Definition Ybo9 {F} key(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64)ret,mapped s ->YaJ(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n a+8<=w2n ptr ->w2n ptr<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YboA {F} key e:@Ybo9 F key(panLang.Return e).
Proof. intros s t a ptr ret M H K L B E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma YboB {F} key head tail:falls_through head=true ->arena_check YbdS head=true ->List.forallb(entry_ok key YVF)(functions guestAst)=true ->keeps_key key YVF head=true ->@Ybo6 F key head -> @Ybo9 F key tail ->@Ybo9 F key(Seq head tail).
Proof.
intros Fall Check Closed Key Head Tail s t a ptr ret M Floor K L Hi E.
destruct(YaG head tail s t ret Fall E)as(u&H&T).
rewrite(Tail u t a ptr ret(YI _ _ _ _ H M) (Y4D s u head _ _ Check M Floor H(or_introl eq_refl))ltac:(rewrite(Yao key _ Closed(head,s) (proj1 M)Key _ _ H);exact K)L Hi T).
exact(Head s u a ptr M Floor K L Hi H).
Qed.
Fixpoint after_global_alloc key(p:prog 64):option(prog 64):=match p with|Seq a b=>match a with Call(Some(Some(Global,k),None))f _=>if bool_decide(k=key/\f=strlit "alloc")then Some b else after_global_alloc key b|_=>after_global_alloc key b end|Dec _ _ _ b|DecCall _ _ _ _ b=>after_global_alloc key b|_=>None end.
Definition YB7:=match after_global_alloc(strlit "bs")(Yh guestFn_state_init)with Some p=>p|_=>panLang.Skip end.
Example block_state_unchanged_by_tables:List.forallb(entry_ok(strlit "bs")YVF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YboC {F}:@Ybo9 F(strlit "bs")YB7.
Proof.
unfold YB7,after_global_alloc,Yh;cbn[guestFn_state_init body].
repeat first[apply YboA|apply YboB;[reflexivity|vm_compute;reflexivity|exact block_state_unchanged_by_tables|vm_compute;reflexivity|first[apply Ybo8;vm_compute;reflexivity|apply Ybo7;first[apply Ybo5|apply Ybo4;first[left;reflexivity|right;reflexivity]]]|]].
Qed.
End Qfn.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab QaS.
Import alignment.
Import Qox QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp Qbj Qo8 QzI Qnl.
Definition YBT(_:word 64)(_:N):Prop:=False.
Definition YboD size stride half:=let cap:=2*half in bool_decide(1<=half/\(cap+1)*32<dimword 64/\table_stride(n2w size)=n2w stride/\ size<=stride/\(cap+1)*stride<dimword 64).
Definition YI6 size half:list(exp 64):=[panLang.Const(n2w size);panLang.Const(n2w(2*half))].
Definition YboE size half:prog 64:=panLang.Call(Some(Some(Local,strlit "t"),None))(strlit "htab_new")(YI6 size half).
Definition Yzs {F}(s:state 64 F)tab stop size stride:=Yn s stop/\aligned 3 stop/\ w2n tab+88<=w2n stop<=w2n Yy/\ YBI s stop tab size stride YBT.
Theorem Y6v {F}(s t:state 64 F)tab size stride half ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->YboD size stride half=true ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w(2*half)) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\exists stop,Yzs t tab stop size stride.
Proof.
intros M Hp Base Limit Al Ok K C Run;apply bool_decide_spec in Ok as(Min&Fit&Str&W&Size).
destruct(YbnX s t tab size stride half ret YBT M Hp Base Limit Al K C Min Fit Str W Size ltac:(intros b len X;contradiction)Run)as(Id&stop&Ptr&A&Grow&Empty).
pose proof Empty as(ks&ns&ord&h& ((Floor&NR&_) &_) &_&_&_&_&_&_&End&_).
assert(Credit:YaJ(w2n tab)(globals t)).
{ apply(Y4D s t(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M);[exists tab;split;[exact Hp|lia]|exact Run|right;exists ret;reflexivity]. }
destruct Credit as(q&P&Low&Fits);rewrite Ptr in P;injection P as<-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact A|split;[lia|exact Empty]]]].
Qed.
Lemma YboF {F}(s t:state 64 F)tab size stride half:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->YboD size stride half=true ->evaluate(YboE size half,s)=(None,t) ->Ya t(strlit "t")tab/\(exists stop,Yzs t tab stop size stride) /\ forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M Hp Low Hi Al Ok Run;destruct(Ydh s t(Some(strlit "t"))_ _ Run)as(p&ls&sh&ret&fin& (vs&A&Lookup&Tick) &E&Frame&Loc).
cbn[YI6 extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st)in E end.
destruct(Y6v en fin tab size stride half ret M Hp Low Hi Al Ok eq_refl eq_refl E)as(-> &stop&New).
split;[unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exists stop;change(Yzs(Yj t)tab stop size stride);rewrite Frame;exact New.
- intros a Fits;change(memory(Yj t)a=memory s a);rewrite Frame;exact(YbkA en fin tab _ a M Hp Hi Fits E).
Qed.
End Qcq.
Module QaT.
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
Import QN QT QU QaQ Qaa QiF Qef QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qdr QdQ Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qvz Qfn Qcq QZ QaL.
Lemma YQC {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:YBI s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s -> (forall off,off<=80 ->Yl t tab off=Yl s tab off) ->YBI t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Cell.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold YeB;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
Record record_table:= {
record_offset:N;record_key_size:N;record_stride:N;record_half:N }.
Definition YboG record row:=panLang.Store(YRF record(n2w(record_offset row))) (Var Local(strlit "t")).
Definition YCS {F}(s:state 64 F)(record tab endp:word 64)(row:record_table) :=Yan s record(record_offset row)tab/\w2n tab+88<=w2n endp/\ YBI s endp tab(record_key_size row)(record_stride row)YBT.
Lemma YboH {F}(s t:state 64 F)record name tab endp width row:FLOOKUP(globals s)name=Some(ValWord record) ->Ya s(strlit "t")tab ->record_offset row+8<=width ->w2n record+width<=w2n tab ->Yzs s tab endp(record_key_size row)(record_stride row) ->evaluate(YboG name row,s)=(None,t) ->YCS t record tab endp row/\globals t=globals s/\locals t=locals s/\ forall a,a<>(record+n2w(record_offset row))%w ->memory t a=memory s a.
Proof.
intros Rec T Off Base(Hp&Al&Bounds&Layout)Run.
assert(Addr:eval s(YRF name(n2w(record_offset row)))=Some(ValWord(record+n2w(record_offset row))%w)).
{ unfold YRF;cbn[eval extra.OPT_MMAP];rewrite Rec;change(Some(ValWord(record+(n2w(record_offset row)+n2w 0))%w)=Some(ValWord(record+n2w(record_offset row))%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Ybmi s t _(Var Local(strlit "t"))_(Word tab)Addr T Run)as(D&Cell&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(UG:locals t=locals s/\globals t=globals s)by(exact(Ybr _ _ _ _ Run)).
split;[split;[split;[rewrite Dom;exact D|exact Cell]|split;[lia|]]|tauto].
apply(YQC s t endp endp tab _ _ _ Layout ltac:(lia)Dom).
intros k K;unfold Yl;apply Other;intro E;apply(f_equal w2n)in E.
rewrite !Yq in E by(pose proof(w2n_lt endp);lia);lia.
Qed.
End QaT.
Module QeZ.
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
Import QN QT QaQ Qad Qaa QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QZ QaT.
Fixpoint records_in_order {F}(s:state 64 F)(base lo hi:word 64)(rows:list record_table):Prop:=match rows with|[]=>w2n lo<=w2n hi|r::more=>exists tab stop,w2n lo<=w2n tab/\YCS s base tab stop r/\ w2n stop<=w2n hi/\records_in_order s base stop hi more end.
Definition YboI(base a:word 64)(rows:list record_table):=forall r,List.In r rows ->a<>(base+n2w(record_offset r))%w.
Definition YboJ {F}(s t:state 64 F)(base initial last:word 64)rows:=Yn t last/\aligned 3 last/\w2n initial<=w2n last<=w2n Yy/\ records_in_order t base initial last rows/\ forall a,w2n a+8<=w2n initial ->YboI base a rows ->memory t a=memory s a.
Lemma YboK {F}(s u t:state 64 F)base tab stop last width row rows: (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) ->w2n base+width<=w2n tab ->YCS u base tab stop row ->memaddrs t=memaddrs u -> (forall a,w2n a+8<=w2n tab ->a<>(base+n2w(record_offset row))%w ->memory u a=memory s a) ->YboJ u t base stop last rows ->YboJ s t base tab last(row::rows).
Proof.
intros Size Fresh Before(Slot&Range&Layout)Dom Prefix(Hp&Al&End&Built&Frame).
pose proof(Size row(or_introl eq_refl))as Off.
pose proof(w2n_lt tab)as Fit.
assert(Field:memory t(base+n2w(record_offset row))%w=memory u(base+n2w(record_offset row))%w).
{ apply Frame;[rewrite Yq by lia;lia|].
intros r Member E;specialize(Fresh r Member);specialize(Size r(or_intror Member));apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
assert(Head:forall k,k<=80 ->Yl t tab k=Yl u tab k).
{ intros k K;unfold Yl;apply Frame;[rewrite Yq by(pose proof(w2n_lt stop);lia);lia|].
intros r Member E;specialize(Size r(or_intror Member));apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt stop);lia);lia. }
split;[exact Hp|split;[exact Al|split;[lia|split]]].
- exists tab,stop;split;[lia|split;[|split;[lia|exact Built]]].
split;[destruct Slot as(D&C);split;[rewrite Dom;exact D|unfold Yl;rewrite Field;exact C]|split;[exact Range|]].
exact(YQC u t stop stop tab _ _ _ Layout ltac:(lia)Dom Head).
- intros a Low Apart;rewrite Frame;[apply Prefix;[exact Low|apply(Apart row);now left]|lia|intros r I;apply(Apart r);now right].
Qed.
End QeZ.
Module Qy7.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB Qam QeZ Qag Qfn.
Definition YboL name row tail:prog 64:=Seq(YboE(record_key_size row)(record_half row))(Seq(YboG name row)tail).
Definition YboM {F}(name:varname)width rows(p:prog 64):=forall(s t:state 64 F)(base hp:word 64)ret,mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists stop,YboJ s t base hp stop rows.
Definition YboN n:=n=strlit "ts" \/n=strlit "bs".
Lemma YboO n:YboN n ->forallb(entry_ok n YVF)(functions guestAst)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma YboP {F} name width rows(row:record_table)tail: (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) -> @YboM F name width rows tail ->forall(s t:state 64 F)base tab hp ret,mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Ya s(strlit "t")tab ->sourceBase<=w2n tab ->w2n base+width<=w2n tab ->Yzs s tab hp(record_key_size row)(record_stride row) ->evaluate(Seq(YboG name row)tail,s)=(Some(panSem.Return ret),t) ->exists stop,YboJ s t base tab stop(row::rows).
Proof.
intros Width Dist IH s t base tab hp ret M G T Low Room Created E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&Write&Tail).
destruct(YboH s u base name tab hp width row G T(Width row(or_introl eq_refl))Room Created Write)as(Stored&Globals&Loc&Other).
destruct Created as(Ptr&Al&End&_).
destruct(IH u t base hp ret(YI _ _ _ _ Write M)ltac:(rewrite Globals;exact G)ltac:(unfold Yn in*;rewrite Globals;exact Ptr)Al ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(stop&Post).
exists stop;exact(YboK s u t base tab hp stop width row rows Width Dist Room Stored(proj1(evaluate_invariants _ _ _ _ Tail)) (fun a _ X=>Other a X)Post).
Qed.
Lemma YboQ {F} name width rows(row:record_table)tail:YboN name ->YboD(record_key_size row)(record_stride row)(record_half row)=true -> (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) -> @YboM F name width rows tail ->@YboM F name width(row::rows)(YboL name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
unfold YboL in Run.
destruct(YaG(YboE(record_key_size row)(record_half row))_ _ _ _ eq_refl Run)as(mid&New&Tail).
destruct(YboF s mid hp _ _ _ M Ptr Low Limit Al Ok New)as(T& (endp&Created) &Old).
assert(Gmid:FLOOKUP(globals mid)name=Some(ValWord base)).
{ rewrite(Yao name YVF(YboO name Name) (YboE(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ New);exact G. }
destruct(YboP name width rows row tail Width Dist IH mid t base hp endp ret(YI _ _ _ _ New M)Gmid T Low Room Created Tail)as(stop&H&A&E&Tables&Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact Tables|]]]].
intros a B X;rewrite Frame by assumption;exact(Old a B).
Qed.
End Qy7.
Module Qdq.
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
Import QN QT QaC Qax QQ QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QeZ Qag Qfn Qy7.
Definition YboR name row tail:prog 64:=DecCall(strlit "t")One(strlit "htab_new")(YI6(record_key_size row)(record_half row))(Seq(YboG name row)tail).
Lemma YboS {F}(s t:state 64 F)base lo hi rows:Yj s=Yj t ->records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Eq;revert lo;induction rows as[|r rs IH];intros lo H;[exact H|].
destruct H as(tab&stop&Begin&Stored&Bound&Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact Bound|exact(IH stop Tail)]]].
change(YCS(Yj t)base tab stop r);rewrite<-Eq;exact Stored.
Qed.
Lemma YboT {F} name width rows(row:record_table)tail:YboN name ->YboD(record_key_size row)(record_stride row)(record_half row)=true -> (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) -> @YboM F name width rows tail ->@YboM F name width(row::rows)(YboR name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&mid&fin&A&L&New&Tail& ->).
cbn[YI6 extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Y6v en mid hp _ _ _ value M Ptr Low Limit Al Ok eq_refl eq_refl New)as(-> &endp&Created).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in Tail end.
assert(Binding:FLOOKUP(globals pre)name=Some(ValWord base)).
{ change(FLOOKUP(globals mid)name=Some(ValWord base));rewrite(Yao name YVF(YboO name Name)(Yh guestFn_htab_new,en)(proj1 M)ltac:(vm_compute;reflexivity)_ _ New);exact G. }
destruct(YboP name width rows row tail Width Dist IH pre fin base hp endp ret(YI _ _ _ _ New M)Binding(YaS _ _ _)Low Room Created Tail)as(stop&H&A&E&Tables&Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact(YboS fin(YcX s fin(strlit "t"))base hp stop _ eq_refl Tables)|]]]].
intros a B X;change(memory fin a=memory s a);rewrite Frame by assumption;exact(YbkA en mid hp _ a M Ptr Limit B New).
Qed.
Fixpoint plan_fields_ok width(rows:list record_table):bool:=match rows with|[]=>true|r::rs=>YboD(record_key_size r)(record_stride r)(record_half r) && (record_offset r+8<=?width) &&forallb(fun k=>negb(record_offset k=?record_offset r))rs&&plan_fields_ok width rs end.
Lemma YjB width rows:plan_fields_ok width rows=true ->forall r,List.In r rows ->record_offset r+8<=width.
Proof.
induction rows as[|h tl IH];intros Check r In;[contradiction|];cbn[plan_fields_ok]in Check;repeat rewrite andb_true_iff in Check;destruct Check as(((_&B) &_) &C).
destruct In as[<-|In];[now apply N.leb_le|exact(IH C r In)].
Qed.
Lemma YboU width row rows:plan_fields_ok width(row::rows)=true ->YboD(record_key_size row)(record_stride row)(record_half row)=true/\ (forall r,List.In r(row::rows) ->record_offset r+8<=width) /\ (forall r,List.In r rows ->record_offset r<>record_offset row) /\plan_fields_ok width rows=true.
Proof.
intros C;pose proof(YjB width _ C)as Bound;cbn[plan_fields_ok]in C;repeat rewrite andb_true_iff in C.
destruct C as(((Ok&_) &Different) &Good);split;[exact Ok|split;[exact Bound|split;[|exact Good]]].
rewrite forallb_forall in Different;intros r In;specialize(Different r In);apply negb_true_iff,N.eqb_neq in Different;exact Different.
Qed.
Theorem YboV {F} name width rows tail:YboN name ->plan_fields_ok width rows=true ->@YboM F name width[]tail -> @YboM F name width rows(fold_right(YboL name)tail rows).
Proof.
intros Name;induction rows as[|r rs IH];intros Check End;[exact End|].
destruct(YboU width r rs Check)as(Ok&B&D&More).
apply(YboQ name width rs r _ Name Ok B D);exact(IH More End).
Qed.
End Qdq.
Module QHZ.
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
Import QN QT QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB Qam QeZ Qag Qfn Qy7 Qdq.
Theorem YboW {F} name width rows tail(s t:state 64 F)base hp ret:YboN name ->plan_fields_ok width rows=true ->mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yy ->evaluate(fold_right(YboL name)tail rows,s)=(Some(panSem.Return ret),t) ->exists mid stop,YboJ s mid base hp stop rows/\mapped mid/\memaddrs mid=memaddrs s/\ FLOOKUP(globals mid)name=Some(ValWord base) /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
intros Name;revert s hp;induction rows as[|row rows IH];intros s hp Good M G Ptr Al Low Room Limit Run.
- exists s,hp;split;[split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]]|auto].
- destruct(YboU _ _ _ Good)as(Ok&Width&Fresh&Checked).
change(evaluate(YboL name row(fold_right(YboL name)tail rows),s)=(Some(panSem.Return ret),t))in Run.
unfold YboL in Run;destruct(YaG(YboE _ _)_ _ _ _ eq_refl Run)as(after&C&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(u&Write&More).
destruct(YboF s after hp _ _ _ M Ptr Low Limit Al Ok C)as(T& (hi&Created) &Old).
assert(Ga:FLOOKUP(globals after)name=Some(ValWord base)).
{ rewrite(Yao name YVF(YboO name Name) (YboE(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ C);exact G. }
destruct(YboH after u base name hp hi width row Ga T(Width row(or_introl eq_refl))Room Created Write)as(Stored&Globals&Loc&Other).
destruct Created as(H&Align&Limit2&_).
destruct(IH u hi Checked(YI _ _ _ _ Write(YI _ _ _ _ C M))ltac:(rewrite Globals;exact Ga)ltac:(unfold Yn in*;rewrite Globals;exact H)Align ltac:(lia)ltac:(lia)ltac:(lia)More)as(mid&stop&Post&Mm&Dom&Gm&Tail).
exists mid,stop;split.
+apply(YboK s u mid base hp hi stop width row rows Width Fresh Room Stored Dom);[|exact Post].
intros a B X;rewrite Other by exact X;exact(Old a B).
+split;[exact Mm|split;[rewrite Dom,(proj1(evaluate_invariants _ _ _ _ Write)),(proj1(evaluate_invariants _ _ _ _ C));reflexivity|auto]].
Qed.
End QHZ.
Module Qbm.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QjR Qc6 QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qag QE3 Qfn Qo8 Qfs QcL Qy7 Qdq QHZ QjR Qbq.
Definition block_rows:list record_table:=[Build_record_table 8 20 24 128;Build_record_table 16 20 24 128;Build_record_table 24 52 56 128;Build_record_table 32 20 24 32;Build_record_table 40 52 56 32;Build_record_table 48 32 32 32].
Definition YaL:=Build_record_table 72 20 24 128.
Definition YboX off:prog 64:=panLang.Store(YRF(strlit "bs")(n2w off))(panLang.Const(n2w 0)).
Definition YboY key e:prog 64:=panLang.Call(Some(Some(Global,strlit key),None))(strlit "alloc")[e].
Definition journal_tail:prog 64:=Seq(YboY "sk_buf" (panLang.Const(n2w 64))) (Seq(Assign Global(strlit "journal_cap")(panLang.Const(n2w 524288))) (Seq(YboY "journal" (Panop Mul[Var Global(strlit "journal_cap");panLang.Const(n2w 32)])) (Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0))) (Seq(Assign Global(strlit "ts")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))))))).
Definition YboZ:=Seq(YboX 56)(Seq(YboX 64)(YboL(strlit "bs")YaL journal_tail)).
Example block_initializer_shape:YB7=Seq(panLang.Store(YRF(strlit "bs")(n2w 0))(Var Global(strlit "ws"))) (fold_right(YboL(strlit "bs"))YboZ block_rows).
Proof. reflexivity. Qed.
Example block_rows_checked:plan_fields_ok 80 block_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yboa {F} p q:falls_through p=true ->arena_check YPq p=true ->arena_check YbdS p=true ->keeps_key(strlit "bs")YVF p=true ->@Ybo3 F p -> @YboM F(strlit "bs")80[]q ->@YboM F(strlit "bs")80[](Seq p q).
Proof.
intros Fall Align Floor Stable Keep IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(YaG p q s t ret Fall Run)as(mid&Head&Tail).
destruct(Y4D s mid p None(w2n hp)Floor M ltac:(exists hp;split;[exact Ptr|lia])Head(or_introl eq_refl))as(h&H&B&End).
destruct(Yqo _ Ybl1 _ Ybl2 p Align s mid None M(ex_intro _ hp(conj Ptr Al))Head Logic.I)as(h2&P&Ah).
rewrite H in P;injection P as<-.
destruct(IH mid t base h ret(YI _ _ _ _ Head M)ltac:(rewrite(Yao _ _ block_state_unchanged_by_tables(p,s)(proj1 M)Stable _ _ Head);exact G)H Ah ltac:(lia)ltac:(lia)End Tail)as(stop&P&A&E&_&Frame).
exists stop;split;[exact P|split;[exact A|split;[lia|split;[change(w2n hp<=w2n stop);lia|]]]].
intros a Bound X;rewrite Frame by(first[lia|exact X]);apply(Keep s mid a M);[exists hp;split;[exact Ptr|lia]|exact Head].
Qed.
Theorem Ybob {F}:@YboM F(strlit "bs")80[]journal_tail.
Proof.
unfold journal_tail,YboY;repeat first[apply Yboa;[reflexivity|reflexivity|reflexivity|reflexivity|first[apply Ybo5|apply Ybo4;now right]|]].
intros s t base hp ret M G Ptr Al Low Room Limit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _<-.
exists hp;split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]].
Qed.
End Qbm.
Module QaEk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav QG Qlc Qci Qf7.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qci.
Import Parameters.
Import Qav Qad.
Import alignment.
Import QxW Qax.
Import panLang.
Import Qmf QaCs Qwg QiB QbX.
Section FixedBuffer.
Variable key:mlstring.
Variable bytes:N.
Hypothesis sized:bytes<=scratchStart.
Definition Yboc:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w bytes)].
Definition Ybod(p:prog 64):=match p with|Call(Some(Some(Global,k),None))f[Const n]=>bool_decide(k=key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w bytes) |_=>false end.
Lemma Yboe:Ybod Yboc=true.
Proof. unfold Ybod,Yboc;repeat rewrite Bool.andb_true_iff;repeat split;apply bool_decide_spec;reflexivity. Qed.
Definition Ybof(p:prog 64):=negb(YbfY p)&&negb(keeps_key key(fun _=>true)p)&&negb(Ybod p).
Hypothesis buffer_only_update:forallb(YaD Ybof(fun _=>true))(functions guestAst)=true.
Hypothesis buffer_alloc_heap_observer:forallb(YaD Ybod writer_family)(functions guestAst)=true/\ forallb(YaD Ybod Ykd)(functions guestAst)=true.
Hypothesis buffer_alloc_callees:forallb(entry_ok key writer_family)(functions guestAst)=true.
Lemma Ybog p:Ybod p=true ->p=Yboc.
Proof.
intro Q;unfold Ybod in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q;destruct Q as((K&Fn) &N);apply bool_decide_spec in K,Fn,N;subst;reflexivity.
Qed.
Definition Yboh(gs:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP gs key=Some(ValWord w) /\w2n w+bytes<=scratchStart.
Lemma Yboi {F}(s:state 64 F):code s=Yi ->YgZ s ->Y1y Yboh 0 Yboc s.
Proof.
intros C(hp&Hp&Lo&Fit&Align)r t Run Ok Low(old&Old&OldRange).
unfold Yboc in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)])as[[p[ls rt]]|]eqn:L;[|injection Run as<- <-;contradiction].
destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res fin]eqn:Body.
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(G:FLOOKUP(globals fin)key=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(Yao _ _ buffer_alloc_callees(body,entry)C ltac:(apply(YazV _ _ _ _ _ _ buffer_alloc_callees Yey);reflexivity)_ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as<- <-;contradiction|| (exists old;split;assumption)].
destruct(negb _)in Run;[injection Run as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<- <-|injection Run as<- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Yd8 entry fin(n2w bytes)v C eq_refl Body)as(ptr&Start&Space&End& -> &_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Start;rewrite Hp in Start;injection Start as<-.
exists hp;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|].
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(unfold scratchStart in sized;change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in End;lia.
Qed.
Theorem Yboj {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yboh(globals start) ->forall p s,reached QG.entry_call start p s ->Yboh(globals s).
Proof.
intros M Base Initial;apply(Ybfa[key]Yboh).
- intros g h Same(w&W&Bound);exists w;rewrite(Same _(or_introl eq_refl));auto.
- exact(proj1 M).
- intros p s At Simple;pose proof(YaR Ybof(fun _=>true)buffer_only_update QG.entry_call start p s(proj1 M)eq_refl At)as Good.
unfold Ybof in Good;rewrite Simple in Good;cbn[negb andb]in Good.
destruct(keeps_key key(fun _=>true)p)eqn:Safe;[left;intros k[<-|[]];exact Safe|right].
assert(Mark:Ybod p=true)by(destruct(Ybod p);[reflexivity|discriminate Good]).
apply Ybog in Mark;subst p;apply Yboi;[exact(YN _ _(proj1 M)_ _ At)|].
exact(YCP Ybod(proj1 buffer_alloc_heap_observer)(proj2 buffer_alloc_heap_observer)eq_refl eq_refl eq_refl start s Yboc M Base Yboe At).
- exact Initial.
Qed.
Hypothesis starts_zero:declared_literal key(n2w 0)false guestAst=true.
Lemma Ybok {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->Yboh(globals t).
Proof. intro D;exists(n2w 0);split;[apply(YbfV key _ guestAst s t false);[discriminate|exact D|exact starts_zero]|change(0+bytes<=scratchStart);exact sized]. Qed.
End FixedBuffer.
End QaEk.
Module Qbz.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav QG Qlc Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qav.
Import alignment.
Import panLang.
Import QaCs QiB QbX QaEk.
Definition sk_key:=strlit "sk_buf".
Definition Ybol:=Yboc sk_key 64.
Definition Ybom:=Ybod sk_key 64.
Definition Ybon:=Ybof sk_key 64.
Example sk_only_update:forallb(YaD Ybon(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sk_alloc_heap_observer:forallb(YaD Ybom writer_family)(functions guestAst)=true/\ forallb(YaD Ybom Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example sk_alloc_callees:forallb(entry_ok sk_key writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yboo:=Yboh sk_key 64.
Theorem Ybop {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yboo(globals start) ->forall p s,reached QG.entry_call start p s ->Yboo(globals s).
Proof. apply(Yboj sk_key 64 ltac:(change(64<=2952790016);lia)sk_only_update sk_alloc_heap_observer sk_alloc_callees). Qed.
Lemma Yboq {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->Yboo(globals t).
Proof. apply(Ybok sk_key 64 ltac:(change(64<=2952790016);lia)eq_refl). Qed.
End Qbz.
Module QBH.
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
Import QT QN Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QcI Qr7 QJ Qbs QaCr QAe Qeu Qam Qix Ql3.
Import extra.
Lemma Ybor {F}(s:state 64 F)de se le dst size addr:code s=Yi ->eval s de=Some(ValWord dst) ->eval s le=Some(ValWord(n2w size)) ->size+32<dimword 64 ->w2n dst+size<=w2n addr ->YOv addr(copy_call de se le)s.
Proof.
intros C D Len Fit Cap q t R;destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(b&u&Edge&Inside)];[exact Logic.I|].
unfold copy_call in Edge;inversion Edge;subst.
match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Tick)end.
cbn[OPT_MMAP]in Args;rewrite D,Len in Args;destruct(eval s se)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inside with reached _ ?en _ _=>pose proof(YbfE en dst size addr eq_refl eq_refl Fit Cap)as(Word&Byte)end.
destruct q;cbn[Ybf4];try exact Logic.I;[intros dst0 v0;apply(Word _ _ _ dst0 v0 Inside)|intros dst0;apply(Byte _ _ _ dst0 Inside)].
Qed.
Theorem Ybos {F}(s:state 64 F)buf addr:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n addr ->YfJ(Yh guestFn_sk_make)s addr.
Proof.
intros C Buf Cap;assert(Fit:w2n buf+20<dimword 64)by(pose proof(w2n_lt addr);lia).
apply Ybf5;change(YOv addr(Seq Yabn(Seq Yabo Yabp))s).
apply Ybf6;[exact(Ybor s(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20))buf 20 addr C Buf eq_refl ltac:(vm_compute;reflexivity)ltac:(lia))|].
intros u One;pose proof(Ql3.globals_check_sound _ YC2 Yabn eq_refl _ _ _ C One)as G.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
apply Ybf6;[|intros v Two;apply Y4k;[exact Logic.I|intros q t Bad;inversion Bad]].
apply(Ybor u _ _ _(buf+n2w 20)%w 32 addr Cu);[apply YdQ;rewrite G;exact Buf|reflexivity|vm_compute;reflexivity|rewrite Yq by lia;lia].
Qed.
End QBH.
Module QaEl.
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
Import QT QU QaO QN Qbe QaZ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QcI Qr7 QJ QaCr.
Import list.
Definition field_source {F}(s:state 64 F)src key:=eval s(Var src key).
Definition Ybot {F} (width:varkind->varname->option N)(s:state 64 F):=forall src key count v,width src key=Some count ->field_source s src key=Some v ->list.LENGTH(flatten v)=count.
Lemma Ybou(words:list(word_lab 64))dst addr:w2n dst+8*list.LENGTH words<=w2n addr ->misses_words addr dst words.
Proof.
revert dst;induction words as[|w tail IH];intros dst Bound;[exact Logic.I|].
cbn[list.LENGTH]in Bound;split;[intro Eq;subst;lia|].
apply IH;change byte.bytes_in_word with(n2w 8:word 64).
rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
Qed.
Fixpoint packed_fields(base:varname) (size:N) (width:varkind->varname->option N)(p:prog 64):bool:=match p with|Seq(Store(Op Add[Var Local k;Const off])(Var src key))tail=>bool_decide(k=base) &&(match width src key with Some count=>w2n off+8*count<=?size|None=>false end)&&packed_fields base size width tail|panLang.Return _=>true|_=>false end.
Lemma Ybov {F} base size width p:packed_fields base size width p=true ->forall(s:state 64 F)ptr addr,Ya s base ptr ->Ybot width s ->w2n ptr+size<=w2n addr ->YOv addr p s.
Proof.
induction p;intro Check;try discriminate Check;intros s ptr addr Ptr Fields Bound.
2:{ apply Y4k;[exact Logic.I|intros q t Bad;inversion Bad]. }
cbn[packed_fields]in Check;repeat match type of Check with context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Check|fail 1]end.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Eq&Fit) &Tail);apply bool_decide_spec in Eq;subst.
lazymatch type of Fit with context[match ?lookup with _=>_ end]=>destruct lookup as[count|]eqn:Width in Fit;[|discriminate Fit]end.
apply N.leb_le in Fit;apply Ybf6.
- apply Y4k;[|intros q t Bad;inversion Bad].
intros dst val D V;match type of D with eval _(Op Add[_;Const ?i])=_=>change(eval s(increment base i)=Some(ValWord dst))in D;rewrite(Ybj _ _ _ _ Ptr)in D;injection D as<-;rewrite<-(n2w_w2n i)end.
apply Ybou;rewrite Yq by(pose proof(w2n_lt addr);lia);rewrite(Fields _ _ _ val Width V);lia.
- intros u E;destruct(Ybr _ _ _ _ E)as(L&G).
apply(IHp2 Tail u ptr addr);[unfold Ya;rewrite L;exact Ptr| |exact Bound].
intros source name count' value W;unfold field_source;destruct source;cbn[eval];rewrite L||rewrite G;exact(Fields _ _ _ value W).
Qed.
End QaEl.
Module QDH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs QG Qlc Qaq Qf7.
Import QN QJ QcI Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QxW Qax.
Import panLang.
Import QaCs QiB QbX QaEl QaCr QbP Qak QFM.
Import list.
Import extra.
Definition Ybow:=(match Yh guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>Skip end).
Definition Ybox(src:varkind)(key:varname):option N:=match src with|Local=>if decide(key=strlit "balance")then Some 4 else if bool_decide(key=strlit "nonce")||bool_decide(key=strlit "code_hash")then Some 1 else None|Global=>if decide(key=strlit "empty_trie_root")then Some 1 else None end.
Example account_fields_fit:packed_fields(strlit "a")56 Ybox Ybow=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yboy(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=strlit "a")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 56)|_=>false end.
Example account_alloc_writers:forallb(YaD Yboy writer_family)(functions guestAst)=true/\forallb(YaD Yboy Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yboz:=[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)].
Example account_declaration:FLOOKUP Yi(strlit "acct_new")=Some(Yboz,(Yh guestFn_acct_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybp0 {F}(s:state 64 F)args ls rt p:code s=Yi ->lookup_code(code s)(strlit "acct_new")args=Some(p,(ls,rt)) ->exists(nonce balance hash:panSem.v 64),FLOOKUP ls(strlit "nonce")=Some nonce/\FLOOKUP ls(strlit "balance")=Some balance/\FLOOKUP ls(strlit "code_hash")=Some hash/\ shape_of nonce=One/\shape_of balance=Comb[One;One;One;One] /\shape_of hash=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,account_declaration in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Yboz]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
do 3 eexists;repeat split;reflexivity||symmetry;assumption.
Qed.
Local Opaque Ybow Yh Yi evaluate.
Theorem Ybp1 {F}(start s:state 64 F)site args p ls rt addr:mapped start ->base_addr start=n2w sourceBase ->YiN start(strlit "empty_trie_root") ->reached QG.entry_call start site s ->YJ site(strlit "acct_new")args ->QJ.entry_call s(strlit "acct_new")args p ls rt ->scratchStart<=w2n addr ->YfJ p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Trie At Here Enter Floor;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&A&L&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ C account_declaration L)as ->.
destruct(Ybp0 _ _ _ _ _ C L)as(nonce&balance&hash&N&B&H&Sn&Sb&Sh).
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yh guestFn_acct_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YCP Yboy(proj1 account_alloc_writers)(proj2 account_alloc_writers)eq_refl eq_refl eq_refl start en(Yh guestFn_acct_new)M Base eq_refl Site)as(hp&Hp&Lo&Hi&Align).
pose proof(Yse _ _ _ _ _ Site Trie)as TE.
apply Ybf5;intros q t Path.
assert(Form:Yh guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]Ybow)by reflexivity.
rewrite Form in Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(b&u&Edge&More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(av&AA&LL&_);injection AA as<- end.
all:unfold lookup_code in LL;rewrite C in LL||change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yey in LL;destruct(_&&_)%bool in LL;[injection LL as<- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaR Y4U YbRw dispatch_readers_closed(Yh guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
- lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(Yd8 st z(n2w 56)v C eq_refl E)as(ptr&Old&Room&End&Ret&_)end.
subst val.
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return _),?z) |- _=>pose proof(Yuv _ st _ _(strlit "empty_trie_root")TE E)as(zero&Z)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Hi);change(w2n(n2w 56:word 64))with 56 in Room;change(w2n Yy)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>eapply(Ybov _ _ _ _ account_fields_fit st hp addr)end;[reflexivity| |lia|exact More].
intros src key count val Width Read;unfold Ybox in Width;unfold field_source in Read.
destruct src.
+cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(key=strlit "balance"))as[->|Diff].
*injection Width as<-;change(FLOOKUP ls(strlit "balance")=Some val)in Read;rewrite B in Read;injection Read as<-.
rewrite length_flatten_eq_size_of_shape,Sb;[reflexivity|rewrite Sb;reflexivity].
*destruct(_||_)%bool eqn:Name in Width;[injection Width as<-|discriminate Width].
apply Bool.orb_true_iff in Name as[K|K];apply bool_decide_spec in K;subst key; [change(FLOOKUP ls(strlit "nonce")=Some val)in Read;rewrite N in Read;injection Read as<-;destruct(YfI _ Sn)as(w& ->) |change(FLOOKUP ls(strlit "code_hash")=Some val)in Read;rewrite H in Read;injection Read as<-;destruct(YfI _ Sh)as(w& ->)];reflexivity.
+destruct(decide(key=strlit "empty_trie_root"))as[->|Diff];[injection Width as<-|discriminate Width].
cbn[eval set_var set_locals globals]in Read;rewrite Z in Read;injection Read as<-;reflexivity.
Qed.
End QDH.
Module QaEm.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QUu.
Import SourceSemantics Parameters.
Definition account_remaining f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_set";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Lemma Ybp2 f:account_writer f=true ->f=strlit "acct_new" \/f=strlit "sk_make" \/account_remaining f=true.
Proof.
unfold account_writer;rewrite existsb_exists;intros(g&In&Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto;right;right;reflexivity.
Qed.
End QaEm.
Module QVU.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP QlV Qab.
Import byte alignment.
Import QaB5 Qbe.
Lemma Ybp3 {F} (s t:state 64 F)dst rhs a w:eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->Yio t a=Some(w2w w) /\forall other,other<>a ->Yio t other=Yio s other.
Proof.
intros D V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D,V in Run.
cbn[ValWord]in Run;unfold mem_store_byte in Run;destruct(memory s(byte_align a))as[old]eqn:Old.
destruct(classical_dec(pred_set.IN(byte_align a)(memaddrs s)))as[Dom|];[|discriminate Run].
injection Run as<-;unfold Yio,mem_load_byte;cbn[memory set_memory be memaddrs];split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[|Bad];[|contradiction];destruct(classical_dec _)as[|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Same|];[|reflexivity];rewrite<-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply YbYz;congruence]]|reflexivity].
Qed.
Definition Ybp4 {F} (s:state 64 F)(addr:word64):=exists w,Yio s addr=Some w/\w2n w<16.
Lemma Ybp5 {F} (s t:state 64 F)dst rhs a w:eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte dst rhs,s)=(None,t) ->Ybp4 t a/\forall b,b<>a ->Ybp4 s b ->Ybp4 t b.
Proof.
intros D V Size W;destruct(Ybp3 s t dst rhs a w D V W)as(Here&Keep);split.
- exists(w2w w);split;[exact Here|unfold w2w;rewrite w2n_n2w,N.mod_small;[exact Size|change(w2n w<256);lia]].
- intros b Diff(u&B&Small);exists u;rewrite Keep by exact Diff;auto.
Qed.
Lemma Ybp6 {F} (s:state 64 F)addr:Ybp4 s addr ->exists i,i<16/\eval s(LoadByte(panLang.Const addr))=Some(ValWord(n2w i)).
Proof.
intros(w&Read&Small);exists(w2n w);split;[exact Small|cbn[eval ValWord];fold(Yio s addr);rewrite Read;reflexivity].
Qed.
End QVU.
Module QaEn.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP Qab.
Import byte alignment.
Import wordLang.
Import Qbe.
Definition Ybp7 hi(w:word 64):=if hi:bool then wordLang.word_sh ast.Lsr w 4 else wordLang.word_op asm.And[w;n2w 15].
Definition Ybp8 hi i:=match Ybp7 hi(n2w(N.of_nat i))with Some w=>w2n w<?16|None=>false end.
Example nibble_values_checked:forallb(Ybp8 true)(List.seq 0 256) &&forallb(Ybp8 false)(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybp9 hi w:w2n w<256 ->exists n,Ybp7 hi w=Some n/\w2n n<16.
Proof.
intro Small;destruct(proj1(andb_true_iff _ _)nibble_values_checked)as[H L].
assert(Table:forallb(Ybp8 hi)(List.seq 0 256)=true)by(destruct hi;assumption).
rewrite forallb_forall in Table;specialize(Table(N.to_nat(w2n w))ltac:(apply in_seq;lia)).
unfold Ybp8 in Table;rewrite N2Nat.id,n2w_w2n in Table;destruct(Ybp7 hi w)as[v|];[exists v;split;[reflexivity|apply N.ltb_lt,Table]|discriminate].
Qed.
Definition YbpA hi k:panLang.exp 64:=if hi:bool then panLang.Shift ast.Lsr(panLang.Var Local k)(panLang.Const(n2w 4))else panLang.Op asm.And[panLang.Var Local k;panLang.Const(n2w 15)].
Lemma YbpB {F} (s:state 64 F)k w hi:Ya s k w ->w2n w<256 ->exists n,eval s(YbpA hi k)=Some(ValWord n) /\w2n n<16.
Proof.
intros K Small;destruct(Ybp9 hi w Small)as(n&Calc&B);exists n;split;[|exact B].
destruct hi;cbn[YbpA eval extra.OPT_MMAP];rewrite K; [change(option_map ValWord(Ybp7 true w)=Some(ValWord n))|change(option_map ValWord(Ybp7 false w)=Some(ValWord n))];rewrite Calc;reflexivity.
Qed.
Lemma YbpC {F} (s:state 64 F)e v:eval s(panLang.LoadByte e)=Some v ->exists w,v=ValWord w/\w2n w<256.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate;lazymatch goal with|-context[match ?opt with Some _=>_|None=>_ end]=>destruct opt as[b|]end;try discriminate.
intros[= <-];exists(w2w b);split;[reflexivity|unfold w2w;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt b)as Bound;change(w2n b<256)in Bound;[exact Bound|change(w2n b<18446744073709551616);lia]].
Qed.
End QaEn.
Module QAT.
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
Import QT QU QaC QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP Qab.
Import byte alignment.
Import QbC QvV QaEn QVU Qbe Qep QaZ.
Definition YzC {F} (s:state 64 F)dst count:=forall j,j<count ->Ybp4 s(dst+n2w j)%w.
Lemma YbpD {F} (s t:state 64 F)dst j a rhs w:YzC s dst j ->j<dimword 64 ->eval s a=Some(ValWord(dst+n2w j)%w) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte a rhs,s)=(None,t) ->YzC t dst(j+1).
Proof.
intros Old Room A V B W;destruct(Ybp5 s t a rhs _ w A V B W)as(New&Keep).
intros i I;destruct(N.eq_dec i j)as[->|Diff];[exact New|apply Keep].
- intro E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;lia.
- apply Old;lia.
Qed.
Inductive nibble_pairs d:N->prog 64->Prop:= |pairs_end:nibble_pairs d(2*d)(Assign Local(strlit "i")(increment(strlit "i")(n2w d))) |pairs_next off key src p:key<>strlit "out" ->key<>strlit "i" ->off+2<=2*d ->nibble_pairs d(off+2)p ->nibble_pairs d off(Dec key One(LoadByte src)(Seq(StoreByte(YaGE off)(YbpA true key)) (Seq(StoreByte(YaGE(off+1))(YbpA false key))p))).
Lemma YbpE:nibble_pairs 4 0 YaG6/\nibble_pairs 1 0 YaGG.
Proof. split;repeat first[apply pairs_end|eapply pairs_next;[discriminate|discriminate|lia|]]. Qed.
Lemma YbpF {F} d off p:nibble_pairs d off p ->forall(s t:state 64 F)dst x,Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->2*(x+d)<=dimword 64 ->YzC s dst(2*x+off) ->evaluate(p,s)=(None,t) ->YzC t dst(2*(x+d)).
Proof.
induction 1 as[|off key src p Dk Ik Limit Pair IH];intros s t dst x D X Room Prefix Run.
- destruct(Yc5 _ _ _ _ Run)as(w&_& ->);replace(2*(x+d))with(2*x+2*d)by lia;exact Prefix.
- destruct(Yd3 _ _ _ _ _ _ Run)as(v&z&Read&Steps& ->).
destruct(YbpC s src v Read)as(w& -> &Small).
set(entry:=set_var key(ValWord w)s)in Steps.
assert(Keys:Ya entry key w/\Ya entry(strlit "out")dst/\Ya entry(strlit "i")(n2w x)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&O&I);destruct(Ya5 _ _ _ _ Steps)as(u&A&Tail).
destruct(Ya5 _ _ _ _ Tail)as(y&B&End).
destruct(YbpB entry key w true K Small)as(hi&Hi&HSmall).
pose proof(YbpD entry u dst(2*x+off)_ _ hi Prefix ltac:(lia) (YaGF entry dst x off O I)Hi HSmall A)as P1.
pose proof(Yb9Z _ _ _ _ A)as L1;pose proof(Yb9Z _ _ _ _ B)as L2.
assert(Keys:Ya u key w/\Ya u(strlit "out")dst/\Ya u(strlit "i")(n2w x))by(unfold Ya;rewrite L1;auto).
destruct Keys as(Ku&Ou&Iu);destruct(YbpB u key w false Ku Small)as(lo&Lo&LSmall).
replace(2*x+off+1)with(2*x+(off+1))in P1 by lia.
pose proof(YbpD u y dst(2*x+(off+1))_ _ lo P1 ltac:(lia) (YaGF u dst x(off+1)Ou Iu)Lo LSmall B)as P2.
replace(2*x+(off+1)+1)with(2*x+(off+2))in P2 by lia.
apply(IH y z dst x);[unfold Ya;rewrite L2;exact Ou|unfold Ya;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
End QAT.
Module QaEo.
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
Import QT QU QN Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QcI Qr7 QJ Qbs QaCr QvV Qdo Qbe QAT.
Lemma YbpG {F} d p:nibble_chunk d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->YOv addr p s.
Proof.
induction 1;intros s dst x size addr D X Fit Room Beyond.
- apply Y4k;[exact Logic.I|intros q t Bad;inversion Bad].
- intros q t At;destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(b&u&Step&More)];[exact Logic.I|].
inversion Step;subst;lazymatch type of More with reached _ ?st _ _=>eapply(IHnibble_chunk st dst x size addr)end;try eassumption;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- pose proof(YaGF s dst x k D X)as A.
assert(B:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size)by(rewrite Yq by lia;lia).
apply Ybf6.
+apply Y4k;[|intros q t Bad;inversion Bad].
intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(2*x+k))%w/8*8)in Eq;lia.
+intros t Put;pose proof(proj1(YG3 _ _ _ _ _ _ _ A B Put))as L.
apply(IHnibble_chunk t dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Lemma YbpH {F} dst size addr full d p:nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->forall x(s:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")dst ->YOv addr(While(chunk_guard(strlit "i")(strlit "n")d full)p)s.
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(Y2T s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YbpG d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Y40 p Ordinary(dec_clock s)_ _ B)as Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(YhI _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;rewrite word_add_n2w in NI.
pose proof(YhI _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(YhI _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Theorem YbpI {F}(s:state 64 F)dst n addr:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=w2n addr ->YfJ(Yh guestFn_key_to_nibbles)s addr.
Proof.
intros D Nw Fits Beyond;pose proof(w2n_lt addr)as Max;apply Ybf5;intros q t At.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Logic.I|].
inversion Step;subst;match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(DS:Ya en(strlit "out")dst)by(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor en(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,Ya,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
eapply Ybf6;[| |exact More].
- exact(YbpH dst(w2n n)addr true 4 YaG6(proj1 YaGH)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)Beyond 0 en ltac:(lia)Cur DS).
- intros mid Wide;destruct(YaGJ true 4 YaG6(w2n n)dst(proj1 YaGH)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)0 en mid ltac:(lia)Cur DS Wide)as(x&Bound&C&DM&_).
apply Ybf6.
+apply(YbpH dst(w2n n)addr false 1 YaGG(proj2 YaGH)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)ltac:(lia)Beyond x mid Bound C DM).
+intros z End;apply Y4k;[exact Logic.I|intros cmd u Bad;inversion Bad].
Qed.
End QaEo.
Module Qyy.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav QG Qah Qaw Qlc Qaq Qf7.
Import QN QJ QcI Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav QY.
Import alignment.
Import Qig.
Import panLang.
Import QaCs QiB QbX QaEk QaEo.
Import SourceSemantics.
Definition YRY:=strlit "mpt_nib_scratch".
Example nibble_global_sources:forallb(YaD(Ybof YRY 64)(fun _=>true))(functions guestAst)=true/\ (forallb(YaD(Ybod YRY 64)writer_family)(functions guestAst)=true/\ forallb(YaD(Ybod YRY 64)Ykd)(functions guestAst)=true) /\ forallb(entry_ok YRY writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YbpJ:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global YRY].
Definition YbpK(p:prog 64):=match p with Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "key_to_nibbles") &&negb(match args with[Var Local key;Const n;Var Global buf]=>bool_decide(key=strlit "key_hash32") &&bool_decide(n=n2w 32)&&bool_decide(buf=YRY)|_=>false end)|_=>false end.
Example dispatch_key_arguments:forallb(YaD YbpK YpK)(functions guestAst)=true/\ excludes_site YbpK YpK YaN=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbpL {F}(en s:state 64 F)p args:code en=Yi ->reached YaN en p s ->YJ p(strlit "key_to_nibbles")args ->args=YbpJ.
Proof.
intros C At Here;pose proof(YaR YbpK YpK(proj1 dispatch_key_arguments)_ _ _ _ C(proj2 dispatch_key_arguments)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YbpK]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YRY)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qah.
Local Opaque guestAst.
Theorem YbpM input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaN en ->reached YaN en site s ->YJ site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs&A&L&Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yi);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YQ guestAst _ s0 D). }
destruct nibble_global_sources as(Only&Observe&Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YbpL en s site args(YN _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybok YRY 64 Small eq_refl _ _ D)as Init.
destruct(Yboj YRY 64 Small Only Observe Callees start M(Yaa _ _ _ D)Init site s All)as(buf&Buf&End).
cbn[YbpJ extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ All),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YbpI _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qyy.
Module QaEp.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiH QiB Qdx Qap Qdg Qch Qjf QZa Qa9u Ql1 Qav Qbs.
Definition YbpN f:=YbRN f&&negb(bool_decide(f=strlit "depth0_prepare")).
Example nested_reservoir_exclusion:forallb(YaD YbRC YbpN)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbpO:=match Ya4 with Seq _(Dec _ _ _ b)=>b|_=>Skip end.
Definition YbpP:=Dec(strlit "msg")One(Yhb 112)YbpO.
Example depth_message_origin:Ya4=Seq Skip YbpP.
Proof. reflexivity. Qed.
Example reservoir_message_scope:scoped_slot(strlit "msg")YbRC YbpN YbpO=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbpO.
Lemma YbpQ {F}(en s:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->reached Ya4 en YbRA s ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At;rewrite depth_message_origin in At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(a&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(other&mid&Edge' &_)];[discriminate Bad|inversion Edge'].
- match goal with R:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(b&v&Step&Tail)];[discriminate Bad|].
unfold YbpP in Step;inversion Step;subst.
pose proof(Yfl en ev 112 msg E D Cell)as Read.
match goal with R:eval en _=Some _|- _=>rewrite Read in R;injection R as<- end.
unfold Ya;rewrite(YbRJ(strlit "msg")YbRC YbpN nested_reservoir_exclusion YbpO reservoir_message_scope(set_var(strlit "msg")(ValWord msg)en)s YbRA C Tail eq_refl).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YbpR {F}(en:state 64 F)ev rec msg:mapped en ->Yre en ev rec ->Yer ev ->Yl en ev 112=panSem.Word msg -> (rec+n2w 16)%w<>(msg+n2w 48)%w ->YbRF en ev rec.
Proof.
intros M Root(_&Cells)V Away s local At _ L.
assert(D:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(YbpQ en s ev msg(proj1 M)(proj1 Root)D V At)as Local.
unfold Ya in L,Local;rewrite Local in L;injection L as<-;exact Away.
Qed.
End QaEp.
Module QPj.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qaq QiB Qdx Qap Qdg Qav Qbs QbN.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QaEp Qav.
Definition YbpS(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "prepare_dispatch")|_=>false end.
Example inside_depth_excludes_dispatch:forallb(YaD YbpS YbpN)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Paths.
Context {F:Type}(en:state 64 F)(addr:word 64).
Definition YbpT p:=forall s t,reached Ya4 en p s ->evaluate(p,s)=(None,t) ->memory t addr=memory s addr.
Fixpoint YbpU(p:prog 64):Prop:=if excludes_site YbpS YbpN p then True else match p with|Dec _ _ _ b=>YbpU b|Seq a b=>YbpU a/\YbpU b/\ (excludes_site YbpS YbpN b=false ->YbpT a) |Call(Some(None,None))f _=>YbpN f=true|_=>False end.
Local Opaque Yi evaluate.
Lemma YbpV p:YbpU p ->forall s site t,code s=Yi ->reached Ya4 en p s ->reached p s site t ->YbpS site=true ->memory t addr=memory s addr.
Proof.
induction p;intros Check st site fin C At R Mark;cbn[YbpU]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaR _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];try contradiction;destruct(Ya3 _ _ _ _ R)as[(_& ->)|(x&u&E&Tail)];try reflexivity;pose proof(YfE _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L&Right&Fr);inversion E;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with|- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaR _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaR _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Definition depth_authorizations:=match Ya4 with Seq _(Dec _ _ _(Dec _ _ _(Seq a _)))=>a|_=>Skip end.
Lemma skip_prefix:YbpT Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. Qed.
Lemma YbpW:YbpT depth_authorizations ->YbpU Ya4.
Proof.
intro Auth;change(True/\ (True/\ (True/\ ((YbpN(strlit "prepare_dispatch")=true) /\ True/\ (true=false ->YbpT(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->YbpT Skip)) /\ (false=false ->YbpT depth_authorizations)) /\ (false=false ->YbpT Skip)).
repeat split;intros;try discriminate;try exact Auth;apply skip_prefix.
Qed.
End Paths.
Theorem YbpX {F}(en s:state 64 F)ev msg site args:code en=Yi ->Yl en ev 112=panSem.Word msg ->YbpT en(ev+n2w 112)%w depth_authorizations ->reached Ya4 en site s ->YJ site(strlit "prepare_dispatch")args ->Yl s ev 112=panSem.Word msg.
Proof.
intros C Init Auth At Here;assert(Mark:YbpS site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
unfold Yl;rewrite(YbpV en _ Ya4(YbpW en _ Auth)en site s C(reached_root _ _)At Mark);exact Init.
Qed.
End QPj.
Module Qv7.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qaj Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak Qag Qcu QbI QcI QbK Qaq QiB Qac QdV Qdx Qbf Qdb Qap QaK Qdg Qch QZa Qaa.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QPj QaEp.
Definition YbpY f:=bool_decide(f=strlit "set_delegation")||bool_decide(f=strlit "frame_state_gas_used").
Example authorization_plan:Yfm Y21 YbpY depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_keeps_active:keeps_key(strlit "ev")YnL Ya4=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbpZ {F}(en:state 64 F)ev msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n ev -> (forall p s args b ls rt,reached Ya4 en p s ->YJ p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->YfJ b(set_locals ls(dec_clock s))(ev+n2w 112)%w) ->YbpT en(ev+n2w 112)%w depth_authorizations.
Proof.
intros M Ev Cells Value Ext Floor Delegate initial final At Run.
set(addr:=(ev+n2w 112)%w). set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,Yx t=Yx s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:Yez Ya4 en P depth_authorizations).
{ refine(YAr Ya4 en P Same Y21 YbpY _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold Y21 in Q;apply orb_true_iff in Q as[Pure|Q].
+exact(Same _ _(YdJ _(@Yh3 F)p Pure s t r(YN _ _(proj1 M)_ _ Visit)E)Prior).
+pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)depth_keeps_active Visit))as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Global Ev).
destruct(YbRD p Q)as[Eq|[Eq|Eq]];subst p;pose proof(YNe _ _ _ _ _ E Flow)as ->;unfold P in*.
*rewrite(YtE _ _ _ _ _(w2n ev+200)Ms(YdQ s _ ev 200 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|unfold addr;rewrite Yq by(pose proof(proj1 Cells);lia);lia].
*rewrite(YtE _ _ _ _ _(w2n ev+192)Ms(YdQ s _ ev 192 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|unfold addr;rewrite Yq by(pose proof(proj1 Cells);lia);lia].
*pose proof(YbpQ en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yl s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbT s t _ _ _ _(Ybj s _ msg(n2w 48)Local) (Yfl s ev 72 w Active D W)E)as(_&_&Keep).
rewrite Keep;[exact Prior|intro Eq;apply(f_equal w2n)in Eq;unfold addr in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616 in*;lia);lia].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold YbpY in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;pose proof(YN _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs&_&L&_).
+assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Yh guestFn_set_delegation,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in*;unfold P in*;rewrite(Yh0 _ st addr C(Delegate _ _ _ _ _ _ Visit Here Enter) (_,st) (reached_root _ _)ltac:(vm_compute;reflexivity)r t E);exact Prior.
+assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(YdJ _(@Yh3 F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
End Qv7.
Module QyN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qdo Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav QG Qlc Qf7.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qad.
Import alignment.
Import QxW QbW Qax.
Import panLang.
Definition YcL:=Yh guestFn_set_delegation.
Definition YYA:=strlit "code".
Definition Ybpa(i:N):exp 64:=if i=?0 then Var Local YYA else increment YYA(n2w i).
Definition prefix_byte i n:prog 64:=StoreByte(Ybpa i)(Const(n2w n)).
Definition copy_args:list(exp 64):=[Ybpa 3;panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)].
Definition Ybpb:prog 64:=Call(Some(None,None))(strlit "memcpy")copy_args.
Definition YXC:prog 64:=Call(Some(None,None))(strlit "set_code")[Var Local(strlit "authority");Var Local YYA;Const(n2w 23)].
Definition copy_tail:=Seq Ybpb YXC.
Definition Ybpc:=Seq(prefix_byte 2 0)copy_tail.
Definition Ybpd:=Seq(prefix_byte 1 1)Ybpc.
Definition first_tail:=Seq(prefix_byte 0 239)Ybpd.
Definition Ybpe:=DecCall YYA One(strlit "alloc")[Const(n2w 24)]first_tail.
Definition Ybpf(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=YYA)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition Ybpg i(e:exp 64):=match e with|Var Local k=>bool_decide(k=YYA)&&(i=?0) |Op Add[Var Local k;Const w]=>bool_decide(k=YYA)&&bool_decide(w=n2w i) |_=>false end.
Definition Ybph i n(p:prog 64):=match p with StoreByte e(Const v)=>Ybpg i e&&bool_decide(v=n2w n)|_=>false end.
Definition copy_mark(p:prog 64):=match p with Call _ f[e;_;Const n]=>bool_decide(f=strlit "memcpy")&&Ybpg 3 e&&bool_decide(n=n2w 20)|_=>false end.
Definition Ybpi(m:prog 64->bool)(p:prog 64):=match p with Seq a _=>m a|_=>false end.
Example allocation_sources:forallb(YaD Ybpf writer_family)(functions guestAst)=true/\ forallb(YaD Ybpf Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example header_parents:Yq5(Ybpi(Ybph 0 239))Ybpe/\Yq5(Ybpi(Ybph 1 1))first_tail/\ Yq5(Ybpi(Ybph 2 0))Ybpd/\Yq5(Ybpi copy_mark)Ybpc/\ Yq5(Ybph 0 239)first_tail/\Yq5(Ybph 1 1)Ybpd/\ Yq5(Ybph 2 0)Ybpc/\Yq5 copy_mark copy_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition code_buffer {F}(s:state 64 F):=exists dst,Ya s YYA dst/\w2n dst+24<=scratchStart.
Lemma Ybpj {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start first_tail s ->code_buffer s.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YkM _ _ _ _ _(proj1 header_parents)C At eq_refl)as(en&Alloc&Step).
pose proof(YCP Ybpf(proj1 allocation_sources)(proj2 allocation_sources)eq_refl eq_refl eq_refl start en Ybpe M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold Ybpe in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YN _ _ C _ _ Alloc),Yey in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yd8 st z(n2w 24)v(YN _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64))with 24 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Import Qdo.
Section Header.
Context {F:Type}(start:state 64 F).
Definition Ybpk p:=forall s,reached QG.entry_call start p s ->code_buffer s.
Context(C:code start=Yi).
Lemma Ybpl m a b:Yq5 m(Seq a b) ->m b=true ->a<>b ->nested_stride YYA a=Some 0 ->Ybpk(Seq a b) ->Ybpk b.
Proof.
intros Parents Mark Ne Fr Buf s At;destruct(YkM _ _ _ _ _ Parents C At Mark)as(en&Visit&Edge).
destruct(Buf en Visit)as(dst&D&End);inversion Edge;subst;try congruence.
exists dst;split;[|exact End].
match goal with H:evaluate(_,_)=(None,_) |- _=>pose proof(YhI _ _ _ Fr en _ D)as Keep;rewrite H,(proj1 WORD_ADD_0)in Keep;exact Keep end.
Qed.
Lemma Ybpm m a b:Yq5 m(Seq a b) ->m a=true ->a<>b ->Ybpk(Seq a b) ->Ybpk a.
Proof.
intros Parents Mark Ne Buf s At;destruct(YkM _ _ _ _ _ Parents C At Mark)as(en&Visit&Edge).
inversion Edge;subst;[exact(Buf _ Visit)|congruence].
Qed.
Lemma Ybpn:mapped start ->base_addr start=n2w sourceBase ->Ybpk(prefix_byte 0 239) /\Ybpk(prefix_byte 1 1) /\Ybpk(prefix_byte 2 0) /\Ybpk Ybpb.
Proof.
intros M Base;destruct header_parents as(P0&P1&P2&P3&A&B&D&E).
assert(First:Ybpk first_tail)by(intros s R;exact(Ybpj start s M Base R)).
assert(Second:Ybpk Ybpd)by(exact(Ybpl _ _ _ P1 eq_refl ltac:(discriminate)eq_refl First)).
assert(Third:Ybpk Ybpc)by(exact(Ybpl _ _ _ P2 eq_refl ltac:(discriminate)eq_refl Second)).
assert(Copy:Ybpk copy_tail)by(exact(Ybpl _ _ _ P3 eq_refl ltac:(discriminate)eq_refl Third)).
repeat split;first[exact(Ybpm _ _ _ A eq_refl ltac:(discriminate)First)|exact(Ybpm _ _ _ B eq_refl ltac:(discriminate)Second)|exact(Ybpm _ _ _ D eq_refl ltac:(discriminate)Third)|exact(Ybpm _ _ _ E eq_refl ltac:(discriminate)Copy)].
Qed.
End Header.
End QyN.
Module Qzx.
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
Import Qap Qbe Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt QG Qlc Qaq.
Import QN QJ QcI Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq.
Import alignment.
Import QAe QbW.
Import panLang.
Import QyN.
Definition Ybpo a v:=Ybph 0 239(StoreByte a v)||Ybph 1 1(StoreByte a v)||Ybph 2 0(StoreByte a v).
Lemma Ybpp {F} mark a b(start s:state 64 F)p:Yq5 mark(Seq a b) ->mark b=false ->code start=Yi ->reached QG.entry_call start p s ->mark p=true ->p=a.
Proof.
intros Parent Off C At On;destruct(YkM _ _ _ _ _ Parent C At On)as(en&Visit&Edge).
inversion Edge;subst;congruence.
Qed.
Lemma Ybpq {F}(start s:state 64 F)a e dst addr:mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->reached QG.entry_call start(StoreByte a e)s ->Ybpo a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst.
Proof.
intros M Base Floor At Mark Dest.
destruct(Ybpn start(proj1 M)M Base)as(First&Second&Third&Copy).
destruct header_parents as(_&_&_&_&A&B&D&_).
unfold Ybpo in Mark;repeat rewrite Bool.orb_true_iff in Mark;destruct Mark as[[H|H]|H].
all:first[pose proof(Ybpp _ _ _ _ _ _ A eq_refl(proj1 M)At H)as Eq|pose proof(Ybpp _ _ _ _ _ _ B eq_refl(proj1 M)At H)as Eq|pose proof(Ybpp _ _ _ _ _ _ D eq_refl(proj1 M)At H)as Eq].
all:rewrite Eq in At;injection Eq as -> ->;first[destruct(First s At)as[buf[Ptr Bound]]|destruct(Second s At)as[buf[Ptr Bound]]|destruct(Third s At)as[buf[Ptr Bound]]].
- change(FLOOKUP(locals s)YYA=Some(ValWord dst))in Dest;unfold Ya in Ptr;rewrite Ptr in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n buf/8*8)in Eq;lia.
- change(eval s(increment YYA(n2w 1))=Some(ValWord dst))in Dest;rewrite(Ybj s _ buf _ Ptr)in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 1)%w/8*8)in Eq;rewrite Yq in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
- change(eval s(increment YYA(n2w 2))=Some(ValWord dst))in Dest;rewrite(Ybj s _ buf _ Ptr)in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 2)%w/8*8)in Eq;rewrite Yq in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ybpr {F}(start s:state 64 F)site args b ls rt addr:mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->reached QG.entry_call start site s ->copy_mark site=true ->YJ site(strlit "memcpy")args ->QJ.entry_call s(strlit "memcpy")args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Floor At Mark Here(vs&Args&L&Tick).
destruct header_parents as(_&_&_&_&_&_&_&Parent).
pose proof(Ybpp _ _ _ _ _ _ Parent eq_refl(proj1 M)At Mark)as ->.
destruct Here as(_& <-);destruct(Ybpn start(proj1 M)M Base)as(_&_&_&Copy).
destruct(Copy s At)as(buf&Ptr&Bound).
change(extra.OPT_MMAP(eval s)[increment YYA(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybj s _ buf _ Ptr)in Args;destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YbfE _(buf+n2w 3)%w 20 addr);try reflexivity;rewrite Yq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzx.
Module QHK.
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
Import QAw.
Open Scope N_scope.
Import Qam QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qcu QcI Qaq QbP QiB Qdx Qap Qav.
Import asm.
Import panLang.
Import Q9i.
Import Parameters.
Import Qs5 Qw3 QY QOW Qbz QBH QDH QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QyN Qzx.
Lemma YUW {F}(s:state 64 F)f args b ls rt ev addr:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) -> (forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YqE f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Away Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YeI YbRz fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")YnL b=true).
{ apply(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold YqE in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaR _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRy a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbS0 a e Check)as(i&I& -> &Sc);destruct(Yaea _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdQ q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
exact(Away i I).
- intros a e q dst At;pose proof(YaR _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
Definition Ybps f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_new";"htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Definition Ybpt f:=YqE f||bool_decide(f=strlit "acct_new")||bool_decide(f=strlit "sk_make")||Ybps f.
Definition Ybpu p f:=if bool_decide(f=strlit "memcpy")then copy_mark p else bounded_writers Ybpt 12 f.
Example delegation_cut_checked:site_writer_check(fun _ _=>false)Ybpo Ybpu YcL=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_keeps_active:keeps_key(strlit "ev")YnL YcL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybpv input ctxt s0 k en ev addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n addr ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) -> (forall site s f args b ls rt,reached YcL en site s ->YJ site f args ->Ybps f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr) ->YfJ YcL en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
apply(YbRq(fun _ _=>false)Ybpo Ybpu YcL en addr delegation_cut_checked).
- intros site s f args b ls rt At Here Good Enter;unfold Ybpu in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+apply bool_decide_spec in Eq;subst f;exact(Ybpr start s site args b ls rt addr M Base Floor(reached_trans _ _ _ _ _ _ Root At)Good Here Enter).
+refine(YbfM Ybpt YcL en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Entry.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold Ybpt in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
*pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C delegation_keeps_active Visit))as G.
exact(YUW u g xs q loc sh ev addr(YN _ _ C _ _ Visit) (eq_trans G Ev)Away Fee Entry).
*apply bool_decide_spec in Acct;subst g.
assert(G:YiN start(strlit "empty_trie_root")).
{ change(YiN s0(strlit "empty_trie_root"));eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybp1 start u p xs q loc sh addr M Base G All Call Entry Floor).
*apply bool_decide_spec in Sk;subst g.
destruct(Ybop start M Base(Yboq _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YN _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybos(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
*exact(Data _ _ _ _ _ _ _ Visit Call Other Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(Ybpq start st a e dst addr M Base Floor(reached_trans _ _ _ _ _ _ Root Visit)Mark Dest).
Qed.
End QHK.
Module QR4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Import Qt7.
Local Opaque Yi.
Import QaM Qwt Qav Qbs QG Qlc Qaq Qf7.
Import QN QJ QcI Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QxW Qax.
Import panLang.
Import QaCs QiB QbX QaCr Qak QFM.
Import list.
Import extra.
Import QbN Q4m Qa9u Qa9x Q9i.
Definition table_fields:=match Yh guestFn_htab_new with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition header_key:=strlit "t".
Definition Ybpw(p:prog 64):=match p with Store(Op Add[Var Local k;Const off])_=>bool_decide(k=header_key)&&(w2n off<=?80)|_=>false end.
Definition Ybpx:YbRb:=(FEMPTY|+ (strlit "key_len",One)) |+ (strlit "cap",One).
Example table_field_checks:forallb(YaD Ybpw YbRw)(functions guestAst)=true/\ scoped_slot header_key Ybpw YbRw table_fields=true/\ scalar_store_scope Ybpw YbRw Ybpx table_fields=true/\ YbRr(fun a e=>Ybpw(Store a e))(fun _ _=>false)YbRw table_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_offset a e:Ybpw(Store a e)=true ->exists i,w2n i<=80/\a=increment header_key i.
Proof. intro Q;unfold Ybpw in Q;solve_mark_match Q;apply andb_true_iff in Q as(K&B);apply bool_decide_spec in K;subst;apply N.leb_le in B;eauto. Qed.
Lemma Ybpy {F}(s:state 64 F)t addr:code s=Yi ->Ya s header_key t ->YbRc Ybpx s ->w2n t+88<=w2n addr ->YfJ table_fields s addr.
Proof.
intros C Ptr Lex End;destruct table_field_checks as(Closed&Scope&Shapes&Direct).
apply(YbRs _ _ _ _ _ _ Direct).
- intros p u f xs b ls rt At Here Read Enter.
pose proof(YN _ _ C _ _ At)as Cu.
pose proof(YeI Y4U YbRw dispatch_readers_closed u f xs b ls rt Cu Enter Read)as Z.
split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaR Y4U YbRw dispatch_readers_closed _(set_locals ls(dec_clock u))_ st Cu Z Visit)as Bad;discriminate Bad.
- intros a e u dst v At Mark D V.
destruct(YNs _ _ Closed _ _ Shapes s u a e C Lex At Mark v V)as(w& ->).
pose proof(YbRJ header_key _ _ Closed table_fields Scope s u _ C At Mark)as Same.
destruct(field_offset _ _ Mark)as(i&B& ->);rewrite(Ybj u _ t _(eq_trans Same Ptr))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n i),Yq in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a e st dst At Bad;discriminate Bad.
Qed.
Definition Ybpz(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=header_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 88)|_=>false end.
Example table_alloc_sources:forallb(YaD Ybpz writer_family)(functions guestAst)=true/\forallb(YaD Ybpz Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ybq0:=[(strlit "key_len",One);(strlit "cap",One)].
Example table_decl:FLOOKUP Yi(strlit "htab_new")=Some(Ybq0,(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybq1 {F}(s:state 64 F)args ls rt p:code s=Yi ->lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->exists(l c:panSem.v 64),FLOOKUP ls(strlit "key_len")=Some l/\ FLOOKUP ls(strlit "cap")=Some c/\shape_of l=One/\shape_of c=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,table_decl in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Ybq0]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
do 2 eexists;repeat split;reflexivity||symmetry;assumption.
Qed.
Lemma Ybq2 {F}(s:state 64 F)args ls rt p:code s=Yi ->lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->YbRc Ybpx(set_locals ls s).
Proof.
intros C L;destruct(Ybq1 s args ls rt p C L)as(l&c&Len&Cap&Sl&Sc).
intros key sh;unfold Ybpx;rewrite !FLOOKUP_UPDATE;destruct(decide(key=strlit "cap"))as[->|N];[|destruct(decide(key=strlit "key_len"))as[->|N2]];intro E.
- injection E as<-;unfold YLC;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "cap"))=Some One);rewrite Cap;cbn;congruence.
- injection E as<-;unfold YLC;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "key_len"))=Some One);rewrite Len;cbn;congruence.
- rewrite FLOOKUP_EMPTY in E;repeat match type of E with context[if ?x then _ else _]=>destruct x end;congruence.
Qed.
Local Opaque table_fields Yh Yi evaluate.
Theorem Ybq3 {F}(start s:state 64 F)site args p ls rt addr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->YJ site(strlit "htab_new")args ->QJ.entry_call s(strlit "htab_new")args p ls rt ->scratchStart<=w2n addr ->YfJ p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At Here Enter Floor;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&A&L&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ C table_decl L)as ->.
pose proof(Ybq2 _ _ _ _ _ C L)as Lex.
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yh guestFn_htab_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YCP Ybpz(proj1 table_alloc_sources)(proj2 table_alloc_sources)eq_refl eq_refl eq_refl start en(Yh guestFn_htab_new)M Base eq_refl Site)as(hp&Hp&Lo&Hi&Align).
apply Ybf5;intros q t Path.
assert(Form:Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]table_fields)by reflexivity.
rewrite Form in Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(b&u&Edge&More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(av&AA&LL&_);injection AA as<- end.
all:unfold lookup_code in LL;rewrite C in LL||change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yey in LL;destruct(_&&_)%bool in LL;[injection LL as<- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaR Y4U YbRw dispatch_readers_closed(Yh guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
- lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(Yd8 st z(n2w 88)v C eq_refl E)as(ptr&Old&Room&End&Ret&_)end.
subst val.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Hi);change(w2n(n2w 88:word 64))with 88 in Room;change(w2n Yy)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>assert(Fields:YfJ table_fields st addr)end.
{ lazymatch goal with|-YfJ _ ?st _=>apply(Ybpy st hp addr)end; [exact(YfE _ en _ _ C Edge)|reflexivity| |lia].
intros key sh Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YLC;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key sh Known). }
destruct Fields as(W&B);destruct q;try exact Logic.I; [intros dst v;exact(W _ _ _ dst v More)|intro dst;exact(B _ _ _ dst More)].
Qed.
End QR4.
Module QSm.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav QG Qah Qaw Qlc Qaq.
Import QN QJ QcI Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY.
Import alignment.
Import panLang.
Import QaCs QiB QbX QaEk QaEo.
Import SourceSemantics.
Import Qyy QyN QaEp.
Example delegation_key_arguments:forallb(YaD YbpK YbpN)(functions guestAst)=true/\ excludes_site YbpK YbpN YcL=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ybq4 {F}(en s:state 64 F)p args:code en=Yi ->reached YcL en p s ->YJ p(strlit "key_to_nibbles")args ->args=YbpJ.
Proof.
intros C At Here;pose proof(YaR YbpK YbpN(proj1 delegation_key_arguments)_ _ _ _ C(proj2 delegation_key_arguments)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YbpK]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YRY)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qah.
Local Opaque guestAst.
Theorem Ybq5 input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->reached YcL en site s ->YJ site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs&A&L&Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yi);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YQ guestAst _ s0 D). }
destruct nibble_global_sources as(Only&Observe&Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(Ybq4 en s site args(YN _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybok YRY 64 Small eq_refl _ _ D)as Init.
destruct(Yboj YRY 64 Small Only Observe Callees start M(Yaa _ _ _ D)Init site s All)as(buf&Buf&End).
cbn[YbpJ extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ All),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YbpI _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End QSm.
Module Q0u.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qcu QcI Qaq QiH QiB Qdx Qap Qdg Qch Qaa.
Import asm.
Import panLang.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import Qv7 QHK QR4 QSm QyN.
Definition Ybq6 f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256"]).
Lemma Ybq7 f:Ybps f=true ->f=strlit "htab_new" \/f=strlit "key_to_nibbles" \/Ybq6 f=true.
Proof.
unfold Ybps;rewrite existsb_exists;intros(g&In&Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Theorem Ybq8 input ctxt s0 k en ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 en ->Yre en ev rec ->w2n rec+104<=w2n ev ->Yer ev ->scratchStart<=w2n rec ->w2n msg+176<=scratchStart ->Yl en ev 112=panSem.Word msg -> (forall entry,reached Ya4 en YcL entry ->forall site s f args b ls rt,reached YcL entry site s ->YJ site f args ->Ybq6 f=true ->QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->YfJ b(set_locals ls(dec_clock s))addr) -> (forall site s args b ls rt,reached Ya4 en site s ->YJ site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->YfJ b(set_locals ls(dec_clock s))(ev+n2w 112)%w/\ (Yre s ev rec ->YfJ b(set_locals ls(dec_clock s))(rec+n2w 16)%w)).
Proof.
intros D start Depth Root Gap Cells Floor Ext Value Delegate.
intros site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Depth)as C.
pose proof(YN _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&L&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached Ya4 en YcL entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as BodyAt.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
assert(W:forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->YfJ YcL entry addr).
{ intros addr Choice;assert(FloorA:scratchStart<=w2n addr).
{ destruct Choice as[Eq|Eq];rewrite Eq;rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
apply(Ybpv input ctxt s0 k entry ev addr D BodyAt(eq_trans G(proj1 Root))FloorA).
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Choice as[Eq|Eq];rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia.
- intros p u f xs q loc sh Visit Call Class H;pose proof(reached_trans _ _ _ _ _ _ BodyAt Visit)as All.
destruct(Ybq7 f Class)as[Eq|[Eq|Other]];[subst f|subst f|exact(Delegate _ Body _ _ _ _ _ _ _ Visit Call Other H addr Choice)].
+exact(Ybq3 start u p xs q loc sh addr M(Yaa _ _ _ D)All Call H FloorA).
+exact(Ybq5 input ctxt s0 k entry p u xs q loc sh addr D BodyAt Visit Call H FloorA). }
split;[apply W;left;reflexivity|intro _Root;apply W;right;reflexivity].
Qed.
End Q0u.
Module QDJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaY Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG Qlc Qaq Qf7.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import Qu3 Qan QmQ QcB QxW Qig QbW Qax.
Import panLang.
Import Qu3 QiB.
Definition Ybq9:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition YMO:=Call(Some(None,None))(strlit "keccak256")Ybq9.
Definition hash_site(p:prog 64):=match p with Call(Some(None,None))f[Var Local a;Const n;Var Local h]=>bool_decide(f=strlit "keccak256")&&bool_decide(a=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(h=strlit "h")|_=>false end.
Definition hash_tail:=match Yh guestFn_ws_account_leaf with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ b))=>b|_=>Skip end.
Definition hash_seq:=Seq YMO hash_tail.
Definition YbqA:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]hash_seq.
Definition YbqB(p:prog 64):=match p with Seq a _=>hash_site a|_=>false end.
Definition YbqC(p:prog 64):=match p with DecCall _ _ _ _ b=>YbqB b|_=>false end.
Example hash_sources:Yq5 hash_site hash_seq/\Yq5 YbqB YbqA.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_sources:forallb(YaD YbqC writer_family)(functions guestAst)=true/\ forallb(YaD YbqC Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YbqD(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")&&negb(hash_site p)|_=>false end.
Example only_dispatch_hash:forallb(YaD YbqD YpK)(functions guestAst)=true/\ excludes_site YbqD YpK YaN=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbqE {F}(en s:state 64 F)p args:code en=Yi ->reached YaN en p s ->YJ p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaR _ _(proj1 only_dispatch_hash)_ _ _ _ C(proj2 only_dispatch_hash)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbqD ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Local Opaque hash_tail.
Lemma YbqF {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YMO s ->exists dst,Ya s(strlit "h")dst/\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YkM _ _ _ _ _(proj1 hash_sources)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq YMO hash_tail)mid YMO s)in Edge;inversion Edge;subst.
destruct(YkM _ _ _ _ _(proj2 hash_sources)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YCP YbqC(proj1 hash_alloc_sources) (proj2 hash_alloc_sources)eq_refl eq_refl eq_refl start en YbqA M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold YbqA in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YN _ _ C _ _ Alloc),Yey in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yd8 st z(n2w 32)v(YN _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64))with 32 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Example early_hash_exclusion:forallb(YaD hash_site YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbqG {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site hash_site YL6 a=true ->hash_site p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ early_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YbqH {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->hash_site p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YbqG YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YbqG YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YbqG Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import QaQ.
End QDJ.
Module QaEq.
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
Import Qap Qbe QaY Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qan QG Qlc Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq QY.
Import alignment.
Import Qan Qig.
Import panLang.
Import Qzx QiB QDJ QDB Qfe QgF QaQ QaY Qmx QaV.
Import list.
Import extra.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbqI {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaN en ->reached YaN en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(YbqE en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Ybpp _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn9 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YbqF start s M Base All)as(out&Out&Fit).
destruct(YbqH start s YMO M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybq9=Some vs)in A;cbn[Ybq9 extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybnf entry t YcZ YcY out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YzR,YiR,Yok;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End QaEq.
Module QZJ.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaj Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak QbI QcI QbK Qaq QiB Qf5 Qdx Qbf Qdb Qap.
Import asm.
Import panLang.
Import Parameters.
Import QOW.
Import SourceSemantics Parameters.
Import QOW.
Section Calls.
Variables(semantic spatial:funname->bool) (write_depth:nat).
Fixpoint call_frame_check(n:nat)(f:funname):bool:=if semantic f then true else if bounded_writers spatial write_depth f then true else match n with O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>Yfm YmL(call_frame_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64)(C:code start=Yi).
Variable initial:word_lab 64.
Definition YnW(s:state 64 F):=memory s addr=initial.
Hypothesis Semantic:forall site f args,semantic f=true ->YJ site f args ->YcR root start YnW site f args.
Hypothesis Spatial:forall site s f args b ls rt,reached root start site s ->YJ site f args ->spatial f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst evaluate.
Lemma YyH(s t:state 64 F):Yx t=Yx s ->YnW s ->YnW t.
Proof. intros Eq;unfold YnW;rewrite(f_equal fst Eq:memory t=memory s);auto. Qed.
Theorem YbqJ fuel:forall p f args,call_frame_check fuel f=true ->YJ p f args ->YcR root start YnW p f args.
Proof.
induction fuel as[|fuel IH];intros p f args Good Here;cbn[call_frame_check]in Good.
all:destruct(semantic f)eqn:Sem.
1,3:exact(Semantic p f args Sem Here).
all:destruct(bounded_writers spatial write_depth f)eqn:W.
2:discriminate Good.
all:intros s b ls rt r t At Prior Enter E Flow;pose proof(YN _ _ C _ _ At)as Cs.
1,2:pose proof(YbfM spatial root start addr C Spatial write_depth p s f args b ls rt At Here W Enter)as Foot;unfold YnW in*;rewrite(Yh0 _(set_locals ls(dec_clock s))addr Cs Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cs Enter)r t E);exact Prior.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
pose proof Enter as(vs&A&L&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Body:Yez root start YnW body).
{ refine(YAr root start YnW YyH YmL(call_frame_check fuel)_ IH body Good).
intros q Pure u o z Site In Run _;apply(YyH u z);[|exact In].
exact(YdJ _(@Yh3 F)q Pure u z o(YN _ _ C _ _ Site)Run). }
apply(Body _ _ _ Inside Prior E).
destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End Calls.
End QZJ.
Module QaEr.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ.
Definition YbqK f:=bool_decide(f=strlit "keccak256").
Definition YbqL f:=YbqK f||bool_decide(f=strlit "decode_account_from_leaf").
End QaEr.
Module QaEs.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qag Qcu QbI QcI QbK Qaq QaV QiB Qac Qf5 Qdx Qbf Qdb Qap Qch Qav Qaa.
Import asm.
Import panLang.
Import Qig Q4m.
Import Parameters.
Import QFM Qw3 QyU QY QO4 QUu Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ.
Definition YbqM(p:prog 64):=YmL p||YbfH p||match p with Store a e=>YbRx a e|_=>false end.
Definition YbqN f:=existsb(fun g=>bool_decide(f=g))YbfR.
Definition YbqO f:=YbRw f||YqE f||bool_decide(f=strlit "compute_jumpdests") ||YbqN f.
Example semantic_dispatch_check:Yfm YbqM YbqO YaN=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbqP ev addr:Yer ev ->w2n addr<w2n ev ->forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w.
Proof.
intros Cells Below i Small _ Eq;apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(proj1 Cells);lia);lia.
Qed.
Lemma YbqQ {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr -> (forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->reached YaN en(Store a e)s ->YbRx a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRx in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(YbRo en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRt a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfP(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdQ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Away;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YEB _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Theorem YbqR input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) -> (forall p args,YJ p(strlit "compute_jumpdests")args ->YcR YaN en(YnW addr(memory en addr))p(strlit "compute_jumpdests")args) -> (forall p f args,List.In f YbfR ->YJ p f args ->YcR YaN en(YnW addr(memory en addr))p f args) ->evaluate(YaN,en)=(r,t) ->Yah r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@YnW F addr(memory en addr))end.
assert(Keep:Yez YaN en P YaN).
{ refine(YAr _ _ P(YyH addr(memory en addr))YbqM YbqO _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold YbqM in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s z o(YN _ _ C _ _ Visit)E)Val).
+apply YbfO in Copy;subst p.
refine(YbNH YaN en P(YyH addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(YbfL start u b ls rt addr M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YN _ _ C _ _ At)as Cu;unfold P,YnW in*;rewrite(Yh0 b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+destruct p;try discriminate Direct;unfold P,YnW in*;rewrite(YbqQ en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor Away Visit Direct E);exact Val.
- intros p f args H Here;unfold YbqO in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(YeI Y4U YbRw dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:YfJ b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaR Y4U YbRw dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,YnW in*;rewrite(Yh0 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Away;lia. }
pose proof(YUW s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,YnW in*;rewrite(Yh0 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+unfold YbqN in Query;apply existsb_exists in Query as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
Theorem YbqS input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->w2n addr<w2n ev -> (forall p args,YJ p(strlit "compute_jumpdests")args ->YcR YaN en(YnW addr(memory en addr))p(strlit "compute_jumpdests")args) -> (forall p f args,List.In f YbfR ->YJ p f args ->YcR YaN en(YnW addr(memory en addr))p f args) ->evaluate(YaN,en)=(r,t) ->Yah r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Below Bitmap Data Run Flow.
exact(YbqR input ctxt s0 k en ev msg addr r t D Root Ev Cells Value Ext Floor(YbqP ev addr Cells Below)Bitmap Data Run Flow).
Qed.
End QaEs.
Module QaEt.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ Qmx.
Example bitmap_no_error:evm_safe_callee 6(strlit "compute_jumpdests")=true.
Proof. vm_compute;reflexivity. Qed.
End QaEt.
Module QaEu.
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
Import QAw.
Open Scope N_scope.
Import QN QT Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab.
Local Opaque evaluate.
Import QvI QaH Qaf.
Import SourceSemantics.
Import Qak QbK Qaq Qb0 QvI QiH QiB Qac QRr Qa9r Qdx Qbf Qdb Qap QsQ Qdg Qch QZa.
Definition YbqT {F}(en:state 64 F)ev rec:=forall p f args,YFB f=true ->YJ p f args ->YcR Ya4 en(fun s=>root_credit s ev rec YYi)p f args.
Theorem YbqU {F}(en t:state 64 F)ev rec rv:mapped en ->Yre en ev rec ->w2n rec+104<=w2n ev ->Yer ev ->YbRF en ev rec ->YbqT en ev rec ->evaluate(Ya4,en)=(Some(panSem.Return rv),t) ->Yre t ev rec.
Proof.
intros M Root Gap Cells Reservoir Calls Run.
set(P:=fun s:state 64 F=>root_credit s ev rec YYi).
assert(Plan:Yez Ya4 en P Ya4).
{ refine(YAr Ya4 en P(fun s t Eq=>YAY s t ev rec YYi Eq)Y21 YbRE _ _ Ya4 direct_prepare_plan).
- intros p H;unfold Y21 in H;apply orb_true_iff in H as[Pure|H];[exact(YbQb _ _ _ _ _ _(proj1 M)Pure)|].
apply YbRD in H;intros s r z At Fund E Flow;apply YbNQ;apply YbNQ in Fund.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct H as[H|[H|H]];subst p;pose proof(YNe _ _ _ _ _ E Flow)as ->.
+exact(YbRG 200 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+exact(YbRG 192 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+exact(YbRH en s z ev rec Ms Fund Cells Reservoir At E).
- intros p f args H Here;apply orb_true_iff in H as[Helper|Reader].
+exact(Calls p f args Helper Here).
+apply bool_decide_spec in Reader;subst f;intros s b ls rt r z At Fund(vs&_&L&_)E Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in*.
exact(YAY st z ev rec YYi(YdJ _(@Yh3 F) (Yh guestFn_frame_state_gas_used)eq_refl st z r C E) (YAY s st ev rec YYi eq_refl Fund)). }
apply YbNQ;exact(Plan en _ t(reached_root _ _) (proj1(YbNQ en ev rec)Root)Run Logic.I).
Qed.
Lemma YbqV {F}(u s:state 64 F)ev rec:mapped u ->Yre u ev rec ->w2n rec+104<=w2n ev ->Yer ev -> (forall en,reached preparation u Ya4 en ->Yx en=Yx u ->YbRF en ev rec/\ YbqT en ev rec) ->evaluate(preparation,u)=(None,s) ->Yre s ev rec.
Proof.
intros M Root Gap Cells Sites Run;pose proof(proj1 M)as Cu.
destruct(Qay.Yaz YA preparation u)as(j&W).
destruct(YDx u s j Cu Run W)as[(Eq&_)|(en&z&value&i&Ce&Mu&Call&Work&Mt&Cost&_&Edge)].
- exact(YbQK u s ev rec Eq Root).
- destruct(Sites en Edge Mu)as(Reservoir&Calls).
exact(YbQK z s ev rec Mt(YbqU en z ev rec value(path_mapped _ _ _ _ M Edge) (YbQK u en ev rec Mu Root)Gap Cells Reservoir Calls Call)).
Qed.
End QaEu.
Module Qrr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN Qax Qc8 Qa1 QkU ProtectedGlobal QcS QU Qam QaO QdS Qre Qak QT Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbqW {F}(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "scratch_ptr").
Lemma YbqX {F}(s t:state 64 F)rec ret:Ya s(strlit "rec")rec ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord rec) ->evaluate(YaXO,s)=(Some(panSem.Return ret),t) ->YbqW t.
Proof.
intros R G E;unfold YaXO,YaMZ in E.
unfold Ya in R.
do 4(let u:=fresh "u" in destruct(Yc4 _ _ _ _ _ _ E)as(u&Store&Tail);destruct(Ybr _ _ _ _ Store)as(L&Gl);rewrite<-L in R;rewrite<-Gl in G;clear E Store L Gl;rename Tail into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval _ _)as[v|]in E;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>apply(YaXQ _ _ _ st _ _ _ R)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _<-.
unfold YbqW;cbn[globals empty_locals set_locals set_var set_kvar set_global set_globals];rewrite !FLOOKUP_UPDATE;cbn;congruence.
Qed.
Definition YbqY(gs:fmap mlstring(panSem.v 64)):=exists rec,FLOOKUP gs(strlit "cur_cont")=Some(ValWord rec) /\YeK(w2n rec)gs.
Theorem YbqZ {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YbqW t/\ YbqY(globals t).
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&P&B& ->).
destruct(Ybd _ _ _ _ _ _ _ _ B)as(vs&pc&ls&sh&val&u&last&_&_&New&Tail& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&b&loc&shape&rv&a&final&Args&L&Alloc&Body& ->).
injection Args as<-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,YAx in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(YzG(n2w 104)alloc_entry _ _ Cu eq_refl Alloc)as(old&fp&_&Fp&Below&_& -> &_&Gl).
set(rec:=Yp9(n2w 104)old)in*.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ entry final _ Body)as(vv&pp&ll&ss&value&cleared&_&Lookup&Zero&Finish).
pose proof(Yal _ _ _ _ _ _ _ _ _(Ca:code entry=Yi)Y0m Lookup)as ->.
pose proof(YbSd(set_locals ll(dec_clock entry))cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:YbqW final)by exact(YbqX mid final rec ret R Ps Finish).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)Ca).
assert(Kept:forall k,k=strlit "scratch_ptr" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals final)k=FLOOKUP(globals mid)k).
{ intros k[->| ->];refine(globals_check_sound _ _(Yuj _ 0)YaXO _ mid final _ Cm Finish);vm_compute;reflexivity. }
split;[exact Cursor|];exists rec;split;[rewrite Cursor,(Kept _(or_introl eq_refl));exact Ps|].
change(YeK(w2n rec)(globals final));exists fp,rec;rewrite(Kept _(or_intror eq_refl)),(Kept _(or_introl eq_refl));split.
- change(FLOOKUP(globals cleared)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite G;change(FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gl,FLOOKUP_UPDATE;exact Fp.
- split;[exact Ps|lia].
Qed.
End Qrr.
Module QaEv.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QJ QbW Qdg QaH Qow QcT.
Definition Ybqa p:=match Yb5z p with Some child_pair=>true|_=>false end.
Definition Ybqb:=match Yle with|Seq(If _ yes _)_=>yes|_=>Skip end.
Definition Ybqc:=match Yle with Seq test _=>test|_=>Skip end.
Definition Ybqd:=YjT Ybqa.
Definition Ybqe:=YjT Ybqd.
Definition Ybqf:=YjT Ybqe.
Definition Ybqg:=YjT Ybqf.
Definition Ybqh:=YjT Ybqg.
Definition Ybqi:=YjT Ybqh.
Definition Ybqj:=YjT Ybqi.
Definition Ybqk:=YjT Ybqj.
Example checked_child_restore_parents:Yq5 Ybqa Ybqb/\ Yq5 Ybqd Ybqc/\ Yq5 Ybqe Yle/\ Yq5 Ybqf YLZ/\ Yq5 Ybqg YbAa/\ Yq5 Ybqh YbAb/\ Yq5 Ybqi YbAc/\ Yq5 Ybqj preparation/\ Yq5 Ybqk after_open_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaEv.
Module QR5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaC Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qak QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QC3 QHu QaZ Qsg.
Local Opaque create_branch YDO Yt7 evaluate Yi.
Lemma YB6 {F} key f args(s t:state 64 F):evaluate(Call(Some(Some(Local,key),None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem Ybql {F} (s t:state 64 F)out frame:code s=Yi ->Ya s(strlit "out")out ->evaluate(create_branch,s)=(None,t) ->Ya t(strlit "frame")frame ->exists entry mid,reached create_branch s(Yh guestFn_process_create_message)entry/\ evaluate(Yh guestFn_process_create_message,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya t(strlit "out")out/\memory t=memory mid.
Proof.
intros C O E Fm;rewrite creation_shape in E;pose proof E as Orig.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&b&ls&rt&v&z&u&Args&Look&Body&Tail& ->).
set(after:=set_var(strlit "dep")v(set_locals(locals s)z))in*.
assert(Entry:QJ.entry_call s(strlit "account_deployable")YFz b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|intro Z;rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look,Z in Orig;discriminate]]. }
assert(Shapes:shape_of v=One/\shape_of v=rt).
{ rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look in Orig;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Body in Orig;destruct(_&&_)%bool eqn:V;[|discriminate];apply Bool.andb_true_iff in V as(A&B);apply bool_decide_spec in A,B;auto. }
destruct(Ya5 _ _ _ _ Tail)as(a&Cond&Call).
assert(Eq:a=after).
{ rewrite evaluate_eqn in Cond;cbn[evaluate_body]in Cond;destruct(eval after YDO)as[[[w]| |]|];try discriminate Cond.
destruct(negb(bool_decide(w=n2w 0)));[exfalso;exact(Y7w Yt7 eq_refl _ _ Cond)|].
rewrite evaluate_eqn in Cond;injection Cond;auto. }
subst a;destruct(YqI _ _ _ _ _ Call)as(vals&p&binds&sh&ret&m&A&L&Run& ->).
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Ca D L)as ->.
unfold Ya,YcX in Fm;cbn[set_locals locals]in Fm;rewrite FLOOKUP_pan_res_var_thm in Fm;cbn[set_var set_locals locals]in Fm;rewrite FLOOKUP_UPDATE in Fm;injection Fm as ->.
exists(set_locals binds(dec_clock after)),m;split.
- rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Body|exact(proj1 Shapes)|exact(proj2 Shapes)]]|apply seq_right_run;exact Cond]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(YB6 _ _ _ _ _ Call).
- split;[exact Run|split;[|reflexivity]]. apply YcJ;[discriminate|].
unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
Qed.
End QR5.
Module QaEw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qk8 Qak QbB QyQ QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Theorem Ybqm {F} (s t:state 64 F)rv:code s=Yi ->eval s YOi=Some(ValWord(n2w 0)) ->evaluate(Yd9,s)=(Some(panSem.Return rv),t) ->exists entry mid out frame,Ya s(strlit "out")out/\reached Yd9 s Ycq entry/\ evaluate(Ycq,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ forall scratch saved,Yl mid frame 208=panSem.Word scratch ->Yl mid frame 224=panSem.Word saved -> (forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->Y0K scratch saved ->YbSF t out scratch rv.
Proof.
intros C Guard E;rewrite(proj2 Ysu)in E.
set(sel:=If YOi create_branch YMs).
assert(Route:evaluate(sel,s)=evaluate(YMs,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YMs,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcL.YiM YMs eq_refl _ _ _ Call). }
destruct(YqI _ _ _ _ _ Call)as(vs&p&ls&rt&ret&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycq,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YMs in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in*;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in*.
destruct(YbDS post t rv E)as(out&frame&Out&Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached Yd9 s Ycq entry).
{ rewrite(proj2 Ysu);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycq ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
intros scratch saved S A Sep Align Safe.
exact(YbSI post t out frame scratch saved rv(eq_trans(evaluate_code_invariant _ _ _ _ Exec)C)Out Frame S A Sep Align Safe E).
Qed.
End QaEw.
