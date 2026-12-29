From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0001 ProofBatch0002.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src.list Require extra.

Module QbK.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qav Qiw.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YaD3 {F} p:=forall(s t:state 64 F)r,mapped s ->Y8 s ->
evaluate(p,s)=(r,t) ->successful r ->Y8 t.
Definition YaD4 {F} f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->
forall(s t:state 64 F)v,mapped s ->Y8 s ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->Y8 t.
Definition YN3 {F} allow:=forall f,allow f=true -> @YaD4 F f.
Import finite_map.
Import string.

Definition YaD5(k:varkind) (key:varname) :=
match k with Local=>true|Global=>bool_decide
(key<>strlit "heap_ptr" /\ key<>strlit "frame_mem_ptr" /\ key<>strlit "scratch_ptr")end.

Lemma YaD6 {F} k key v(s:state 64 F) :
YaD5 k key=true ->Y8 s ->Y8(set_kvar k key v s).
Proof.
destruct k;[intros _ A;exact A|].
intros H(hp&fp&sp& (Hp&Fp&Sp) &O);apply bool_decide_spec in H.
exists hp,fp,sp;split;[|exact O];unfold YaL;
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;
repeat split;repeat destruct(decide _);intuition congruence.
Qed.

Definition inert_primitive(p:prog 64) :=match p with Assign k key _|ShMemLoad _ k key _=>YaD5 k key
|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue|panLang.ExtCall _ _ _ _ _=>true|_=>false end.
Fixpoint arena_check(allow:mlstring->bool) (p:prog 64) :=match p with
|Seq a b|If _ a b=>arena_check allow a&&arena_check allow b
|Dec _ _ _ b|While _ b=>arena_check allow b
|DecCall _ _ f _ b=>allow f&&arena_check allow b
|panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f
|panLang.Call(Some(Some(k,key),None))f _=>allow f&&YaD5 k key
|_=>inert_primitive p end.
Lemma YaD7 {F} p:inert_primitive p=true -> @YaD3 F p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
unfold sh_mem_load in E;
repeat first[solve[injection E as<- <-;exact A]|
solve[injection E as<- <-;exact(YaD6 _ _ _ s H A)]|
match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.

Lemma YaD8 {F} g b: @YaD3 F b -> @YaD3 F(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(bool_decide _);[injection E as<- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as<- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok||exact I];try solve[injection E as<- <-;contradiction].
all:exact(IH(clock u)ltac:(lia)u eq_refl t r(YQ _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.

Lemma YvZ {F} allow: @YN3 F allow ->forall p,arena_check allow p=true -> @YaD3 F p.
Proof.
intros Env p;induction p;cbn[arena_check];try apply YaD7;try apply IHp;try(intros Check;apply YaD8,IHp,Check).
all:intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as<- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YQ _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[inert_primitive]in Check;try discriminate Check.
all:try apply Bool.andb_true_iff in Check as[Check Safe].
all:destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|exact(YaD6 _ _ _(set_locals(locals st)u)Safe Post)].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YQ _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.

Import finite_map.
Import string.
Definition Yqa(allow:mlstring->bool)f:=
match FLOOKUP Yi f with
|Some(_,(p,_))=>if arena_check allow p then fun name=>if decide(name=f)then true else allow name else allow
|None=>allow end.
Lemma YaD9 {F} allow f: @YN3 F allow -> @YN3 F(Yqa allow f).
Proof.
intros Env;unfold Yqa;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(arena_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(YvZ allow Env body Check st t _ M A Run I)end.
Qed.
Lemma Yoz {A B:Type} (step:A->B->A) (P:A->Prop) (keep:forall a b,P a ->P(step a b))xs:
forall a,P a ->P(fold_left step xs a).
Proof. induction xs as[|x xs IH];intros a H;[exact H|exact(IH(step a x) (keep a x H))]. Qed.
Definition YaDA {F} :=Yoz Yqa(@YN3 F) (@YaD9 F).
End QbK.

Module Qt3.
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

Definition Y35:=Yh guestFn_sha256.
Definition YVf:=Seq(discard "sha256_block" [Var Global(strlit "sha_st");YFh])
(Assign Local(strlit "i") (increment(strlit "i") (n2w 64))).
Definition YaDB {F} (s:state 64 F) :=
match eval s YFh with Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Local Opaque Yi evaluate.
Lemma YaDC {F} (s t:state 64 F) :mapped s ->evaluate(YVf,s)=(None,t) ->
YaDB t<YaDB s.
Proof.
intros M E;pose proof E as Run;unfold YVf in E;destruct(Ya4 _ _ _ _ E)as(u&C&S).
destruct(YxT _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(Var Global(strlit "sha_st"))),(eval s YFh)as[actual|]eqn:ptr;try discriminate args.
cbn[YFh local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(Ya5w s "p" base idx B I)as A.
pose proof(YaD2 s u _ YFh _ M A C)as Valid.
pose proof(YoX(strlit "p")YVf 0 eq_refl s base B)as K.
pose proof(YoX(strlit "i")YVf 64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold YaDB,YFh;rewrite A,(Ya5w _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn[ValWord];unfold YIa in Valid;unfold word_add at 1;rewrite w2n_n2w;
change(w2n(n2w 64:word 64))with 64;rewrite N.mod_small;
change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.

Definition YaDD:=fold_left Ya7O(map strlit
["sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish"])Ya6t.
Lemma YaDE {F}: @YLT F YaDD.
Proof. exact(Yoz Ya7O(@YLT F) (@Ya7P F)_ _(@Ya6u F)). Qed.
Lemma YaDF {F} : @YsN F YVf 1.
Proof. apply(Ya7N YaDD YaDE);vm_compute;reflexivity. Qed.

Definition YaDG:=2*(1+heapEnd).
Lemma YaDH {F} g: @YsN F(While g YVf)YaDG.
Proof.
intros s r t M E Ok.
set(inv:=fun(st:state 64 F)n=>mapped st/\ n=1+YaDB st).
assert(Bound:clock s<=2*(1+YaDB s)+clock t).
{ eapply(Ya5U g YVf inv 2);[|split;auto|exact E|exact Ok].
intros st n v ret u[T ->]guard nz pos Run Good;split.
- pose proof(YaDF(dec_clock st)_ _ T Run Good)as Price;cbn[dec_clock clock set_clock]in Price;lia.
- destruct ret as[exit|];[destruct exit|];try lia.
+exfalso;exact(Ya3x YVf eq_refl _ _ Run).
+exists(1+YaDB u);split;[|split;[exact(YQ _ _ _ _ Run T)|reflexivity]].
pose proof(YaDC(dec_clock st)u T Run)as Smaller;change(YaDB(dec_clock st))with(YaDB st)in Smaller;lia. }
assert(Cap:YaDB s<=heapEnd)by
(unfold YaDB;destruct(eval s YFh)as[[[w]| | ]|];lia).
unfold YaDG;lia.
Qed.

Definition YaDI:=18446744181174958418.
Theorem YaDJ {F} : @Y4e F(strlit "sha256")YaDI.
Proof.
apply(Ya4e _[(strlit "p",One);(strlit "len",One);(strlit "out",One)]Y35 One);
[vm_compute;reflexivity|].
assert(weaken:forall p n m,@YsN F p n ->n<=m -> @YsN F p m)
by(intros p n m P L s r t M E G;pose proof(P s r t M E G);lia).
eapply weaken;[|shelve].
unfold Y35,Yh;cbn[guestFn_sha256 body].
Ltac sha_quote:=match goal with|- @YsN _ ?p _=>
let q:=eval vm_compute in(nested_quote YaDD p)in
lazymatch q with Some ?k=>exact(Ya7N YaDD YaDE p k ltac:(vm_compute;reflexivity))end end.
apply Ya4c;[sha_quote|];apply Ya4d,Ya4c;[apply YaDH|sha_quote].
Unshelve. apply N.le_refl.
Qed.
End Qt3.

Module QaE.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qat Qa4.
Open Scope N_scope.

Import option.
Import extra.
Section Run.
Context {F:Type}.
Variable charge:prog 64 ->N.
Definition subrun:=prog 64 ->state 64 F ->option N.

 
Definition Yih(lower:subrun) (s:state 64 F)name args
(after_call:shape ->option(result 64) ->state 64 F ->option N) :=
match OPT_MMAP(eval s)args with
|Some vs=>match lookup_code(code s)name vs with
|Some(body,(ls,sh)) =>
if clock s=? 0 then Some 0 else
let entry:=set_locals ls(dec_clock s)in
let '(r,t) :=evaluate(body,entry)in
Yp7(lower body entry) (after_call sh r t)
|None=>Some 0 end
|None=>Some 0 end.

Fixpoint work_layer(lower:subrun) (p:prog 64) (s:state 64 F) {struct p} :option N:=
YjB(charge p) (
match p with
|Dec x sh e b=>match eval s e with
|Some v=>if bool_decide(sh=shape_of v)then work_layer lower b(set_locals(locals s|+ (x,v))s)else Some 0
|None=>Some 0 end
|Seq l r=>match evaluate(l,s)with
| (None,t) =>Yp7(work_layer lower l s) (work_layer lower r t)
|_=>work_layer lower l s end
|If e l r=>match eval s e with
|Some(Val(Word w)) =>if negb(bool_decide(w=n2w 0))then work_layer lower l s else work_layer lower r s
|_=>Some 0 end
|While e b=>if Yao e s then
let t:=dec_clock s in let '(r,u) :=evaluate(b,t)in
Yp7(work_layer lower b t) (if Yli r then lower p u else Some 0)
else Some 0
|Call kind name args=>Yih lower s name args(fun _ r t=>
match r,kind with
|Some(Exception eid exn),Some(_,Some(tag,(v,h))) =>
if bool_decide(eid=tag)then match FLOOKUP(eshapes s)eid with
|Some sh=>if bool_decide(shape_of exn=sh) &&is_valid_value s Local v exn
then lower h(set_var v exn(set_locals(locals s)t))else Some 0
|None=>Some 0 end else Some 0
|_,_=>Some 0 end)
|DecCall v sh name args q=>Yih lower s name args(fun ret r t=>
match r with
|Some(panSem.Return val) =>if bool_decide(shape_of val=sh) &&bool_decide(shape_of val=ret)
then lower q(set_var v val(set_locals(locals s)t))else Some 0
|_=>Some 0 end)
|_=>Some 0 end).

Fixpoint YbL(depth:nat) :subrun:=
match depth with
|O=>work_layer(fun _ _=>None)
|Datatypes.S n=>work_layer(YbL n)
end.
Definition source_work p(s:state 64 F) :=YbL(N.to_nat(clock s))p s.
Definition priced(x:option N) :=exists n,x=Some n.
Lemma YaDK n x:priced x ->priced(YjB n x).
Proof. intros[k ->];eexists;reflexivity. Qed.
Lemma YaDL x y:priced x ->priced y ->priced(Yp7 x y).
Proof. intros[k ->] [j ->];eexists;reflexivity. Qed.

Lemma YaDM lower s name args after_call cap:
clock s<=cap ->
(forall p t,clock t<cap ->priced(lower p t)) ->
(forall sh r t,clock t<cap ->priced(after_call sh r t)) ->
priced(Yih lower s name args after_call).
Proof.
intros cap_ok sub k. unfold Yih.
destruct(OPT_MMAP _ _)as[vs|]; [|eexists;reflexivity].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]; [|eexists;reflexivity].
destruct(clock s=? 0)eqn:C; [eexists;reflexivity|].
apply N.eqb_neq in C. set(entry:=set_locals ls(dec_clock s)).
assert(less:clock entry<cap)by(change(clock s-1<cap);lia).
destruct(evaluate(p,entry))as[r t]eqn:E. apply YaDL; [apply sub,less|].
apply k. pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.

Lemma YaDN cap lower:
(forall p t,clock t<cap ->priced(lower p t)) ->
forall p st,clock st<=cap ->priced(work_layer lower p st).
Proof.
intros rec p. induction p;intros st lim;cbn[work_layer];apply YaDK;
try solve[eexists;reflexivity].
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(eexists;reflexivity).
apply IHp,lim.
- destruct(evaluate(p1,st))as[[r|]t]eqn:E; [apply IHp1,lim|].
apply YaDL; [apply IHp1,lim|apply IHp2]. pose proof(evaluate_clock _ _ _ _ E);lia.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(eexists;reflexivity).
destruct(negb _);auto.
- destruct(Yao e st)eqn:G; [|eexists;reflexivity].
unfold Yao in G. destruct(eval st e)as[[[w]|fs|name fs]|];try discriminate.
apply Bool.andb_true_iff in G as[_ C]. apply Bool.negb_true_iff,N.eqb_neq in C.
destruct(evaluate(p,dec_clock st))as[r t]eqn:E. apply YaDL.
+apply IHp. change(clock st-1<=cap);lia.
+destruct(Yli r); [apply rec|eexists;reflexivity].
pose proof(evaluate_clock _ _ _ _ E)as L. change(clock t<=clock st-1)in L;lia.
- apply(YaDM _ _ _ _ _ cap);auto.
intros sh r t small. destruct r as[[]|];try(destruct o as[[rt[[tag[var h]]|]]|]);try(eexists;reflexivity).
repeat match goal with|- context[if ?b then _ else _] =>destruct b end;
repeat match goal with|- context[FLOOKUP ?m ?k] =>destruct(FLOOKUP m k)end;
repeat match goal with|- context[if ?b then _ else _] =>destruct b end;
first[eexists;reflexivity|apply rec,small].
- apply(YaDM _ _ _ _ _ cap);auto.
intros sh r t small. destruct r as[[]|];try(eexists;reflexivity).
destruct(andb _ _); [apply rec,small|eexists;reflexivity].
Qed.

Theorem YaDO depth p s:
(N.to_nat(clock s)<=depth)%nat ->priced(YbL depth p s).
Proof.
revert p s. induction depth as[|depth IH];intros p s enough;cbn[YbL].
- apply(YaDN 0); [intros;lia|lia].
- apply(YaDN(N.of_nat(S depth))); [intros;apply IH;lia|lia].
Qed.
Theorem YaN p s:exists k,source_work p s=Some k.
Proof. apply YaDO;lia. Qed.

Lemma YaDP lower p s k:
block_run charge p s=Some k ->work_layer lower p s=Some k.
Proof.
revert s k. induction p;intros st k H;cbn[block_run work_layer]in*;
try discriminate;try exact H.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try exact H.
destruct(block_run charge p _)eqn:B; [rewrite(IHp _ _ B);exact H|discriminate].
- destruct(evaluate(p1,st))as[[r|]t];
destruct(block_run charge p1 st)eqn:A;try discriminate;rewrite(IHp1 _ _ A);try exact H.
destruct(block_run charge p2 t)eqn:B; [rewrite(IHp2 _ _ B);exact H|discriminate].
- destruct(eval st e)as[[[w]|fs|name fs]|];try exact H. destruct(negb _);
match type of H with context[block_run charge ?q ?t] =>
destruct(block_run charge q t)eqn:B; [|discriminate];
match goal with IH:forall _ _,block_run charge q _=_ ->_|- _=>
rewrite(IH _ _ B);exact H end end.
Qed.

Theorem YaDQ p s k:
block_run charge p s=Some k ->source_work p s=Some k.
Proof. unfold source_work;destruct(N.to_nat(clock s));apply YaDP. Qed.

Theorem YaDR g b s k:loop_work charge g b s k ->
forall depth, (N.to_nat(clock s)<=depth)%nat ->YbL depth(While g b)s=Some k.
Proof.
intro W. induction W;intros depth enough.
- destruct depth;cbn[YbL work_layer];rewrite H;unfold YjB;cbn[option_map];now rewrite N.add_0_r.
- destruct depth;cbn[YbL work_layer];rewrite H,H0,H2;
rewrite(YaDP _ _ _ _ H1);unfold Yp7,YjB;cbn;now rewrite N.add_0_r.
- assert(less:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ H0)as L. change(clock t<=clock s-1)in L.
unfold Yao in H. destruct(eval s g)as[[[w]|fs|name fs]|];try discriminate.
apply Bool.andb_true_iff in H as[_ C]. apply Bool.negb_true_iff,N.eqb_neq in C;lia. }
destruct depth as[|d]; [lia|]. cbn[YbL work_layer];rewrite H,H0,H2.
rewrite(YaDP _ _ _ _ H1), (IHW d ltac:(lia)).
unfold Yp7,YjB;cbn;f_equal;lia.
Qed.

Theorem YaDS g b s k:loop_work charge g b s k ->
source_work(While g b)s=Some k.
Proof. intros W;apply YaDR; [exact W|lia]. Qed.
End Run.
End QaE.

Module Qc7.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qat Qa4.
Open Scope N_scope.

Import option.
Import extra.
Import QaE.
Section Equations.
Context {F:Type}.
Variable charge:prog 64 ->N.
Definition extends(x y:option N) :=forall n,x=Some n ->y=Some n.
Lemma YaDT x:extends x x.
Proof. firstorder. Qed.
Lemma YaDU a x y:extends x y ->extends(YjB a x) (YjB a y).
Proof. intros R n H;destruct x; [rewrite(R _ eq_refl);exact H|discriminate]. Qed.
Lemma YaDV x y u v:extends x u ->extends y v ->extends(Yp7 x y) (Yp7 u v).
Proof. intros L R n H;destruct x,y;try discriminate;rewrite(L _ eq_refl),(R _ eq_refl);exact H. Qed.

Lemma YaDW(a b: @subrun F)s name args k h:
(forall p t,extends(a p t) (b p t)) ->
(forall sh r t,extends(k sh r t) (h sh r t)) ->
extends(Yih a s name args k) (Yih b s name args h).
Proof.
intros A K. unfold Yih. destruct(OPT_MMAP _ _); [|apply YaDT].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]; [|apply YaDT].
destruct(clock s=? 0); [apply YaDT|]. destruct(evaluate _)as[r t].
now apply YaDV.
Qed.
Lemma YaDX(a b: @subrun F) :
(forall p t,extends(a p t) (b p t)) ->
forall p t,extends(work_layer charge a p t) (work_layer charge b p t).
Proof.
intros rec p. induction p;intro st;cbn[work_layer];apply YaDU;try apply YaDT.
- destruct(eval st e); [destruct(bool_decide _)|];auto using YaDT.
- destruct(evaluate(p1,st))as[[r|]t];auto using YaDV.
- destruct(eval st e)as[[[w]|fs|name fs]|];try apply YaDT.
destruct(negb _);auto.
- destruct(Yao e st); [|apply YaDT]. destruct(evaluate _)as[r t].
apply YaDV;auto. destruct(Yli r);auto using YaDT.
- apply YaDW;auto. intros sh r t. destruct r as[[]|];try(destruct o as[[rt[[tag[var h]]|]]|]);try apply YaDT.
repeat match goal with|- context[if ?b then _ else _] =>destruct b end;
repeat match goal with|- context[FLOOKUP ?m ?k] =>destruct(FLOOKUP m k)end;
repeat match goal with|- context[if ?b then _ else _] =>destruct b end;auto using YaDT.
- apply YaDW;auto. intros sh r t. destruct r as[[]|];try apply YaDT.
destruct(andb _ _);auto using YaDT.
Qed.

Lemma YaDY d:forall p(s:state 64 F),
extends(YbL charge d p s) (YbL charge(S d)p s).
Proof.
induction d;intros;apply YaDX; [intros q t n H;discriminate|exact IHd].
Qed.

Lemma YaDZ d e: (d<=e)%nat ->forall p(s:state 64 F),
extends(YbL charge d p s) (YbL charge e p s).
Proof.
intro L. induction L;intros p s; [apply YaDT|].
intros k H. apply YaDY,IHL,H.
Qed.

Lemma YaDa d p(s:state 64 F) :
extends(YbL charge d p s) (source_work charge p s).
Proof.
unfold source_work. destruct(Nat.le_ge_cases d(N.to_nat(clock s)))as[L|L].
- apply YaDZ,L.
- destruct(YaN charge p s)as[k K]. unfold source_work in K.
intros j J. pose proof(YaDZ _ _ L p s k K);congruence.
Qed.

Theorem Ybb p(s:state 64 F) :
source_work charge p s=work_layer charge(source_work charge)p s.
Proof.
destruct(YaN charge p s)as[k K]. rewrite K.
symmetry. unfold source_work in K. destruct(N.to_nat(clock s))as[|d].
- eapply(YaDX(fun _ _=>None)); [intros q t n H;discriminate|exact K].
- eapply(YaDX(YbL charge d)); [apply YaDa|exact K].
Qed.
End Equations.
End Qc7.

Module Qa0q.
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

Import QaD Qg1 Qaj Qa02.

Definition YaDb name:=Op Add[local_arg name;local_arg "i"].
Definition YaDc {F} name(s:state 64 F) :=match eval s(YaDb name)with
|Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Definition YaDd {F} name p:=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->
(r=None \/r=Some panSem.Continue) ->exists v,eval s(LoadByte(YaDb name))=Some v.


Lemma YaDe {F} name p stride(s t:state 64 F)r:
@YaDd F name p ->counter_effect(strlit "i")p=Some stride ->
counter_effect(strlit name)p=Some 0 ->0<stride<=4 ->
mapped s ->evaluate(p,s)=(r,t) -> (r=None \/r=Some panSem.Continue) ->r=None/\ YaDc name t<YaDc name s.
Proof.
intros Start Inc Keep Small M Run Active.
destruct(Start s t r Run Active)as[v V].
unfold YaDb,local_arg in V;cbn[eval extra.OPT_MMAP]in V.
destruct(FLOOKUP(locals s) (strlit name))as[[[base]|xs|nm xs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|ys|nm' ys]|]eqn:I;try discriminate V.
pose proof(Ya5w s name base idx B I)as A.
assert(Valid:YIa(base+idx)%w).
{ destruct(Classical_Prop.classic(YIa(base+idx)%w))as[ok|bad];[exact ok|].
pose proof(Ya5n true s(YaDb name)_(proj2 M)A bad)as Fail.
cbn[Ya5m YaDb local_arg eval extra.OPT_MMAP]in Fail;rewrite B,I in Fail;congruence. }
pose proof(YoX _ _ _ Keep s base B)as K.
pose proof(YoX _ _ _ Inc s idx I)as J.
rewrite Run in K,J;destruct Active as[->| ->];[split;[reflexivity|]|contradiction].
rewrite(proj1 WORD_ADD_0)in K.
unfold YaDc,YaDb;rewrite A,(Ya5w _ _ _ _ K J),WORD_ADD_ASSOC;cbn[ValWord].
unfold YIa in Valid;change heapEnd with 33806089704 in*.
assert(Stride:w2n(n2w stride:word 64)=stride)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(stride<18446744073709551616);lia]).
unfold word_add at 1;rewrite w2n_n2w,Stride,N.mod_small;[lia|change(w2n(base+idx)%w+stride<18446744073709551616);lia].
Qed.

Lemma YaDf {F} name g p stride: @YaDd F name p ->
counter_effect(strlit "i")p=Some stride ->counter_effect(strlit name)p=Some 0 ->
0<stride<=4 ->source_cost p=Some 0 ->
@YsN F(While g p) (1+heapEnd).
Proof.
intros Head Inc Keep Small Cost s r t M E Ok.
set(inv:=fun(st:state 64 F)n=>mapped st/\ n=1+YaDc name st).
assert(Bound:clock s<=1*(1+YaDc name s)+clock t).
{ eapply(Ya5U g p inv 1);[|split;auto|exact E|exact Ok].
intros st n v ret u[T ->]guard nz pos Run Good;split.
- pose proof(YDQ p 0 Cost(dec_clock st))as Price;rewrite Run in Price;cbn[snd dec_clock clock set_clock]in Price;lia.
- destruct ret as[exit|];[destruct exit|];try lia.
+destruct(YaDe name _ _(dec_clock st)u _ Head Inc Keep Small T Run(or_intror eq_refl))as[FalseEq _];discriminate FalseEq.
+exists(1+YaDc name u);split;[|split;[exact(YQ _ _ _ _ Run T)|reflexivity]].
pose proof(YaDe name _ _(dec_clock st)u _ Head Inc Keep Small T Run(or_introl eq_refl))as[_ Less];
change(YaDc name(dec_clock st))with(YaDc name st)in Less;lia. }
assert(YaDc name s<=heapEnd)by(unfold YaDc;destruct(eval s(YaDb name))as[[[w]| | ]|];lia);lia.
Qed.

Definition YaDg:= (1+heapEnd)+((1+heapEnd)+0).
End Qa0q.

Module QoZ.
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

Import QaD Qg1 Qaj Qa02.

Import Qa0q.
Definition YaDh:=Yh guestFn_nibble_list_to_compact.
Definition YaDi:=match YaDh with
|Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>panLang.Skip end.
Lemma YaDj {F} : @YaDd F "nibs" YaDi.
Proof.
intros s t r E Active;destruct(eval s(LoadByte(YaDb "nibs")))as[v|]eqn:V;[eauto|].
unfold YaDi,YaDh,Yh in E;cbn[guestFn_nibble_list_to_compact body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
rewrite(evaluate_eqn(StoreByte _ _))in E;cbn[evaluate_body]in E.
pose proof(YaD0 s ast.Lsl _(Const(n2w 4))V)as ShiftFail.
match type of E with context[eval s(Op Or ?args)] =>
assert(No:eval s(Op Or args)=None)by(eapply Ya5o;[left;reflexivity|exact ShiftFail]);rewrite No in E end.
match type of E with context[eval s ?dst]=>destruct(eval s dst)as[[[w]| | ]|]end;
destruct Active as[->| ->];discriminate E.
Qed.
Definition YaDk:=0+((1+heapEnd)+0).
Theorem YaDl {F} : @Y4e F(strlit "nibble_list_to_compact")YaDk.
Proof.
apply(Ya4e _[(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)]YaDh One);
[vm_compute;reflexivity|].
unfold YaDh,Yh;cbn[guestFn_nibble_list_to_compact body].
apply Ya4d,Ya4d,Ya4c;[apply Ya4P,Ya4l,Ya2v;reflexivity|].
apply Ya4d,Ya4c;[apply(YaDf "nibs" _ _ 2);[exact YaDj|..];vm_compute;repeat split;discriminate||reflexivity|].
apply Ya4P,Ya4l,Ya2v;reflexivity.
Qed.
End QoZ.

Module Qa0r.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Open Scope N_scope.
Import panLang.
Import Qc2 Qzn QfG QpB.
Fixpoint quote_with_loops m(cost:exp 64->prog 64->N) (p:prog 64) :=
match p with
|While g b=>Some(cost g b)
|Dec _ _ _ b=>quote_with_loops m cost b
|Seq a b=>YAz N.add(quote_with_loops m cost a) (quote_with_loops m cost b)
|If _ a b=>YAz N.max(quote_with_loops m cost a) (quote_with_loops m cost b)
|DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>
YAz(fun c n=>1+c+n) (FLOOKUP m f) (quote_with_loops m cost b)
|_=>summarize m p end.
Fixpoint loop_certificates {F} (cost:exp 64->prog 64->N) (p:prog 64) :Prop:=
match p with
|While g b=>@YsN F p(cost g b)
|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>@loop_certificates F cost b
|Seq a b|If _ a b=>@loop_certificates F cost a/\ @loop_certificates F cost b
|_=>True end.
Local Opaque summarize.
Lemma YaDm {F} m(Env:@YLT F m)cost p n:
@loop_certificates F cost p ->quote_with_loops m cost p=Some n -> @YsN F p n.
Proof.
revert p n;fix IH 1;intros p n H Q;destruct p;try exact(Ya4r m Env _ _ Q).
all:cbn[quote_with_loops loop_certificates]in H,Q.
- apply Ya4d,IH;assumption.
- destruct(quote_with_loops m cost p1)eqn:A,(quote_with_loops m cost p2)eqn:B;try discriminate Q.
injection Q as<-;apply Ya4c;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- destruct(quote_with_loops m cost p1)eqn:A,(quote_with_loops m cost p2)eqn:B;try discriminate Q.
injection Q as<-;apply Ya4q;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- injection Q as<-;exact H.
- destruct o as[[dst[[tag[slot tail]]|]]|];try exact(Ya4r m Env _ _ Q).
destruct(FLOOKUP m m0)eqn:A,(quote_with_loops m cost tail)eqn:B;try discriminate Q.
injection Q as<-;apply Ya4h;[exact(Env _ _ A)|].
apply IH;assumption.
- match type of Q with context[FLOOKUP m ?f]=>destruct(FLOOKUP m f)eqn:A end;destruct(quote_with_loops m cost p)eqn:B;try discriminate Q.
injection Q as<-;apply Ya4f;[exact(Env _ _ A)|apply IH;assumption].
Qed.
End Qa0r.

Module Qj9.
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

Import QaD Qg1 Qaj Qa02.

Import Qa0I Qdl QdY.
Definition YaDn:=Cmp Less(local_arg "i") (Const(n2w 16)) :exp 64.
Definition YaDo:=Cmp Equal(local_arg "found") (Const(n2w 0)) :exp 64.
Definition YaDp(x:exp 64) :=Cmp NotEqual(Const(n2w 0))x.
Definition YaDq:=Op And[YaDp YaDn;YaDp YaDo].

Lemma YaDr {F} (s:state 64 F)v:
eval s YaDq=Some(ValWord v) ->v<>n2w 0 ->
exists idx,Ya s(strlit "i")idx/\ Ye5 idx<Y6a(Const(n2w 16)).
Proof.
intros E NZ;unfold YaDq,YaDp in E.
remember(eval s YaDn)as l eqn:L;remember(eval s YaDo)as f eqn:Found.
cbn[eval extra.OPT_MMAP]in E.
fold(eval s YaDn) (eval s YaDo)in E.
rewrite<-L,<-Found in E.
destruct l as[[[w]| | ]|],f as[[[fval]| | ]|];try discriminate E.
apply(Ya0S s(strlit "i") (Const(n2w 16))w);[exact(eq_sym L)|].
intro Z;subst w;cbn[word_cmp ValWord]in E;change(bool_decide((n2w 0:word 64)=n2w 0))with true in E;destruct(bool_decide((n2w 0:word 64)=fval))in E;injection E as<-;apply NZ;reflexivity.
Qed.

Definition Ykp:=match first_loop(Yh guestFn__node_rlp_fill)with
|Some(_,b)=>b|None=>panLang.Skip end.
Definition child_step:=match first_loop Ykp with Some(_,b)=>b|None=>panLang.Skip end.


Definition YaDs:=Ya7O FEMPTY(strlit "_node_needs_rlp").
Lemma YaDt {F} : @YsN F child_step 1.
Proof.
apply(Ya7N YaDs);[apply Ya7P;intros f n L;discriminate L|vm_compute;reflexivity].
Qed.
Definition YaDu:=2*Y6a(Const(n2w 16)).
Theorem YaDv {F} : @YsN F(While YaDq child_step)YaDu.
Proof.
apply(Ya7J Ye5(strlit "i")YaDq child_step(Y6a(Const(n2w 16)))1).
- intros w L;apply(YQ7 w 1(Y6a(Const(n2w 16)))L);vm_compute;discriminate||reflexivity.
- apply YaDr.
- reflexivity.
- exact YaDt.
Qed.
End Qj9.

Module Qk9.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import QtC QpB Qqb QbK.
Open Scope N_scope.
Import QfG Qa0q.
Import Ast.
Import panLang.
Import QoZ Qeg QT.
Definition walk_helpers:=map strlit["trap_with";"alloc";"node_new_leaf";"mpt_fail";
"node_invalidate";"memeq";"min";"common_prefix_length";
"memzero";"node_new_branch";"_create_branch_from_two_leaves";"node_new_ext";
"_insert_into_leaf";"_split_extension";"scratch_alloc";"memcpy";
"nibbles_concat";"_collapse_branch";"_delete_ext_finish";"scratch_mark";
"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";"rlp_bytes_encoded_len";
"rlp_value_encoded_len";"_node_rlp_begin";"_node_needs_rlp";"node_ref_len";
"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";
"rlp_encode_bytes";"keccak_f1600";"keccak_absorb_block";"keccak256";
"node_hash_cached";"node_write_ref";"_node_rlp_finish";"scratch_release"].
Definition YaDw:=fold_left Ya7O walk_helpers(Ya6t|+ (strlit "nibble_list_to_compact",YaDk)).
Lemma YaDx {F} : @YLT F YaDw.
Proof. apply(Yoz Ya7O(@YLT F) (@Ya7P F)),Ya4u;
[apply Ya6u|apply YaDl]. Qed.
Definition outer_step decl:=match first_loop(Yh decl)with Some(_,b)=>b|None=>panLang.Skip end.
Import Qa0r Qj9.
Fixpoint outer_loops(p:prog 64) :list(exp 64*prog 64) :=
match p with While g b=>[(g,b)]
|Seq a b|If _ a b=>outer_loops a++outer_loops b
|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>outer_loops b
|_=>[]end.
Definition YpY:=snd(nth 1(outer_loops(Yh guestFn__mpt_delete_node_body)) (Const(words.n2w 0),panLang.Skip)).
Definition YaDy(_:exp 64) (_:prog 64) :=YaDu.

Definition YaDz:=18446744113562779011.
Definition YaE0:=18446744073709551622.
Definition YaE1:=9223372116561230552.
Definition YaE2:=827980480837859644946425631978.
Lemma YaE3:
nested_quote YaDw(outer_step guestFn__mpt_insert_node)=Some YaDz/\
nested_quote YaDw(outer_step guestFn__mpt_delete_node_body)=Some YaE0/\
nested_quote YaDw YpY=Some YaE1/\
quote_with_loops YaDw YaDy Ykp=Some YaE2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YaDw.
Theorem YaE4 {F} :
@YsN F(outer_step guestFn__mpt_insert_node)YaDz/\
@YsN F(outer_step guestFn__mpt_delete_node_body)YaE0/\
@YsN F YpY YaE1/\
@YsN F Ykp YaE2.
Proof.
destruct YaE3 as(I&D&U&R);split;[exact(Ya7N YaDw YaDx _ _ I)|].
split;[exact(Ya7N YaDw YaDx _ _ D)|].
split;[exact(Ya7N YaDw YaDx _ _ U)|].
apply(YaDm YaDw YaDx YaDy Ykp _);[|exact R].
cbn[Ykp first_loop Yh guestFn__node_rlp_fill body loop_certificates YaDy];
repeat split;exact YaDv.
Qed.
End Qk9.

Module Qa0s.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import QtC QpB Qqb QbK.
Open Scope N_scope.
Import QfG Qa0q.
Definition YaE5:=Ya7O(Ya6t|+ (strlit "key_to_nibbles",YaDg)) (strlit "mpt_nibble_key").



Definition YaE6 del ins fill:=fold_left Ya7O
(map strlit["scratch_mark";"scratch_release";"_mpt_delete_node";"mpt_set";
"mpt_fail";"node_rlp";"node_hash";"mpt_root"])
(YaE5|+ (strlit "_mpt_delete_node_body",del) |+ (strlit "_mpt_insert_node",ins)
|+ (strlit "_node_rlp_fill",fill)).













Local Opaque YaE6.
End Qa0s.

Module Qh1.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import QtC QpB Qqb QbK.
Open Scope N_scope.
Import QfG Qa0q.
Import Ast.
Import panLang.
Import QoZ Qeg QT.
Import panSem panProps.
Import words.
Import Qa0r Qj9 Qk9 Qa0s QnN QQ.









 





Definition traversal_quote p n:=quote_with_loops YaDw(fun _ _=>n) (Yh p).

Import Qzn.
Definition Yx8 key:=Cmp asm.NotEqual(Var Local(strlit key)) (Const(n2w 0)):exp 64.
Definition YeY:=Yx8 "go".
Definition Ykk:=Yx8 "top".








Local Opaque YaDw.
End Qh1.

Module QbW.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qa4 Qat.
Open Scope N_scope.

 
Theorem Ynt {F} charge g body(inv:state 64 F ->N ->Prop)price
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
(forall k,source_work charge body(dec_clock s)=Some k ->k<=price) /\
match r with
|None|Some panSem.Continue=>exists m,m<n/\ inv u m
|_=>0<n end) :
forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as[bound next].
destruct(YaN charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);
destruct(YaN charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.

Import Qh1 QQ.
Definition Ycm {F} charge p budget:=
forall(s:state 64 F)r t k,mapped s ->
evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work charge p s=Some k ->k<=budget.
End QbW.

Module Qa0t.
Import Base Classical.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qa4 QU Qdl QdY Qc2 QtG Qa0I.
Open Scope N_scope.

Section Bound.
Context {F:Type}.
Variable I:state 64 F->Prop.
Hypothesis dec_inv:forall st,I st ->I(dec_clock st).
Hypothesis exec_inv:forall p st r u,I st ->evaluate(p,st)=(r,u) ->I u.
Variable charge:prog 64->N.
Lemma YaE7 project key guard body limit b
(next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,eval s guard=Some(ValWord v) ->v<>n2w 0 ->
exists w,Ya s key w/\ project w<limit)
(stride:nested_stride key body=Some 1)
(price:forall st k,I st ->source_work charge body st=Some k ->k<=b) :
forall s k,I s ->source_work charge(While guard body)s=Some k ->
k<=charge(While guard body)+(charge(While guard body)+b)*limit.
Proof.
set(remaining:=fun st:state 64 F=>limit-Yuv project st key).
assert(ranked:forall n s k,remaining s=n ->I s ->source_work charge(While guard body)s=Some k ->
k<=charge(While guard body)+(charge(While guard body)+b)*n).
{ induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros st k<- valid W. rewrite Ybb in W;cbn[work_layer]in W.
unfold Yao in W. destruct(eval st guard)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in W;[injection W as<-;lia|].
destruct(clock st=?0);cbn[negb]in W;[injection W as<-;lia|].
destruct(taken _ _ G ltac:(intro A;apply(proj2(bool_decide_spec _))in A;congruence))as(w&Word&Lt).
pose proof(YhS _ _ _ stride(dec_clock st)w Word)as delta.
destruct(evaluate(body,dec_clock st))as[r u]eqn:E;rewrite ?E in delta.
rewrite<-Ybb in W.
destruct(YaN charge body(dec_clock st))as[j J];rewrite J in W.
pose proof(price _ _(dec_inv st valid)J)as small.
assert(rank:remaining st=limit-project w)by(unfold remaining;now rewrite(Yv9 project _ _ _ Word)).
destruct r as[r|];[destruct r|];cbn[Yli]in W;
try solve[contradiction|injection W as<-;nia].
assert(rank':remaining u=limit-(project w+1))by(unfold remaining;rewrite(Yv9 project _ _ _ delta);now rewrite next).
destruct(YaN charge(While guard body)u)as[m M];rewrite M in W.
pose proof(IH(remaining u)ltac:(lia)u m eq_refl(exec_inv _ _ _ _(dec_inv _ valid)E)M).
injection W as<-;nia. }
intros s k valid W. pose proof(ranked _ _ _ eq_refl valid W).
assert(remaining s<=limit)by(unfold remaining;lia);nia.
Qed.

Definition YaE8(g:exp 64)body b:=
let price key limit:=if limit<? dimword 64 then match nested_stride key body with
|Some 1=>Some((charge(While g body)+b)*limit) |_=>None end else None in
match g with Cmp Lower(Var Local key)rhs=>price key(Ya1p rhs)
|Cmp Less(Var Local key)rhs=>price key(Y6a rhs) |_=>None end.
Lemma YaE9 g body b extra:
YaE8 g body b=Some extra ->
(forall st k,I st ->source_work charge body st=Some k ->k<=b) ->
forall st k,I st ->source_work charge(While g body)st=Some k ->k<=charge(While g body)+extra.
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YaE8]in Q;match type of Q with context[?l<? ?u] =>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];
destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(YaE7 w2n);[| |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v G nz. destruct(lower_true _ _ _ _ G nz)as(w&upper&W&U&L).
exists w;split;[exact W|pose proof(Ya1q _ _ _ U);lia].
- eapply(YaE7 Ye5);[| |exact S|exact B].
+intros;apply(YQ7 _ 1(Y6a g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.
End Bound.
End Qa0t.

Module Qnn.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qat Qa4.
Open Scope N_scope.

Import option.
Import extra.
Import QaE Qc2 Qg1.
Section Loops.
Variable charge:prog 64 ->N.

 
Fixpoint loop_prices(p:prog 64) :option(N*N) :=
let pair a b combine:=match loop_prices a,loop_prices b with
|Some(x,i),Some(y,j)=>Some(charge p+combine x y,N.max i j)
|_,_=>None end in
match p with
|Dec _ _ _ q=>option_map(fun '(x,i)=>(charge p+x,i)) (loop_prices q)
|Seq a b=>pair a b N.add
|If _ a b=>pair a b N.max
|While _ b=>option_map(fun '(x,i)=>(charge p,N.max(charge p+x)i)) (loop_prices b)
|Call _ _ _|DecCall _ _ _ _ _=>None
|_=>Some(charge p,0)end.

Context {F:Type}.
Definition YaEA(f:@subrun F)p:=
forall base rate s k,loop_prices p=Some(base,rate) ->f p s=Some k ->
k<=base+rate*(clock s-clock(snd(evaluate(p,s)))).

Lemma YaEB lower:
(forall p,YaEA lower p) ->forall p,YaEA(work_layer charge lower)p.
Proof.
intros rec p;induction p;intros base rate st k Q W;cbn[loop_prices]in Q;cbn[work_layer]in W;
try discriminate Q;try solve[injection Q as<- <-;injection W as<-;lia].
- destruct(loop_prices p)as[[b i]|]eqn:B;[|discriminate Q];injection Q as<- <-.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e)as[v|];[destruct(bool_decide _)|];try solve[injection W as<-;cbn[snd];nia].
destruct(work_layer charge lower p _)as[n|]eqn:N;[|discriminate W].
pose proof(IHp _ _ _ _ B N)as H. destruct(evaluate(p,_));injection W as<-.
cbn[snd clock set_locals]in*;lia.
- destruct(loop_prices p1)as[[b i]|]eqn:A,(loop_prices p2)as[[c j]|]eqn:B;try discriminate Q.
injection Q as<- <-. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(work_layer charge lower p1 st)as[x|]eqn:X;try pose proof(IHp1 _ _ st x A X)as L;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;rewrite ?E in L;cbn[snd]in L.
+injection W as<-;cbn[snd];nia.
+destruct(work_layer charge lower p2 t)as[y|]eqn:Y;[|discriminate W].
pose proof(IHp2 _ _ t y B Y)as R. destruct(evaluate(p2,t))as[res u]eqn:D.
pose proof(evaluate_clock _ _ _ _ E);pose proof(evaluate_clock _ _ _ _ D).
injection W as<-;cbn[snd]in*;nia.
- destruct(loop_prices p1)as[[b i]|]eqn:A,(loop_prices p2)as[[c j]|]eqn:B;try discriminate Q.
injection Q as<- <-. rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection W as<-;cbn[snd];nia].
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer charge lower q t)as[n|]eqn:X;[|discriminate W];
match goal with IH:YaEA _ q,P:loop_prices q=Some(_,_) |- _=>
pose proof(IH _ _ _ _ P X)end end;
injection W as<-;nia.
- destruct(loop_prices p)as[[b i]|]eqn:B;[|discriminate Q];injection Q as<- <-.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
unfold Yao in W. destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection W as<-;cbn[snd];nia].
destruct(negb(bool_decide _));[|injection W as<-;cbn[snd];nia].
destruct(clock st=?0)eqn:Z;[injection W as<-;cbn[snd];nia|apply N.eqb_neq in Z];cbn[andb negb]in W.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:X;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp _ _ _ _ B X)as L;rewrite E in L.
pose proof(evaluate_clock _ _ _ _ E)as T;cbn[clock dec_clock set_clock snd]in L,T.
destruct r as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection W as<-;cbn[snd];nia].
all:destruct(lower(While e p)t)as[y|]eqn:Y;[|discriminate W].
all:assert(P:loop_prices(While e p)=Some(charge(While e p),N.max(charge(While e p)+b)i))
by(cbn[loop_prices];now rewrite B);
pose proof(rec _ _ _ _ _ P Y)as R;
destruct(evaluate(While e p,t))as[out u]eqn:D;
pose proof(evaluate_clock _ _ _ _ D);
injection W as<-;cbn[snd]in*;nia.
Qed.

Theorem YaEC p:YaEA(source_work charge)p.
Proof.
intros b i st k Q W.
assert(all_depth:forall d p,YaEA(YbL charge d)p).
{ induction d;apply YaEB;[intros q x j t n _ H;discriminate H|exact IHd]. }
exact(all_depth _ _ _ _ _ _ Q W).
Qed.
End Loops.

Definition YaED charge g b:=
let p:=While g b in match loop_prices charge p,summarize FEMPTY p with
|Some(_,rate),Some ticks=>Some(rate*ticks)
|_,_=>None end.
Import QN.
Lemma YaEE {F} charge g b extra(s:state 64 F)k:
YaED charge g b=Some extra ->code s=Yi ->
source_work charge(While g b)s=Some k ->k<=charge(While g b)+extra.
Proof.
intros Q C W. unfold YaED in Q.
destruct(loop_prices charge(While g b))as[[base rate]|]eqn:P,
(summarize FEMPTY(While g b))as[ticks|]eqn:T in Q;try discriminate Q.
injection Q as<-. pose proof(YaEC charge _ _ _ s k P W)as bound.
pose proof(Ya1w FEMPTY ltac:(intros f n bad;discriminate bad)_ _ T s C)as clock_bound.
cbn[loop_prices]in P;destruct(loop_prices charge b)as[[x y]|];[injection P as<- _|discriminate P].
nia.
Qed.
End Qnn.

Module QbS.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

 
Section LoopPolicy.
Variable loop:exp 64 ->prog 64 ->option N.
Fixpoint normal_quote_using(callee:mlstring->option N) (p:prog 64) :=
YjB(YI p) (match p with
|Dec _ _ _ b=>normal_quote_using callee b
|Seq a b=>Yp7(normal_quote_using callee a) (normal_quote_using callee b)
|If _ a b=>YAz N.max(normal_quote_using callee a) (normal_quote_using callee b)
|DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>
Yp7(callee f) (normal_quote_using callee b)
|panLang.Call _ f _=>callee f
|While g b=>loop g b
|_=>Some 0 end).

Fixpoint loop_obligations {F} (p:prog 64) :Prop:=match p with
|Seq a b|If _ a b=>@loop_obligations F a/\ @loop_obligations F b
|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>@loop_obligations F b
|While g b=>forall extra,loop g b=Some extra -> @Ycm F YI p(YI p+extra)
|_=>True end.
End LoopPolicy.

Definition Yds {F} (callee:mlstring->option N) :=forall name args p sh n,
FLOOKUP Yi name=Some(args,(p,sh)) ->callee name=Some n -> @Ycm F YI p n.
Local Opaque Yi evaluate source_work YaED.
Lemma YBe {F} loop callee: @Yds F callee ->forall p n,
@loop_obligations loop F p ->normal_quote_using loop callee p=Some n -> @Ycm F YI p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite Ybb in W. destruct p;cbn[normal_quote_using]in Q;cbn[loop_obligations]in checked;cbn[work_layer]in W;
try solve[rewrite Q in W;injection W as<-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(normal_quote_using loop callee p)as[a|]eqn:A;[|discriminate Q]. injection Q as<-.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection W as<-;lia].
rewrite<-Ybb in W. match type of W with context[source_work _ _ ?entry] =>
destruct(YaN YI p entry)as[j J];rewrite J in W;
destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;
pose proof(IH _ _ checked A entry _ _ j M B good J)end. injection W as<-;lia.
- destruct checked as[left right]. destruct(normal_quote_using loop callee p1)as[a|]eqn:A,(normal_quote_using loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s _ _ _ M L good J);injection W as<-;change(1+j<=1+(a+b));lia.
+destruct(YaN YI p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s _ _ _ M L ltac:(discriminate)J).
pose proof(IH _ _ right B u _ _ _(YQ _ _ _ _ L M)E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
- destruct checked as[left right]. destruct(normal_quote_using loop callee p1)as[a|]eqn:A,(normal_quote_using loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(eval s e)as[[[v]|fs|nm fs]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-Ybb in W;
match type of E with evaluate(?q,_)=_=>
destruct(YaN YI q s)as[j J];rewrite J in W;
first[pose proof(IH _ _ left A s _ _ _ M E good J)|pose proof(IH _ _ right B s _ _ _ M E good J)]end;
injection W as<-;lia.
- destruct(loop e p)as[a|]eqn:P;[|discriminate Q].
injection Q as<-;exact(checked _ eq_refl s _ _ k M original good full).
- unfold Yih in W. destruct(callee m)as[a|]eqn:A;
destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(normal_quote_using loop callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];
unfold lookup_code in W,E;rewrite(proj1 M)in W,E;
destruct(FLOOKUP Yi m)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia];
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m0=tag));[destruct(FLOOKUP(eshapes s)m0)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local var v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>
destruct(YaN YI h entry)as[z H];rewrite H in W;
pose proof(IH _ _ checked B entry _ _ _ mid E good H)end. injection W as<-;lia.
- destruct(callee m0)as[a|]eqn:A,(normal_quote_using loop callee p)as[b|]eqn:B;try discriminate Q.
injection Q as<-. unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ p ?entry] =>
destruct(YaN YI p entry)as[z H];rewrite H in W;
destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as<- _;
pose proof(IH _ _ checked B entry _ _ _ mid T good H)end. injection W as<-;lia.
Qed.

Definition YdJ:=normal_quote_using(YaED YI).
Lemma YSR {F} p: @loop_obligations(YaED YI)F p.
Proof.
revert p;fix IH 1;intros p;destruct p;cbn[loop_obligations];try exact Logic.I;
try solve[split;apply IH|apply IH].
- intros n P s r t k M E good W;exact(YaEE _ _ _ _ s k P(proj1 M)W).
- destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Lemma Ye6 {F} callee: @Yds F callee ->forall p n,
YdJ callee p=Some n -> @Ycm F YI p n.
Proof. intros S p n;apply YBe;[exact S|apply YSR]. Qed.
End QbS.

Module QD1.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qat Qa4.
Open Scope N_scope.

Import option.
Import extra.
Import QaE Qc7 QN Qg1.
Import mlstring.
Import string.
Import Ast.
Import QT Qc2.

Import Qnn Qa0t.
Section Quote.
Variable charge:prog 64 ->N.
Fixpoint quote_layer(callee:mlstring ->option N) (p:prog 64) :option N:=
YjB(charge p) (match p with
|Dec _ _ _ b=>quote_layer callee b
|Seq x y=>Yp7(quote_layer callee x) (quote_layer callee y)
|If _ x y=>YAz N.max(quote_layer callee x) (quote_layer callee y)
|While g b=>match YaED charge g b with Some n=>Some n|None=>
match quote_layer callee b with Some n=>YaE8 charge g b n|None=>None end end
|Call(Some(_,Some(_,(_,h))))f _|DecCall _ _ f _ h=>
Yp7(callee f) (quote_layer callee h)
|Call _ f _=>callee f
|_=>Some 0 end).
Fixpoint guest_quote_from(seed:mlstring->option N) (depth:nat) (p:prog 64) :=
quote_layer(fun name=>match seed name with
|Some k=>Some k
|None=>match depth with
|O=>None
|Datatypes.S d=>match FLOOKUP Yi name with
|Some(_, (b,_))=>guest_quote_from seed d b|None=>None end end end)p.
Definition YaEF:=guest_quote_from(fun _=>None).

Context {F:Type}.
Section Domain.
Variable accept: (word 64->Prop)->Prop.
Definition admissible(s:state 64 F) :=code s=Yi/\ accept(memaddrs s).
Lemma YaEG p s r t:evaluate(p,s)=(r,t) ->admissible s ->admissible t.
Proof. intros E[C D];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|rewrite(proj1(evaluate_invariants _ _ _ _ E));exact D]. Qed.
Definition YaEH p price:=forall(s:state 64 F)k,admissible s ->
source_work charge p s=Some k ->k<=price.
Definition YaEI(callee:mlstring->option N) :=
forall f args p sh price,FLOOKUP Yi f=Some(args,(p,sh)) ->
callee f=Some price ->YaEH p price.
Local Opaque Yi source_work evaluate YaED YaE8.
Lemma YaEJ callee(sound:YaEI callee) (s:state 64 F)name args cont price extra:
admissible s ->callee name=Some price ->
(forall sh r t k,admissible t ->cont sh r t=Some k ->k<=extra) ->
forall n,Yih(source_work charge)s name args cont=Some n ->n<=price+extra.
Proof.
intros C Q post n W;unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia].
unfold lookup_code in W;rewrite(proj1 C)in W.
destruct(FLOOKUP Yi name)as[[ps[b ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia]. destruct(clock s=?0);[injection W as<-;lia|].
match type of W with context[evaluate(b,?entry)] =>set(st:=entry)in*end.
destruct(evaluate(b,st))as[r t]eqn:E.
destruct(source_work charge b st)as[j|]eqn:J, (cont ret r t)as[h|]eqn:H;try discriminate W.
pose proof(sound _ _ _ _ _ L Q st _ C J).
pose proof(post _ _ _ _(YaEG _ _ _ _ E C)H).
injection W as<-;lia.
Qed.

Lemma YaEK callee:YaEI callee ->forall p price,
quote_layer callee p=Some price ->YaEH p price.
Proof.
intros sound p;revert p;fix IH 1;intros p price Q st k C W.
pose proof W as original. rewrite Ybb in W;destruct p;cbn[quote_layer]in Q;cbn[work_layer]in W;
try discriminate Q;try solve[rewrite Q in W;congruence|| (injection W as<-;lia)].
- destruct(quote_layer callee p)as[n|]eqn:G;[|discriminate Q].
injection Q as<-. destruct(eval st e)as[v|];[destruct(bool_decide _)|];try solve[injection W as<-;lia].
rewrite<-Ybb in W. destruct(source_work charge p _)as[j|]eqn:J;[|discriminate W].
pose proof(IH _ _ G(set_locals(locals st|+ (m,v))st)_ C J);injection W as<-;lia.
- destruct(quote_layer callee p1)as[a|]eqn:A,(quote_layer callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(evaluate(p1,st))as[[r|]t]eqn:E;rewrite<-?Ybb in W;
destruct(source_work charge p1 st)as[i|]eqn:I;try discriminate W;pose proof(IH _ _ A _ _ C I).
+injection W as<-;lia.
+destruct(source_work charge p2 t)as[j|]eqn:J;[|discriminate W].
pose proof(IH _ _ B _ _(YaEG _ _ _ _ E C)J);injection W as<-;lia.
- destruct(quote_layer callee p1)as[a|]eqn:A,(quote_layer callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-Ybb in W;
match type of W with context[source_work _ ?q ?t] =>
destruct(source_work charge q t)eqn:J;[|discriminate W];
match goal with G:quote_layer callee q=Some _|- _=>pose proof(IH _ _ G _ _ C J)end end;
injection W as<-;lia.
- destruct(YaED charge e p)as[extra|]eqn:Qloop in Q.
+injection Q as<-. exact(YaEE _ _ _ _ st k Qloop(proj1 C)original).
+destruct(quote_layer callee p)as[b|]eqn:child in Q;[|discriminate Q].
destruct(YaE8 charge e p b)as[extra|]eqn:P in Q;[|discriminate Q]. injection Q as<-.
eapply(YaE9 admissible(fun t H=>H:admissible(dec_clock t)) (fun q t r u A E=>YaEG _ _ _ _ E A)_ _ _ _ _ P);[exact(IH _ _ child)|exact C|exact original].
- destruct(callee m)as[a|]eqn:A;destruct o as[[dest[[tag[v h]]|]]|];try discriminate Q.
all:try(destruct(quote_layer callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:match type of W with context[Yih _ _ _ _ ?cont] =>
destruct(Yih(source_work charge)st m l cont)as[j|]eqn:J;[|discriminate W];
injection W as<- end.
all:try solve[assert(Z:j<=a+0)by(eapply(YaEJ _ sound _ _ _ _ _ _ C A);[|exact J];intros ret r t z Code H;destruct r as[[]|];injection H as<-;lia);lia].
assert(j<=a+b).
{ eapply(YaEJ _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as[[]|];try(injection H as<-;lia).
destruct(bool_decide _);[destruct(FLOOKUP _ _);[destruct(andb _ _)|]|];try(injection H as<-;lia).
match type of H with source_work _ _ ?entry=_=>exact(IH _ _ B entry _ Code H)end. }
lia.
- destruct(callee m0)as[a|]eqn:A,(quote_layer callee p)as[b|]eqn:B;try discriminate Q.
injection Q as<-. match type of W with context[Yih _ _ _ _ ?cont] =>
destruct(Yih(source_work charge)st m0 l cont)as[j|]eqn:J;[|discriminate W]end.
assert(j<=a+b).
{ eapply(YaEJ _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as[[]|];try(injection H as<-;lia).
destruct(andb _ _);[|injection H as<-;lia]. match type of H with source_work _ _ ?entry=_=>exact(IH _ _ B entry _ Code H)end. }
injection W as<-;lia.
Qed.
Theorem YaEL seed:
YaEI seed ->forall depth p price,guest_quote_from seed depth p=Some price ->YaEH p price.
Proof.
intros S depth;induction depth as[|d IH];intros p n;cbn[guest_quote_from];apply YaEK.
- intros f args q ret price found Q. cbn beta in Q. destruct(seed f)eqn:P in Q;[injection Q as<-;exact(S _ _ _ _ _ found P)|discriminate Q].
- intros f args q ret price found Q. cbn beta in Q. destruct(seed f)eqn:P in Q;[injection Q as<-;exact(S _ _ _ _ _ found P)|]. rewrite found in Q;exact(IH _ _ Q).
Qed.
End Domain.
Theorem YZa depth p price:
YaEF depth p=Some price ->forall(s:state 64 F)k,code s=Yi ->
source_work charge p s=Some k ->k<=price.
Proof.
intros Q s k C W;exact(YaEL(fun _=>True) (fun _=>None)ltac:(intros f args q ret n found bad;discriminate bad)depth p price Q s k(conj C Logic.I)W).
Qed.
End Quote.
Example YaEM:
YaEF YI 1(Yh guestFn_op_jumpdest)=Some 54.
Proof. vm_compute;reflexivity. Qed.
End QD1.

Module Qbm.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qat Qa4.
Open Scope N_scope.

Import option.
Import extra.
Import QD1 Qc2 QN QaE Qc7 QT QU.
Import string.
Import mlstring.

Import Ast.

Definition dispatch_guard(op:word 64) (e:exp 64) :option bool:=
match e with Cmp c(Var Local x) (panLang.Const w) =>
if bool_decide(x=strlit "op")then Some(asm.word_cmp c op w)else None
|_=>None end.

Lemma YaEN {F} op e b(s:state 64 F) :
Ya s(strlit "op")op ->dispatch_guard op e=Some b ->
eval s e=Some(ValWord(if b then n2w 1 else n2w 0)).
Proof.
intros local G;destruct e;try discriminate G.
destruct e1;try discriminate G. destruct v;try discriminate G.
destruct e2;try discriminate G. cbn[dispatch_guard]in G.
destruct(bool_decide _)eqn:E;[|discriminate G]. apply bool_decide_spec in E;subst.
injection G as<-. cbn[eval];rewrite local;reflexivity.
Qed.

 
Definition route:= (N*option(prog 64))%type.
Definition YaEO n(r:route) :route:= (n+fst r,snd r).
Definition YaEP(a b:prog 64) :=
match a,b with panLang.Call _ _ _,panLang.Return _=>true|_,_=>false end.

Fixpoint Ygc(op:word 64) (p:prog 64) :option route:=
match p with
|panLang.Skip=>Some(YI p,None)
|panLang.Return _|Raise _ _=>Some(0,Some p)
|If e l r=>match dispatch_guard op e with
|Some b=>option_map(YaEO(YI p)) (if b then Ygc op l else Ygc op r)
|None=>None end
|Seq a b=>if YaEP a b then Some(0,Some p)else
match Ygc op a with
|Some(n,None)=>option_map(YaEO(YI p+n)) (Ygc op b)
|Some(n,Some q)=>Some(YI p+n,Some q)
|None=>None end
|_=>None end.

Definition YaEQ {F} (p:prog 64) (s:state 64 F) (r:route) :=
match r with
| (n,None)=>evaluate(p,s)=(None,s) /\ source_work YI p s=Some n
| (n,Some leaf)=>fst(evaluate(leaf,s))<>None/\ evaluate(p,s)=evaluate(leaf,s) /\
source_work YI p s=YjB n(source_work YI leaf s)
end.

Lemma YaER {F} e(s:state 64 F) :fst(evaluate(panLang.Return e,s))<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];discriminate. Qed.
Lemma YaES {F} id e(s:state 64 F) :fst(evaluate(Raise id e,s))<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s e);try discriminate;
destruct(andb _ _);discriminate. Qed.
Lemma YaET {F} a b(s:state 64 F) :YaEP a b=true ->fst(evaluate(Seq a b,s))<>None.
Proof.
destruct a,b;try discriminate;intros _;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate _)as[[r|]u];[discriminate|apply YaER].
Qed.

Lemma YaEU {F} p(s:state 64 F) :fst(evaluate(p,s))<>None ->YaEQ p s(0,Some p).
Proof.
intros exit;split;[exact exit|split;[reflexivity|]].
destruct(YaN YI p s)as[k ->];reflexivity.
Qed.

Lemma YaEV {F} a b(s:state 64 F) :
source_work YI(Seq a b)s=
YjB(YI(Seq a b)) (match evaluate(a,s)with
| (None,t)=>Yp7(source_work YI a s) (source_work YI b t)
|_=>source_work YI a s end).
Proof. rewrite Ybb;cbn[work_layer];destruct(evaluate _)as[[r|]t];now rewrite<-!Ybb. Qed.

Lemma YaEW {F} p q(s:state 64 F)r n:
YaEQ q s r ->evaluate(p,s)=evaluate(q,s) ->
source_work YI p s=YjB n(source_work YI q s) ->
YaEQ p s(YaEO n r).
Proof.
destruct r as[k[leaf|]];cbn[YaEQ YaEO fst snd];intros H E W.
- destruct H as[exit[run price]];split;[exact exit|split;[congruence|]].
destruct(YaN YI leaf s)as[j J];rewrite W,price,J.
unfold YjB;cbn[option_map];f_equal;lia.
- destruct H as[run price];split;[congruence|rewrite W,price;reflexivity].
Qed.

Theorem Yk4 {F} op p r:
Ygc op p=Some r ->forall s:state 64 F,Ya s(strlit "op")op ->YaEQ p s r.
Proof.
revert r;induction p;intros route R st local;cbn[Ygc]in R;try discriminate R.
- injection R as<-;split;[rewrite evaluate_eqn;reflexivity|].
rewrite Ybb;reflexivity.
- destruct(YaEP p1 p2)eqn:leaf;[injection R as<-;apply YaEU,YaET,leaf|].
destruct(Ygc op p1)as[[n[q|]]|]eqn:A;try discriminate R.
+injection R as<-. change(YaEQ(Seq p1 p2)st(YaEO(YI(Seq p1 p2)) (n,Some q))).
specialize(IHp1 _ eq_refl st local). pose proof IHp1 as[exit[same W]].
apply(YaEW _ p1);[exact IHp1| |].
*rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,same.
destruct(evaluate(q,st))as[[res|]u];[reflexivity|contradiction].
*rewrite YaEV,same. destruct(evaluate(q,st))as[[res|]u];[reflexivity|contradiction].
+destruct(Ygc op p2)as[rest|]eqn:B;[|discriminate R].
injection R as<-. destruct(IHp1 _ eq_refl st local)as[pass work].
apply(YaEW _ p2);[exact(IHp2 _ eq_refl st local)| |].
*rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];now rewrite fix_clock_evaluate,pass.
*rewrite YaEV,pass,work. destruct(YaN YI p2 st)as[j ->].
change(Some(YI(Seq p1 p2)+(n+j))=Some((YI(Seq p1 p2)+n)+j));now rewrite N.add_assoc.
- destruct(dispatch_guard op e)as[b|]eqn:G;[|discriminate R].
pose proof(YaEN _ _ _ _ local G)as guard.
destruct b;match type of R with context[Ygc op ?p] =>
destruct(Ygc op p)as[rest|]eqn:A;[|discriminate R];
injection R as<-;apply(YaEW _ p);
[first[exact(IHp1 _ eq_refl st local)|exact(IHp2 _ eq_refl st local)]|
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite guard;reflexivity|
rewrite(Ybb _(If _ _ _));cbn[work_layer];rewrite guard;rewrite(Ybb _ p);reflexivity]end.
- injection R as<-;apply YaEU,YaES.
- injection R as<-;apply YaEU,YaER.
Qed.

Definition dispatcher:=Yh guestFn_op_dispatch.
Definition dispatch_price op depth:=
match Ygc(n2w op)dispatcher with
|Some(n,Some p)=>YjB n(YaEF YI depth p)
|_=>None end.

Local Opaque dispatcher Yi.
Theorem YaEX {F} op depth price(s:state 64 F)k:
dispatch_price op depth=Some price ->code s=Yi ->Ya s(strlit "op") (n2w op) ->
source_work YI dispatcher s=Some k ->k<=price.
Proof.
intros P C local W. unfold dispatch_price in P. destruct(Ygc(n2w op)dispatcher)as[[n[p|]]|]eqn:R in P;try discriminate P.
destruct(YaEF YI depth p)as[q|]eqn:Q in P;[|discriminate P].
injection P as<-. destruct(Yk4 _ _ _ R s local)as[_[_ H]].
destruct(YaN YI p s)as[j J].
pose proof(YZa _ _ _ _ Q s _ C J). rewrite J in H;rewrite H in W;injection W as<-;lia.
Qed.

Example jumpdest_dispatch_price:dispatch_price 91 2=Some 217.
Proof. vm_compute;reflexivity. Qed.
Example stop_dispatch_price:dispatch_price 0 2=Some 43.
Proof. vm_compute;reflexivity. Qed.

Definition YaEY(p:prog 64) :=
match p with Seq(panLang.Call _ _ _) (panLang.Return _) |Raise _ _=>true|_=>false end.
Definition YaEZ limit opcode:=
match Ygc(n2w(N.of_nat opcode))dispatcher with
|Some(n,Some p)=>YaEY p&& (n<=?limit)
|_=>false end.
Definition Yzz:=List.seq 0 256.
Example checked_dispatch_routes:List.forallb(YaEZ 183)Yzz=true.
Proof. vm_compute;reflexivity. Qed.
End Qbm.

Module Qy7.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qat Qa4.
Open Scope N_scope.

Import option.
Import extra.
Import QaE Qc2 Qg1 Qnn QT.
Import Ast.
Example memory_loop_prices:
loop_prices YI(Yh guestFn_memcpy)=Some(38,96) /\
loop_prices YI(Yh guestFn_memzero)=Some(36,65).
Proof. vm_compute;split;reflexivity. Qed.

Import QU Qit.
Import string.
Import mlstring.
Import finite_map.
Import QN QD1.
Import SourceSemantics.
Definition YaEa name:=
if bool_decide(name=strlit "memcpy")then Some(38+96*39853227350)else
if bool_decide(name=strlit "memzero")then Some(36+65*39853227350)else None.
Lemma YaEb {F} :
@YaEI YI F(fun D=>D=ordinaryDomain)YaEa.
Proof.
intros name args p ret price L Q.
unfold YaEa in Q;destruct(bool_decide _)eqn:C in Q.
- apply bool_decide_spec in C;subst name;rewrite(proj2 scan_code_lookup)in L;injection L as _<- _.
injection Q as<-. intros s k[_ D]W.
pose proof(YaEC YI _ _ _ s k(proj1 memory_loop_prices)W).
pose proof(Ya2L _(proj1 checked_memory_routines)s D);lia.
- destruct(bool_decide _)eqn:Z in Q;[|discriminate Q]. apply bool_decide_spec in Z;subst name.
rewrite(proj1 scan_code_lookup)in L;injection L as _<- _.
injection Q as<-. intros s k[_ D]W.
pose proof(YaEC YI _ _ _ s k(proj2 memory_loop_prices)W).
pose proof(Ya2L _(proj2 checked_memory_routines)s D);lia.
Qed.

Lemma YaEc {F} (s:state 64 F)size k:
size+32<dimword 64 ->Ya s(strlit "n") (n2w size) ->
source_work YI(Yh guestFn_memcpy)s=Some k ->
k<=38+96*(size/8+size mod 8).
Proof.
intros cap arg W. pose proof(Ya0f _ s _(proj1 actual_scans)cap arg)as C.
rewrite Ya0g in C.
pose proof(YaEC YI _ _ _ s k(proj1 memory_loop_prices)W);lia.
Qed.
End Qy7.

Module Qa0u.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbm Qy7 QD1 Qat QaE Qc2 QN QQ QU.
Open Scope N_scope.
Definition YaEd(m:Yox)f:=
match FLOOKUP m f with Some n=>Some n|None=>YaEa f end.
Definition YaEe(m:Yox)f:=
match YaEd m f with Some _=>m|None=>
match FLOOKUP Yi f with Some(_, (p,_))=>
match quote_layer YI(YaEd m)p with Some n=>m|+ (f,n)|None=>m end
|None=>m end end.
Definition YaEf(m:Yox) (ds:list(decl 64)) :=List.fold_left(fun acc d=>match d with
|Function f=>YaEe acc(name f)|_=>acc end)ds m.
Fixpoint guest_prices(passes:nat) :Yox:=
match passes with O=>FEMPTY|S n=>YaEf(guest_prices n)guestAst end.

Section Sound.
Context {F:Type}.
Definition YaEg m:= @YaEI YI F(fun D=>D=ordinaryDomain) (YaEd m).
Local Opaque Yi.
Lemma YaEh m name:YaEg m ->YaEg(YaEe m name).
Proof.
intros S. unfold YaEe. destruct(YaEd m name);[exact S|].
destruct(FLOOKUP Yi name)as[[args[p ret]]|]eqn:L;[|exact S].
destruct(quote_layer YI(YaEd m)p)as[n|]eqn:Q;[|exact S].
intros f params q sh price found entry. unfold YaEd in entry;rewrite FLOOKUP_UPDATE in entry.
destruct(decide _)as[same|diff].
- subst f;rewrite L in found;injection found as _<- _;injection entry as<-.
exact(YaEK _ _ _ S _ _ Q).
- exact(S _ _ _ _ _ found entry).
Qed.
Lemma YaEi m ds:YaEg m ->YaEg(YaEf m ds).
Proof. revert m;induction ds as[|d ds IH];intros m S;[exact S|].
apply IH;destruct d;try exact S;apply YaEh,S. Qed.
Lemma YaEj n:YaEg(guest_prices n).
Proof. induction n;[apply(@YaEb F)|apply YaEi,IHn]. Qed.





End Sound.


Definition YWb(qs:list(option N)) :=List.fold_right(fun x n=>match x with Some _=>S n|None=>n end)O qs.
End Qa0u.

Module QiZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qim.
Open Scope N_scope.
Import Qag QcD QT.
Import Ast.
Definition global_call {F} f:=forall(vs:list(panSem.v 64))pc ls sh,lookup_code Yi f vs=Some(pc,(ls,sh)) ->
forall(s t:state 64 F)r,code s=Yi ->evaluate(pc,s)=(r,t) ->globals t=globals s.
Definition global_env {F} allow:=forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame(p:prog 64) :=match p with
|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _=>true|_=>false end.
Fixpoint globals_check(allow:mlstring->bool) (p:prog 64) :=match p with
|Seq a b|If _ a b=>globals_check allow a&&globals_check allow b
|Dec _ _ _ b=>globals_check allow b
|DecCall _ _ f _ b=>allow f&&globals_check allow b
|panLang.Call(Some(None,None))f _=>allow f
|_=>elementary_global_frame p end.
Definition global_frame {F} p:=forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) ->globals t=globals s.
Local Opaque Yi evaluate.
Lemma elementary_globals {F} p:elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn[elementary_global_frame]in Check;try discriminate Check;
try match type of Check with(match ?k with Local=>_|Global=>_ end)=_=>destruct k;[|discriminate Check]end;
intros st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma globals_check_sound {F} allow: @global_env F allow ->forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn[globals_check];try apply elementary_globals.
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;reflexivity];destruct(bool_decide _);[|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?x)=_=>exact(IHp Check x _ _ C B)end.
- apply Bool.andb_true_iff in Check as[L R];destruct(evaluate(p1,st))as[[res|]u]eqn:B;
[injection E as<- <-;exact(IHp1 L _ _ _ C B)|].
rewrite(IHp2 R _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact(IHp1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as[L R];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[exact(IHp1 L _ _ _ C E)|exact(IHp2 R _ _ _ C E)].
- destruct o as[[[dst|][handler|]]|];try(cbn[elementary_global_frame]in Check;discriminate Check).
destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;reflexivity];rewrite C in E;
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];
pose proof(Env _ Check _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as G;
try destruct(negb _);injection E as<- <-;exact G.
- apply Bool.andb_true_iff in Check as[Cf Cp];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;reflexivity];rewrite C in E;
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];pose proof(Env _ Cf _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as G;
try solve[injection E as<- <-;exact G].
destruct(_&&_)%bool;[|injection E as<- <-;exact G];destruct(evaluate(p,_))as[o z]eqn:T;injection E as<- <-.
match type of T with evaluate(_,?x)=_=>exact(eq_trans(IHp Cp x _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)T)G)end.
Qed.
End QiZ.

Module QnF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qim.
Open Scope N_scope.
Definition YaEk(gs:fmap mlstring(panSem.v 64)) :=
match FLOOKUP gs(strlit "scratch_ptr"),FLOOKUP gs(strlit "frame_mem_ptr")with
|Some(Val(Word p)),Some(Val(Word low))=>
if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8
|_,_=>2+dimword 64/8 end.

Lemma YaEl gs:0<YaEk gs<dimword 64.
Proof.
assert(Closed:0<2+dimword 64/8<dimword 64)by(vm_compute;split;discriminate||reflexivity).
unfold YaEk;destruct(FLOOKUP gs(strlit "scratch_ptr"))as[[[p]| | ]|],(FLOOKUP gs(strlit "frame_mem_ptr"))as[[[low]| | ]|];try exact Closed.
destruct(N.leb_spec(w2n low) (w2n p));[|exact Closed].
pose proof(w2n_lt p);assert((w2n p-w2n low)/8<=dimword 64/8)by(apply N.Div0.div_le_mono;lia).
change(dimword 64/8)with 2305843009213693952 in*;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.

Lemma YaEm {F} bytes pc ls sh(s t:state 64 F)value:
code s=Yi ->8<=w2n bytes ->
lookup_code Yi(strlit "scratch_alloc") [ValWord bytes]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
YaEk(globals t)<YaEk(globals s).
Proof.
intros C Size L E;unfold lookup_code in L;rewrite YzF in L;
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YyT bytes _ _ _)in E;[|exact C|unfold Ya;
change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord bytes)) (strlit "n")=Some(ValWord bytes));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as(p&low&P&Low&Above&Room&_&_&G).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in P;
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
unfold YaEk;cbn[globals set_locals]in G;rewrite G,!FLOOKUP_UPDATE;
rewrite P,Low;change((if w2n low<=?w2n(Yp4 bytes p)then 1+(w2n(Yp4 bytes p)-w2n low)/8 else 2+dimword 64/8) <
(if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8));destruct(N.leb_spec(w2n low) (w2n(Yp4 bytes p)));[|lia].
destruct(N.leb_spec(w2n low) (w2n p))as[Ord|Bad].
- specialize(Room Ord).
assert(Div:((w2n(Yp4 bytes p)-w2n low)+1*8)/8<=(w2n p-w2n low)/8)by(apply N.Div0.div_le_mono;lia).
rewrite(N.div_add(w2n(Yp4 bytes p)-w2n low)1 8)in Div by lia;lia.
- pose proof(w2n_lt(Yp4 bytes p));assert((w2n(Yp4 bytes p)-w2n low)/8<=dimword 64/8)by(apply N.Div0.div_le_mono;lia);lia.
Qed.
End QnF.

Module QlM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qim.
Open Scope N_scope.
Import Qag QcD QT.
Import Ast.
Import QiZ QnF QaD QaP Qa0 QT.
Definition inactive {F} key(s:state 64 F) :=Ya s key(n2w 0).
Definition YaEn {F} key(s t:state 64 F) :=inactive key t \/YaEk(globals t)<YaEk(globals s).
Definition YaEo {F} key p:=forall(s t:state 64 F),code s=Yi ->inactive key s ->
evaluate(p,s)=(None,t) ->YaEn key s t.

Definition YaEp allow key p:=globals_check allow p&&QaP.framed key p.
Definition YaEq(args:list(exp 64)) :=match args with[Const w]=>8<=?w2n w|_=>false end.
Fixpoint progress_after_reset allow key(p:prog 64) :=match p with
|Seq a b=>YaEp allow key a&&progress_after_reset allow key b
|If _ a b=>progress_after_reset allow key a&&progress_after_reset allow key b
|Dec name _ _ b=>bool_decide(name<>key) &&progress_after_reset allow key b
|DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc")then
YaEq args&&globals_check allow b
else bool_decide(name<>key) &&allow f&&progress_after_reset allow key b
|_=>QaP.framed key p end.

Lemma YaEr {F} key name v(s u:state 64 F) :name<>key ->inactive key s ->
inactive key(set_var name v(set_locals(locals s)u)).
Proof. intros D I;unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _);congruence||exact I. Qed.
Lemma YaEs {F} key name(s z:state 64 F) :name<>key ->inactive key z ->inactive key(YcQ s z name).
Proof. intros D I;unfold inactive,Ya,YcQ;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;
destruct(decide _);congruence||exact I. Qed.
Lemma YaEt {F} allow key p: @global_env F allow ->YaEp allow key p=true ->
forall(s t:state 64 F),code s=Yi ->inactive key s ->evaluate(p,s)=(None,t) ->
inactive key t/\ globals t=globals s.
Proof.
intros Env C s t Code Old E;apply Bool.andb_true_iff in C as[G Fr];split;
[unfold inactive,Ya;rewrite(Ybk key p Fr s t None E Logic.I);exact Old|
exact(globals_check_sound _ Env _ G s t _ Code E)].
Qed.
Lemma YaEu {F} args(s:state 64 F)vs:YaEq args=true ->
extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,vs=[ValWord bytes] /\ 8<=w2n bytes.
Proof.
destruct args as[|e[|e2 es]];try discriminate;destruct e;try discriminate;
cbn[YaEq extra.OPT_MMAP eval];intros Size[= <-];exists w;split;[reflexivity|apply N.leb_le,Size].
Qed.
Local Opaque Yi evaluate.
Theorem YaEv {F} allow key: @global_env F allow ->
forall p,progress_after_reset allow key p=true -> @YaEo F key p.
Proof.
intros Env p;induction p;cbn[progress_after_reset];
try solve[intros C s t Code I E;left;unfold inactive,Ya;rewrite(Ybk key _ C s t None E Logic.I);exact I].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(YdU _ _ _ _ _ _ E)as(v&u&_&B& ->).
destruct(IHp C(set_var m v st)u Code(YaEr _ _ _ st st D I)B)as[H|H];
[left;apply YaEs;assumption|right;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(Ya4 _ _ _ _ E)as(u&A&B).
destruct(YaEt _ _ _ Env Ca _ _ Code I A)as[Old G];destruct(IHp2 Cb u t(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)Old B)as[H|H];
[left;exact H|right;rewrite<-G;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[apply(IHp1 Ca st t Code I E)|apply(IHp2 Cb st t Code I E)].
- intros C st t Code I E;destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&u&z&Args&L&Run&B& ->);rewrite Code in L.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Cu.
destruct(bool_decide _)eqn:Alloc.
+apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[Size G];
destruct(YaEu _ _ _ Size Args)as(w& -> &W).
right;change(YaEk(globals z)<YaEk(globals st)).
rewrite(globals_check_sound _ Env _ G(set_var m v(set_locals(locals st)u))_ _ Cu B).
exact(YaEm _ _ _ _(dec_clock st)_ _ Code W L Run).
+repeat rewrite Bool.andb_true_iff in C;destruct C as[[D Safe]Tail];apply bool_decide_spec in D.
pose proof(Env _ Safe _ _ _ _ L(set_locals ls(dec_clock st))_ _ Code Run)as G.
match type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z Cu(YaEr _ _ _ st u D I)B)as[H|H]end.
*left;apply YaEs;assumption.
*right;change(YaEk(globals z)<YaEk(globals st));change(YaEk(globals z)<YaEk(globals u))in H;rewrite G in H;exact H.
Qed.
End QlM.

Module Qqg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qim.
Open Scope N_scope.
Import Qag QcD QT.
Import Ast.
Import QiZ.
Definition YaEw allow f:=match FLOOKUP Yi f with
|Some(_,(p,_))=>if Ylx allow p then grant f allow else allow|None=>allow end.
Lemma YaEx {F} allow f: @read_env F allow -> @read_env F(YaEw allow f).
Proof.
intro Env;unfold YaEw;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|exact Env].
destruct(Ylx allow p)eqn:Check;[|exact Env];apply Ya8k;[exact Env|eapply Ya8j;eassumption].
Qed.
Definition YaEy:=fold_left YaEw(map strlit["min";"mpt_fail";"memeq";"common_prefix_length"])no_reads.
Import QbK.
Lemma YPg {F} : @read_env F YaEy.
Proof. exact(Yoz YaEw(@read_env F) (@YaEx F)_ _(@Yg5 F)). Qed.
Definition YaEz:=grant(strlit "node_invalidate")YaEy.
Lemma YaF0:FLOOKUP Yi(strlit "node_invalidate") =
Some([(strlit "nd",One)],(Yh guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YaF1 {F} : @global_env F YaEz.
Proof.
intros f A;unfold YaEz,grant in A;destruct(decide _)as[Eq|D].
- subst f. intros vs pc ls sh L. unfold lookup_code in L. rewrite YaF0 in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
assert(Empty:@global_env F(fun _=>false))by(intros n Bad;discriminate Bad).
exact(globals_check_sound(fun _=>false)Empty(Yh guestFn_node_invalidate)eq_refl).
- intros vs pc ls sh L s t r C E;exact(f_equal snd
(YPg f A _ _ _ _ L s t r C E)).
Qed.
End Qqg.

Module QrC.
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

Definition framed {F} (orig s:state 64 F)hp fp sp:=
mapped s/\ YbI hp fp sp/\ YaCv orig s hp fp sp.
Definition YaF2 {F} (p:prog 64) :=forall(orig s t:state 64 F)hp fp sp r,
framed orig s hp fp sp ->evaluate(p,s)=(r,t) ->successful r ->framed orig t hp fp sp.
Definition frame_call {F} f:=forall(args:list(panSem.v 64))b ls rt,lookup_code Yi f args=Some(b,(ls,rt)) ->
forall(orig s t:state 64 F)hp fp sp v,framed orig s hp fp sp ->
evaluate(b,s)=(Some(panSem.Return v),t) ->framed orig t hp fp sp.

Lemma YaF3 {F} p: @Y3z F p -> @YaF2 F p.
Proof.
intros Read orig s t hp fp sp r(M&Ord&Ptr&Low&Hi)E ok.
pose proof(Read s t r(proj1 M)E)as D;unfold Yy in D;injection D as Mem G.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_).
split;[exact(YQ _ _ _ _ E M)|split;[exact Ord|]].
split;[unfold YaL;rewrite G;exact Ptr|split].
- apply(YaCW _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a A;rewrite Mem;exact(Hi a A).
Qed.
Lemma YaF4 {F} f: @Y1y F f -> @frame_call F f.
Proof. intros C args b ls rt L orig s t hp fp sp v Pre E;exact(YaF3 _(C _ _ _ _ L)_ _ _ _ _ _ _ Pre E I). Qed.

Lemma YaF5 {F} : @frame_call F(strlit "rlp_validate_items").
Proof.
assert(Lookup:FLOOKUP Yi(strlit "rlp_validate_items")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
intros args b ls rt L orig s t hp fp sp v(M&Ord&Ptr&Low&High)E.
unfold lookup_code in L;rewrite Lookup in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
destruct(YaCw s t hp fp sp v M Ptr Ord E)as(Post&Low' &High').
split;[exact(YQ _ _ _ _ E M)|split;[exact Ord|]].
split;[exact Post|split;[exact(YaCW _ _ _ _ Low Low')|]].
intros a A;rewrite High',High by exact A;reflexivity.
Qed.
Lemma YaF6 {F} p q: @YaF2 F p -> @YaF2 F q -> @YaF2 F(Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:A;destruct o;[injection E as<- <-;exact(P _ _ _ _ _ _ _ Pre A ok)|exact(Q _ _ _ _ _ _ _(P _ _ _ _ _ _ _ Pre A Logic.I)E ok)].
Qed.
Lemma YaF7 {F} g p q: @YaF2 F p -> @YaF2 F q -> @YaF2 F(If g p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as<- <-;contradiction];destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YaF8 {F} key shape e p: @YaF2 F p -> @YaF2 F(Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:A;injection E as<- <-.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Pre A ok)end.
Qed.
Lemma YaF9 {F} key shape fn args p:
@frame_call F fn -> @YaF2 F p -> @YaF2 F(DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:A;injection E as<- <-.
pose proof(Read _ _ _ _ L orig(set_locals ls(dec_clock s))z hp fp cap _ Pre B)as Post.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Post A ok)end.
Qed.
Lemma YaFA {F} g p: @YaF2 F p -> @YaF2 F(While g p).
Proof.
intros P orig s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[|injection E as<- <-;exact Pre].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[o u]eqn:A;pose proof(evaluate_clock _ _ _ _ A)as spent;cbn[clock dec_clock set_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)|apply(IH(clock u)ltac:(lia)u eq_refl t hp fp cap r(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)E ok)].
Qed.
Lemma YaFB {F} fn args: @frame_call F fn ->
@YaF2 F(Call(Some(None,None))fn args).
Proof.
intros C orig s t hp fp sp r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[injection E as<- <-;contradiction|injection E as<- <-].
exact(C _ _ _ _ L orig(set_locals ls(dec_clock s))u hp fp sp _ Pre B).
Qed.
Lemma YaFC {F} f args b rt:
FLOOKUP Yi f=Some(args,(b,rt)) -> @YaF2 F b -> @frame_call F f.
Proof.
intros L P vs pc ls sh;unfold lookup_code;rewrite L;destruct(_&&_)%bool;[intros[= <- <- <-]|discriminate].
intros;eapply P;[eassumption|eassumption|exact I].
Qed.

Ltac rlp_frame_effect callee:=
first[apply YaF3;apply(Yf5 _ Ya8p);reflexivity
|apply YaFB;exact callee
|apply YaF8;rlp_frame_effect callee
|apply YaF6;rlp_frame_effect callee
|apply YaF7;rlp_frame_effect callee
|apply YaF9;[first[exact callee|apply YaF4;exact Ya8q|apply YaF4;apply Ya8p;reflexivity]|rlp_frame_effect callee]
|apply YaFA;rlp_frame_effect callee].
Lemma YaFD {F} : @frame_call F(strlit "rlp_item_total").
Proof.
apply(YaFC _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item_total)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_item_total body];rlp_frame_effect(@YaF5 F).
Qed.
Lemma YaFE {F} : @frame_call F(strlit "rlp_list_count").
Proof.
apply(YaFC _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_count)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_list_count body];rlp_frame_effect(@YaFD F).
Qed.
Theorem YXr {F} : @frame_call F(strlit "rlp_item").
Proof.
apply(YaFC _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item) (Comb[One;One;One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_item body];rlp_frame_effect(@YaFE F).
Qed.

Corollary YaFF {F} (args:list(panSem.v 64))b ls rt(s t:state 64 F)hp fp sp hi top fs v:
lookup_code Yi(strlit "rlp_item")args=Some(b,(ls,rt)) ->
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi top fs ->
evaluate(b,s)=(Some(panSem.Return v),t) ->
YaCv s t hp fp sp/\ witness_chain(memory t) (w2n sp)hi top fs.
Proof.
intros L M P O Bound Chain E.
assert(Pre:framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YXr _ _ _ _ L s s t hp fp sp v Pre E)as(_&_&Keep).
split;[exact Keep|eapply YH9;[apply N.le_refl|exact Bound| |exact Chain]].
intros a[Low _];exact((proj2(proj2 Keep))a Low).
Qed.
End QrC.

Module Qa0v.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

Import Qa0G.
Definition YaFG key:prog 64:=
Seq(Ya74 YbJ 0) (Assign Local(strlit "result") (Var Local key)).

Fixpoint find_finish(p:prog 64) (key:mlstring) :option(prog 64) :=
match p with
|Seq(Assign Local dst(panLang.Load One(Op asm.Add[Var Local base;Const offset])))
(Assign Local result(Var Local src)) =>
if decide(src=key)then Some p else None
|Seq a b|If _ a b=>match find_finish a key with Some q=>Some q|None=>find_finish b key end
|Dec _ _ _ tail|DecCall _ _ _ _ tail=>find_finish tail key
|_=>None end.



Lemma YaFH {F} key(s t:state 64 F)root node lo hi f fs free:
key<>YbJ ->Ya s key node ->Ya s YbJ root ->
Ya s Ygv(n2w 0) ->hi<=dimword 64 ->
witness_chain(memory s)lo hi root(f::fs) ->
evaluate(YaFG key,s)=(None,t) ->
exists prev,Ya t YbJ prev/\ Ya t(strlit "result")node/\
Ya t Ygv(n2w 0) /\ globals t=globals s/\ memory t=memory s/\
witness_chain(memory t)lo hi prev fs/\
Yon free fs 0<Yon free(f::fs)0.
Proof.
intros Diff Node Top Mode Bound(NZ&L&U&Fields&prev&Link&Rest)Run.
destruct(Ya4 _ _ _ _ Run)as(u&Read&Save).
assert(Slot:memory s(root+n2w 0)%w=Word prev)by(rewrite(proj1 WORD_ADD_0);exact Link).
pose proof(Ya76 s u YbJ 0 root prev Top Slot Read)as ->.
assert(Current:Ya(set_var YbJ(ValWord prev)s)key node).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(YN4 _ _ _ _ _ Current Save)as ->.
exists prev;unfold Ya,YbJ,Ygv in*;cbn[set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE;repeat first[assumption|reflexivity|match goal with|- _/\ _=>split end].
- apply(YH9 fs(memory s) (memory s) (w2n root+88));auto;lia.
- apply YaA0.
Qed.
End Qa0v.

Module Qa0w.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

Import Qa0G Qa0v.

Definition YaFI key dst src:prog 64:=
Store(increment key(n2w dst)) (panLang.Load One(increment YbJ(n2w src))).
Definition YaFJ key:=
Seq(YaFI key 8 48)
(Seq(YaFI key 16 56) (YaFG key)).

 
Fixpoint find_node_fields(p:prog 64)key:option(prog 64) :=
match p with
|Seq(Store(Op asm.Add[Var Local dst;Const _])_) (Seq(Store _ _) (Seq(Assign _ _ _) (Assign _ _ _))) =>
if decide(dst=key)then Some p else None
|Seq a b|If _ a b=>match find_node_fields a key with Some q=>Some q|None=>find_node_fields b key end
|Dec _ _ _ q|DecCall _ _ _ _ q=>find_node_fields q key
|_=>None end.



Lemma YaFK {F} key dst src(s t:state 64 F)node root:
Ya s key node ->Ya s YbJ root ->evaluate(YaFI key dst src,s)=(None,t) ->
locals t=locals s/\ globals t=globals s/\
memory t(node+n2w dst)%w=memory s(root+n2w src)%w/\
forall x,x<>(node+n2w dst)%w ->memory t x=memory s x.
Proof.
intros Node Root E;destruct(Ybj _ _ _ _ E)as(L&G).
unfold YaFI in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
rewrite(Ybd _ _ _ _ Node),(Ybd _ _ _ _ Root)in E.
cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec(pred_set.IN(root+n2w src)%w(memaddrs s)));[|discriminate E].
destruct(is_wf_shape(structs s)One);[|discriminate E].
cbn[flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN(node+n2w dst)%w(memaddrs s)));[|discriminate E].
injection E as<-;cbn[memory set_memory].
split;[exact L|split;[exact G|split]].
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
- intros x D;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Theorem YaFL {F} key(s t:state 64 F)root node lo hi f fs free:
key<>YbJ ->Ya s key node ->Ya s YbJ root ->Ya s Ygv(n2w 0) ->
w2n node+24<=lo ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->
evaluate(YaFJ key,s)=(None,t) ->
exists prev,Ya t YbJ prev/\ Ya t(strlit "result")node/\
Ya t Ygv(n2w 0) /\ globals t=globals s/\
witness_chain(memory t)lo hi prev fs/\
Yon free fs 0<Yon free(f::fs)0.
Proof.
intros Diff N T M Room Bound Chain Run.
destruct(Ya4 _ _ _ _ Run)as(u&First&Tail).
destruct(Ya4 _ _ _ _ Tail)as(v&Second&Pop).
destruct(YaFK key 8 48 s u node root N T First)as(L1&G1&W1&O1).
assert(U:forall key w,Ya s key w ->Ya u key w)by(intros a w;unfold Ya;rewrite L1;auto).
destruct(YaFK key 16 56 u v node root(U _ _ N) (U _ _ T)Second)as(L2&G2&W2&O2).
assert(V:forall key w,Ya s key w ->Ya v key w)by(intros a w;unfold Ya;rewrite L2,L1;auto).
assert(Valid:lo<=hi)by(destruct Chain as(_&A&B&_);lia).
assert(CV:witness_chain(memory v)lo hi root(f::fs)).
{ apply(YH9 _(memory s)_ lo);try assumption;try lia.
intros x A;rewrite O2,O1;try reflexivity;intros ->;rewrite Yq in A by lia;lia. }
destruct(YaFH key v t root node lo hi f fs free Diff(V _ _ N)
(V _ _ T) (V _ _ M)Bound CV Pop)as(prev&Top&Result&Mode&G&Mem&C&Decreased).
exists prev;rewrite G2,G1 in G;auto 8.
Qed.
End Qa0w.

Module Qjr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

Import asm.


Import Qa0n Qa0o Qe5 Qak QaD Qa6.

Definition YaFM:=match snd Ylq with
|If _ _(If _ _(If _ _(Dec _ _ _(Seq _(If _ _
(Dec _ _ _(Dec _ _ _ updates)))))))=>updates
|_=>panLang.Skip end.

Definition child_address:exp 64:=Op Add[Var Local(strlit "br");panLang.Const(n2w 32);
Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]].

Lemma YaFN {F} (s:state 64 F)br slot:
Ya s(strlit "br")br ->Ya s(strlit "i") (n2w slot) ->
eval s child_address=Some(ValWord(br+n2w(32+slot*8))%w).
Proof.
intros Br I;unfold child_address;cbn[eval extra.OPT_MMAP];rewrite Br,I.
change(Some(ValWord(br+(n2w 32+((n2w slot*n2w 8)+n2w 0)))%w)=Some(ValWord(br+n2w(32+slot*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Lemma YaFO {F} (s t:state 64 F)root lo hi f fs guard:
Ya s YbJ root ->hi<=dimword 64 ->
witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbJ(n2w 40))
(Op Add[panLang.Load One(increment YbJ(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
locals t=locals s/\ globals t=globals s/\ witness_chain(memory t)lo hi root(f::fs).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(YtD _ _ _ _ Run)as(v&Val).
destruct(YAX _ _ _ _ Val)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ Top)Val Run)as(_&_&Other).
destruct(Ybj _ _ _ _ Run)as[L G];split;[exact L|split;[exact G|]].
apply(YaCc(memory s) (memory t)lo hi root f fs 40);try assumption;lia.
- rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.

Theorem YaFP {F} (s t:state 64 F)br root rv lo hi slot fs free:
slot<15 ->Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->
Ya s(strlit "br")br ->Ya s(strlit "result")rv ->
w2n br+176<=lo ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YaFM,s)=(None,t) ->
Ya t YbJ root/\ Ya t(strlit "slot") (n2w(slot+1)) /\
Ya t Ygv(n2w 2) /\ globals t=globals s/\
witness_chain(memory t)lo hi root(BranchFrame(slot+1)::fs) /\
Yon free(BranchFrame(slot+1)::fs)2<Yon free(BranchFrame slot::fs)0.
Proof.
intros Small Top Idx Br Rv Room Cap Chain Run.
destruct(Ya4 _ _ _ _ Run)as(u&Child&Tail).
destruct(Ya4 _ _ _ _ Tail)as(v&Occupancy&Cursor).
destruct(YbH s u child_address(Var Local(strlit "result"))_ _
(YaFN _ _ _ Br Idx)Rv Child)as(_&_&Other).
destruct(Ybj _ _ _ _ Child)as(L&G).
assert(ChainU:witness_chain(memory u)lo hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_ lo);try assumption;try lia.
intros a A;apply Other;intros ->;rewrite Yq in A by lia;lia. }
assert(TopU:Ya u YbJ root)by(unfold Ya;rewrite L;exact Top).
destruct(YaFO u v root lo hi _ _ _ TopU Cap ChainU Occupancy)as(Lv&Gv&ChainV).
assert(TopV:Ya v YbJ root)by(unfold Ya;rewrite Lv,L;exact Top).
assert(IdxV:Ya v(strlit "i") (n2w slot))by(unfold Ya;rewrite Lv,L;exact Idx).
destruct(YaCi v t root lo hi slot fs free Small TopV IdxV Cap ChainV Cursor)
as(T&S&M&FinalG&C&Rank).
rewrite Gv,G in FinalG;auto 8.
Qed.

Lemma YaFQ {F} (s t:state 64 F)q br arr p n v:
Ya s(strlit "rec2")q ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(Y5b(strlit "rec2"),s)=(Some(panSem.Return v),t) ->
memory t(q+n2w 16)%w=Word br.
Proof.
intros Q B A P Narg E.
pose proof(YaAX _ _ _ _ _ _ Q B A P Narg)as Trace.
destruct(YaAU s s t _ _ _ _ v eq_refl Trace E)as(_&_&M).
rewrite M,YTz;[reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.

Lemma YQj {F} (s:state 64 F)root offset w v:
Ya s YbJ root ->memory s(root+n2w offset)%w=Word w ->
eval s(panLang.Load One(increment YbJ(n2w offset)))=Some v ->v=ValWord w.
Proof.
intros Top M E;cbn[eval]in E;rewrite(Ybd _ _ _ _ Top)in E;
cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _) ;[rewrite M in E;now injection E|discriminate E].
Qed.

Definition YaFR:=Dec(strlit "br")One(panLang.Load One(increment YbJ(n2w 16)))
(Dec(strlit "i")One(panLang.Load One(increment YbJ(n2w 32)))YaFM).



Theorem YaFS {F} (s t:state 64 F)br root rv lo hi slot fs free:
slot<15 ->Ya s YbJ root ->Ya s(strlit "result")rv ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=lo ->hi<=dimword 64 ->
witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YaFR,s)=(None,t) ->
Ya t YbJ root/\ Ya t(strlit "slot") (n2w(slot+1)) /\
Ya t Ygv(n2w 2) /\ globals t=globals s/\
witness_chain(memory t)lo hi root(BranchFrame(slot+1)::fs) /\
Yon free(BranchFrame(slot+1)::fs)2<Yon free(BranchFrame slot::fs)0.
Proof.
intros Small Top Result Br Room Cap Chain E.
destruct(YdU _ _ _ _ _ _ E)as(v&u&V&Body& ->).
rewrite(YQj _ _ _ _ _ Top Br V)in Body.
set(entry:=set_var(strlit "br") (ValWord br)s)in Body.
destruct(YdU _ _ _ _ _ _ Body)as(idx&z&I&Updates& ->).
assert(TopE:Ya entry YbJ root).
{ unfold entry,Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
destruct Chain as(nz&low&up& [bound[kind cursor]] &rest).
pose proof(YQj entry root 32 _ _ TopE cursor I)as ->.
set(start:=set_var(strlit "i") (ValWord(n2w slot))entry)in Updates.
assert(Ready:Ya start YbJ root/\ Ya start(strlit "i") (n2w slot) /\
Ya start(strlit "br")br/\ Ya start(strlit "result")rv).
{ unfold start,entry,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ready as(T&Id&B&R).
destruct(YaFP start z br root rv lo hi slot fs free Small T Id B R Room Cap
(conj nz(conj low(conj up(conj(conj bound(conj kind cursor))rest))))Updates)
as(FinalTop&Slot&Mode&G&C&Smaller).
repeat first[assumption|split|apply YcJ;[discriminate|]].
Qed.
End Qjr.

Module Q4Z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

Import Qa0G Qa0v.

Import Qa0w Qa0o Qjr Qa0L QN Qak.
Import panProps.
Definition YaFT:=strlit "bv".
Definition YaFU:=strlit "occ".
Definition YxB:=strlit "br".

 
Record branch_value_effect {F} (s t:state 64 F) (node:word 64) :Prop:= {
YaFV:forall k,k<>YaFU ->FLOOKUP(locals t)k=FLOOKUP(locals s)k;
value_globals:globals t=globals s;
value_memory:forall x,w2n node+176<=w2n x ->memory t x=memory s x
}.
Lemma YaFW {F} (s:state 64 F)node:branch_value_effect s s node.
Proof. constructor;auto. Qed.
Lemma YaFX {F} (s u t:state 64 F)node:
branch_value_effect s u node ->branch_value_effect u t node ->branch_value_effect s t node.
Proof. intros[L G M] [L' G' M'];constructor;intros;congruence|| (rewrite L',L by assumption;reflexivity) ||
(rewrite M',M by assumption;reflexivity). Qed.

Definition YaFY {F} (s:state 64 F)node ptr len tag total:=
Ya s YxB node/\ FLOOKUP(locals s)YaFT=Some(panSem.RStruct
[tag;ValWord ptr;ValWord len;total]).
Lemma YaFZ {F} (s t:state 64 F)node ptr len tag total:
branch_value_effect s t node ->YaFY s node ptr len tag total ->YaFY t node ptr len tag total.
Proof.
intros[L G M] [B V];split;unfold Ya;rewrite L by discriminate;assumption.
Qed.

Inductive value_prefix:prog 64 ->Prop:=
|value_prefix_skip:value_prefix panLang.Skip
|value_prefix_assign e:value_prefix(Assign Local YaFU e)
|value_prefix_store offset field:offset<176 -> (field=1 \/field=2) ->
value_prefix(Store(increment YxB(n2w offset)) (RField field(Var Local YaFT)))
|value_prefix_seq a b:value_prefix a ->value_prefix b ->value_prefix(Seq a b)
|value_prefix_if g a b:value_prefix a ->value_prefix b ->value_prefix(If g a b).

Lemma value_prefix_sound {F} p(shape:value_prefix p) :forall(s t:state 64 F)node ptr len tag total,
w2n node+176<=dimword 64 ->YaFY s node ptr len tag total ->
evaluate(p,s)=(None,t) ->branch_value_effect s t node.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as<-;apply YaFW.
- destruct(YcX _ _ _ _ E)as(v&_& ->);constructor;try reflexivity.
intros k diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct bind as(B&V).
assert(W:exists w,eval s(RField field(Var Local YaFT))=Some(ValWord w)).
{ destruct H0 as[->| ->];cbn[eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as[w W];destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ B)W E)as(_&_&Same).
destruct(Ybj _ _ _ _ E)as(L&G);constructor;[now rewrite L|exact G|].
intros x X;apply Same;intros ->;rewrite Yq in X by lia;lia.
- destruct(Ya4 _ _ _ _ E)as(u&A&B);pose proof(IHshape1 s u _ _ _ _ _ fit bind A)as first.
eapply YaFX;[exact first|eapply IHshape2;[exact fit|eapply YaFZ;[exact first|exact bind]|exact B]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[v]| | ]|];try discriminate E.
destruct(negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Definition YaFa:=match YaCg with
|Seq _(If _ _(Dec _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))))=>p
|_=>panLang.Skip end.
Lemma YaFb:value_prefix YaFa.
Proof.
unfold YaFa,YaCg;cbv[Ylq snd QT.Yh Ast.guestFn__decode_witness_node_body body].
apply value_prefix_if;[apply value_prefix_seq;[apply(value_prefix_store 160 1)|apply value_prefix_seq;
[apply(value_prefix_store 168 2)|apply value_prefix_if]]|];try apply value_prefix_skip;try apply value_prefix_assign;lia.
Qed.

Lemma mpt_fail_lookup:FLOOKUP Yi(strlit "mpt_fail")=
Some([(strlit "code",One)],(QT.Yh Ast.guestFn_mpt_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YMt {F} g args(s t:state 64 F) :code s=Yi ->
evaluate(If g(Call(Some(None,None)) (strlit "mpt_fail")args)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[|rewrite evaluate_eqn in E;now injection E].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];rewrite C in E;unfold lookup_code in E.
rewrite mpt_fail_lookup in E;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate _)as[[r|]z]eqn:B;[destruct r|];try discriminate E.
exfalso;eapply Ya7w;exact B.
Qed.

Definition YaFc:=match YaCg with
|Seq _(If _ _(Dec _ _ _(DecCall _ _ _ _ tail)))=>tail|_=>panLang.Skip end.

Theorem YaFd {F} (s t:state 64 F)br root lo hi fs free ptr len tag total:
code s=Yi ->Ya s YbJ root ->Ya s Ygv(n2w 0) ->
YaFY s br ptr len tag total ->w2n br+176<=lo ->hi<=dimword 64 ->
witness_chain(memory s)lo hi root(BranchFrame 15::fs) ->
evaluate(YaFc,s)=(None,t) ->
exists parent,Ya t YbJ parent/\ Ya t(strlit "result")br/\
Ya t Ygv(n2w 0) /\ globals t=globals s/\ witness_chain(memory t)lo hi parent fs/\
Yon free fs 0<Yon free(BranchFrame 15::fs)0.
Proof.
intros Code Top Mode Bind Room Cap Chain E.
destruct(QaD.YdU _ _ _ _ _ _ E)as(occ&z&Read&Body& ->).
set(start:=set_var YaFU occ s)in*.
destruct(Ya4 _ _ _ _ Body)as(u&Update&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&Guard&Save).
assert(Le:lo<=hi)by(destruct Chain as(_&A&B&_);lia).
assert(Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(B':YaFY start br ptr len tag total)by(apply(YaFZ s start);assumption).
pose proof(value_prefix_sound YaFa YaFb start u br ptr len tag total ltac:(lia)B' Update)as Effect.
pose proof(YaFX s start u br Tmp Effect)as[L G Other].
assert(CodeU:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof(YMt _ _ u v CodeU Guard)as ->.
assert(Copy:witness_chain(memory u)lo hi root(BranchFrame 15::fs)).
{ apply(YH9 _(memory s)_ lo);try assumption;try lia;intros a A;apply Other;lia. }
assert(Key:forall name w,name<>YaFU ->Ya s name w ->Ya u name w).
{ intros name w D;unfold Ya;rewrite L by exact D;auto. }
destruct(YaFL YxB u z root br lo hi(BranchFrame 15)fs free
ltac:(discriminate) (Key YxB br ltac:(discriminate) (proj1 Bind)) (Key YbJ root ltac:(discriminate)Top)
(Key Ygv(n2w 0)ltac:(discriminate)Mode)ltac:(lia)Cap Copy Save)
as(prev&T&R&M&Gz&Tail&Decrease).
exists prev;rewrite G in Gz.
repeat first[assumption|split|apply QaD.YcJ;[discriminate|]].
Qed.
End Q4Z.

Module Qa0x.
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

Lemma YaFe {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)value:
lookup_code Yi(strlit "rlp_item")args=Some(pc,(ls,rt)) ->
code s=Yi ->evaluate(pc,s)=(Some(panSem.Return value),t) ->
exists tag ptr len total:word 64,value=panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total].
Proof.
intros L C E. unfold lookup_code in L. rewrite item_lookup in L. destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
pose proof E as B. unfold Yh in B. cbn[guestFn_rlp_item body]in B.
destruct(Ya7y _ _ _ _ _ _ C B)as(Guard&Next).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(byte0&u&Read&_).
cbn[eval]in Guard,Read.
destruct(FLOOKUP(locals s) (strlit "len"))as[[[len]| | ]|]eqn:L;try discriminate Guard.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[p]| | ]|]eqn:P;try discriminate Read.
destruct(YaAn s p len C P L _ _ E)as(h&n&tag& -> &_).
eauto 8.
Qed.

Definition YaFf:=match YaCg with Seq _(If _ _ p)=>p|_=>panLang.Skip end.
Theorem YaFg {F} (s t:state 64 F)hp fp sp hi br root fs free:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YxB br ->Ya s YbJ root ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaFf,s)=(None,t) ->
exists parent,Ya t YbJ parent/\ Ya t(strlit "result")br/\
Ya t Ygv(n2w 0) /\ YaL t hp fp sp/\
witness_chain(memory t) (w2n sp)hi parent fs/\
Yon free fs 0<Yon free(BranchFrame 15::fs)0.
Proof.
intros M P O Br T Mode Room Bound Chain E.
destruct(YdU _ _ _ _ _ _ E)as(arr&u&Read&B& ->).
set(start:=set_var(strlit "arr2")arr s)in*.
destruct(Yhk _ _ _ _ _ _ _ B)as(args&pc&ls&rt&value&z&y&A&L&Run&Rest& ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "rlp_item")args=Some(pc,(ls,rt)))in L;rewrite C in L.
set(entry:=set_locals ls(dec_clock start))in*.
destruct(YaFe _ _ _ _ entry z _ L C Run)as(tag&ptr&len&total& ->).
destruct(YaFF _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run)as((Ptrs&_&_) &Frames).
set(after:=set_var YaFT(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals start)z))in*.
assert(Local:forall key w,key<>YaFT ->key<>strlit "arr2" ->Ya s key w ->Ya after key w).
{ intros key w D D' H;unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Bind:YaFY after br ptr len(ValWord tag) (ValWord total)).
{ split;[exact(Local YxB br ltac:(discriminate)ltac:(discriminate)Br)|unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert(Cz:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
change(evaluate(YaFc,after)=(None,y))in Rest.
destruct(YaFd after y br root(w2n sp)hi fs free ptr len _ _ Cz
(Local YbJ root ltac:(discriminate)ltac:(discriminate)T) (Local Ygv(n2w 0)ltac:(discriminate)ltac:(discriminate)Mode)
Bind Room Bound Frames Rest)as(parent&Top&Res&Mode' &Globals&Final&Dec).
exists parent;assert(PtrY:YaL y hp fp sp)by(unfold YaL;rewrite Globals;exact Ptrs).
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Top]]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Res]]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Mode']] |].
split;[exact PtrY|split;assumption].
Qed.
End Qa0x.

Module Qa0y.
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

Lemma YaFh {F} : @Y3z F panLang.Break.
Proof. intros s t r C E;rewrite evaluate_eqn in E;injection E as<- <-;reflexivity. Qed.
Ltac lookup_frame_leaf:=
first[apply YaF3;apply(Yf5 _ Yg5);reflexivity
|apply YaF3;exact YaFh
|apply YaF8;lookup_frame_leaf|apply YaF6;lookup_frame_leaf
|apply YaF7;lookup_frame_leaf|apply YaFA;lookup_frame_leaf].
Lemma YaFi {F} : @frame_call F(strlit "htab_find_leaf").
Proof.
apply(YaFC _[(strlit "t",One);(strlit "key",One)] (Yh guestFn_htab_find_leaf)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_htab_find_leaf body];lookup_frame_leaf.
Qed.
Lemma YaFj {F} : @frame_call F(strlit "memeq").
Proof.
apply(YaFC _[(strlit "a",One);(strlit "b",One);(strlit "n",One)] (Yh guestFn_memeq)One).
- vm_compute;reflexivity.
- apply YaF3;apply(Yf5 _ Yg5);reflexivity.
Qed.
Ltac lookup_frame_calls callee:=
first[lookup_frame_leaf
|apply YaF9;[first[exact callee|exact YaFj]|lookup_frame_calls callee]
|apply YaF8;lookup_frame_calls callee|apply YaF6;lookup_frame_calls callee
|apply YaF7;lookup_frame_calls callee].
Lemma YaFk {F} : @frame_call F(strlit "htab_get").
Proof.
apply(YaFC _[(strlit "t",One);(strlit "key",One)] (Yh guestFn_htab_get) (Comb[One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_htab_get body];lookup_frame_calls(@YaFi F).
Qed.
Theorem YaFl {F} : @frame_call F(strlit "nodedb_lookup").
Proof.
apply(YaFC _[(strlit "db",One);(strlit "hash",One)] (Yh guestFn_nodedb_lookup) (Comb[One;One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_nodedb_lookup body];lookup_frame_calls(@YaFk F).
Qed.
End Qa0y.

Module Qa0z.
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

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Definition YaFm {F} (t:state 64 F)hp fp sp hi br fs:=
exists parent,Ya t YbJ parent/\ Ya t(strlit "result")br/\
Ya t Ygv(n2w 0) /\ YaL t hp fp sp/\ witness_chain(memory t) (w2n sp)hi parent fs.

Lemma YaFn {F} (s t:state 64 F)hp fp sp hi br root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w 15) ->
Ya s YxB br ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaCg,s)=(None,t) ->YaFm t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct(Ya4 _ _ _ _ E)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(YaFf,start)=(None,t))in Test.
assert(Words:Ya start YbJ root/\ Ya start YxB br/\ Ya start Ygv(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].
destruct(YaFg start t hp fp sp hi br root fs 0 M P O B T Md Room Cap Chain Test)
as(parent&H&R&Q&Ptr&Ch&_);exists parent;auto 6.
Qed.

Lemma YaFo {F} (s t:state 64 F)hp fp sp hi br root rv fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w 15) ->
Ya s YxB br ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaFM,s)=(None,t) ->YaFm t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Rv Mode Room Cap Chain E.
destruct(Ya4 _ _ _ _ E)as(u&Child&Tail).
destruct(Ya4 _ _ _ _ Tail)as(v&Occupancy&Cursor).
destruct(YbH s u child_address(Var Local(strlit "result"))_ _
(YaFN s br 15 Br Idx)Rv Child)as(_&_&Other).
destruct(Ybj _ _ _ _ Child)as[L G].
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame 15::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a A;apply Other;intros ->;rewrite Yq in A by lia;lia. }
assert(Tu:Ya u YbJ root)by(unfold Ya;rewrite L;exact Top).
destruct(YaFO u v root(w2n sp)hi _ _ _ Tu Cap Cu Occupancy)as(Lv&Gv&Cv).
apply(YaFn v t hp fp sp hi br root fs);try assumption.
{ eapply YQ;[exact Occupancy|eapply YQ;[exact Child|exact M]]. }
{ unfold YaL;rewrite Gv,G;exact P. }
all:unfold Ya;rewrite Lv,L;assumption.
Qed.

Lemma YaFp {F} (s t:state 64 F)hp fp sp hi br root rv fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=panSem.Word br ->w2n br+176<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaFR,s)=(None,t) ->YaFm t hp fp sp hi br fs.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdU _ _ _ _ _ _ E)as(b&u&Loaded&B& ->).
rewrite(YQj _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdU _ _ _ _ _ _ B)as(i&v&Read&Updates& ->).
assert(T:Ya start YbJ root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YQj start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w 15))start)in Updates.
assert(Words:Ya entry YbJ root/\ Ya entry(strlit "i") (n2w 15) /\
Ya entry YxB br/\ Ya entry(strlit "result")rv/\ Ya entry Ygv(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(T' &I&Br&R&Md).
destruct(YaFo entry v hp fp sp hi br root rv fs M P O T' I Br R Md Room Cap Chain Updates)
as(parent&Top' &Result&Mode' &Ptr&Ch).
exists parent;split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Top']]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Result]]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Mode']]|].
split;assumption.
Qed.

Theorem YaFq {F} (s t:state 64 F)hp fp sp hi br root rv slot fs free:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=panSem.Word br ->w2n br+176<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFR,s)=(None,t) ->
exists top frames mode,Ya t YbJ top/\ Ya t Ygv(n2w mode) /\
YaL t hp fp sp/\ witness_chain(memory t) (w2n sp)hi top frames/\
Yon free frames mode<Yon free(BranchFrame slot::fs)0/\
((slot<15/\ Ya t(strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs/\ mode=2) \/
(slot=15/\ Ya t(strlit "result")br/\ frames=fs/\ mode=0)).
Proof.
intros M P O Top Rv Md Br Room Cap Chain E.
destruct(N.lt_ge_cases slot 15)as[Lt|Last].
- destruct(YaFS s t br root rv(w2n sp)hi slot fs free Lt Top Rv Br Room Cap Chain E)
as(T&S&Mode&G&Ch&Rank).
exists root,(BranchFrame(slot+1)::fs),2;split;[exact T|split;[exact Mode|split]].
+unfold YaL;rewrite G;exact P.
+split;[exact Ch|split;[exact Rank|left;auto 6]].
- assert(Lim:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
assert(slot=15)by lia;subst slot.
destruct(YaFp s t hp fp sp hi br root rv fs M P O Top Rv Md Br Room Cap Chain E)
as(parent&T&Res&Mode&Ptr&Ch).
exists parent,fs,0;split;[exact T|split;[exact Mode|split;[exact Ptr|split;[exact Ch|split]]]].
+apply YaA0.
+right;auto.
Qed.
End Qa0z.

Module Qa10.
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

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import Qa0z Qxq.
Definition YaFr:=match snd Ylq with If _ _(If _ _(If _ _ p))=>p|_=>panLang.Skip end.
Definition YaFs:=match YaFr with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Lemma YaFt {F} (s:state 64 F)root:
Ya s Ygv(n2w 0) ->Ya s YbJ root ->root<>n2w 0 ->
evaluate(snd Ylq,s)=evaluate(YaFr,s).
Proof.
intros M T NZ;cbv[Ylq snd Yh guestFn__decode_witness_node_body body YaFr].
etransitivity;[apply YnV;rewrite(branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply YnV;rewrite(branch_guard _ _ _ _ M);reflexivity|].
apply YnV;rewrite(branch_guard _ _ _ _ T);destruct(bool_decide(root=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity].
Qed.

Lemma YaFu {F} (s t:state 64 F)rv(sp:word 64) :
Ya s(strlit "result")rv ->w2n rv+32<=w2n sp ->
evaluate(YaFs,s)=(None,t) ->
globals t=globals s/\ locals t=locals s/\ Yu2 s t(w2n sp).
Proof.
intros R Room E;cbv[YaFs YaFr Ylq snd Yh guestFn__decode_witness_node_body body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| | ]|]eqn:G end;try discriminate E.
destruct(negb _).
- cbn[eval extra.OPT_MMAP]in G;destruct(FLOOKUP(locals s) (strlit "hash"))as[[[h]| | ]|]eqn:H;try discriminate G.
destruct(YbH s t(increment(strlit "result") (n2w 24)) (Var Local(strlit "hash"))_ h(Ybd s _ rv(n2w 24)R)H E)as(_&_&Other).
destruct(Ybj _ _ _ _ E)as[L Gl];split;[exact Gl|split;[exact L|]].
intros a Above;apply Other;intros ->;rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
- rewrite evaluate_eqn in E;injection E as<-;split;[reflexivity|split;[reflexivity|unfold Yu2;intros;reflexivity]].
Qed.

Lemma YaFv {F} (s t:state 64 F)root p q:
Ya s YbJ root ->memory s(root+n2w 8)%w=Word(n2w 2) ->
evaluate(If(Cmp Equal(panLang.Load One(increment YbJ(n2w 8))) (panLang.Const(n2w 1)))p q,s)=(None,t) ->
evaluate(q,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
rewrite(Ybd s _ _(n2w 8)Top)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.

Theorem YaFw {F} (s t:state 64 F)hp fp sp hi br root rv slot fs free:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=panSem.Word br ->w2n br+176<=w2n sp ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd Ylq,s)=(None,t) ->
exists top frames mode,Ya t YbJ top/\ Ya t Ygv(n2w mode) /\
YaL t hp fp sp/\ witness_chain(memory t) (w2n sp)hi top frames/\
Yon free frames mode<Yon free(BranchFrame slot::fs)0/\
((slot<15/\ Ya t(strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs/\ mode=2) \/
(slot=15/\ Ya t(strlit "result")br/\ frames=fs/\ mode=0)).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(YaFt s root Md Top(proj1 Chain))in E.
destruct(YdU _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFu start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbJ root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YaFv z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).
destruct(YaFq z u hp fp sp hi br root rv slot fs free
(YQ _ _ _ _ Update M)Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R)
(Words Ygv(n2w 0)ltac:(discriminate)Md)ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)
as(newtop&frames&mode&T&Mode&P&C&Rank&Next).
exists newtop,frames,mode;split;[apply YcJ;[discriminate|exact T]|split;[apply YcJ;[discriminate|exact Mode]|]].
split;[exact P|split;[exact C|split;[exact Rank|]]].
destruct Next as[(Lt&Slot&Fs&Md2)|(Last&Result&Fs&Md0)].
- left;split;[exact Lt|split;[apply YcJ;[discriminate|exact Slot]|auto]].
- right;split;[exact Last|split;[apply YcJ;[discriminate|exact Result]|auto]].
Qed.
End Qa10.
