From Candidate Require Import ProofBatch0000.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.string Require string.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Stdlib Require List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module Qa07.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Local Opaque Yi guestAst.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI QaR.
Import List.
Import ListNotations.
  Section BoundedWalk.
Context {F:Type} (p:prog 64) (frame:N ->state 64 F) (size:N).
Local Definition visit i k:=evaluate(p,set_clock k(frame i)).
Variable(advance:forall i k r t,i<size ->visit i k= (r,t) ->r<>Some panSem.TimeOut ->k<=1+clock t \/exists j,j<size/\ 0<k/\ visit j(k-1) = (r,t)).
Lemma Ya4l k i r t:i<size ->visit i k=(r,t) ->r<>Some panSem.TimeOut ->exists path:list N,List.NoDup path/\ (forall j,List.In j path ->j<size/\ exists h,h<=k/\ visit j h=(r,t)) /\ k<=1+N.of_nat(List.length path)+clock t.
Proof.
revert i. induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros i small run good. destruct(advance i k r t small run good)as[stop|(j&fit&pos&next)].
- exists[];split; [constructor|]. split; [intros x H;inversion H|exact stop].
- destruct(IH(k-1)ltac:(lia)j fit next good)as(xs&unique&seen&cost).
exists(i::xs);split.
+constructor; [|exact unique]. intro repeat. destruct(seen i repeat)as[_(h&earlier&again)].
apply good. eapply(Ya4S p(set_clock k(frame i))h r t); [cbn;lia|exact run|exact again].
+split.
*intros x[<-|in_xs]; [split; [exact small|exists k;split; [lia|exact run]]|].
destruct(seen x in_xs)as[fitx(h&earlier&again)]. split; [exact fitx|exists h;split; [lia|exact again]].
*cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Theorem Ya4m k i r t:i<size ->visit i k=(r,t) ->r<>Some panSem.TimeOut ->k<=1+size+clock t.
Proof.
intros small run good. destruct(Ya4l k i r t small run good)as(xs&unique&seen&cost).
set(all:=List.map N.of_nat(List.seq 0(N.to_nat size))).
assert(inc:List.incl xs all).
{ intros j present. destruct(seen j present)as[fit _]. unfold all.
apply List.in_map_iff;exists(N.to_nat j);split; [apply N2Nat.id|].
apply List.in_seq. lia. }
pose proof(List.NoDup_incl_length unique inc)as count.
unfold all in count;rewrite List.length_map,List.length_seq in count;lia.
Qed.
End BoundedWalk.
End Qa07.
Module Qah.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import Qke.
Local Opaque Yi guestAst.
Import QQ.
Import SourceSemantics.
Import HostMemory.
Import QA5.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Lemma Ya4n {F} p n: @YSP F p n -> @YD4 F p n.
Proof. intros B s[C D];exact(B _ C). Qed.
Definition Ya4o:=1+(742+553402322211420766820+Ya4P+8).
Lemma YQ {F} ds(s t:state 64 F) :evaluate_decls s ds=Some t ->memaddrs t=memaddrs s.
Proof. revert s t;induction ds as[|d ds IH];intros s t E.
- injection E as<-;reflexivity.
- destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end] =>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
End Qah.
Module Qm5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import QcW.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import QbR.
Local Opaque Yi guestAst.
Import QQ.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI QaR QB3.
Import Qa07.
Definition YN7 {F} (m:YoJ) :=forall f b,FLOOKUP m f=Some b -> @Y6V F f b.
Theorem Ya4p {F} (project:word 64 ->N)i g body limit b n(YGP:forall w stride,project w<limit ->limit+(stride-1)<dimword 64 ->project(w+n2w stride)%w=project w+stride) (taken:forall(s:state 64 F)w,eval s g=Some(ValWord w) ->w<>n2w 0 ->exists idx,Ya s i idx/\ project idx<limit) : @YtV F body b ->Ya1s i limit body b=Some n -> @YtV F(While g body)n.
Proof.
intros B check. unfold Ya1s in check. destruct(counter_effect i body)as[stride|]eqn:D; [|discriminate check].
destruct(N.ltb_spec 0 stride); [|discriminate check]. destruct(N.ltb_spec(limit+(stride-1)) (dimword 64)); [|discriminate check].
injection check as<-. intros s r t M E good.
assert(bound:forall(s:state 64 F),mapped s ->evaluate(While g body,s)=(r,t) ->clock s<=(1+b)*visits limit stride(Yva project s i)+clock t).
{ intro st. remember(visits limit stride(Yva project st i))as rank eqn:R;revert st R.
induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros st R mapped_st run. rewrite evaluate_eqn in run;cbn[evaluate_body]in run;rewrite fix_clock_evaluate in run.
destruct(eval st g)as[[[v]|xs|nm xs]|]eqn:G;try solve[injection run as<- <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb]in run; [injection run as<- <-;lia|].
destruct(clock st=? 0)eqn:C; [apply N.eqb_eq in C;lia|]. apply N.eqb_neq in C.
destruct(taken _ _ G ltac:(intro zero;apply(proj2(bool_decide_spec _))in zero;congruence))as[idx[V L]].
rewrite(Yxd project _ _ _ V),Ya0H in R by assumption.
destruct(evaluate(body,dec_clock st))as[o u]eqn:A.
assert(ok:o<>Some panSem.TimeOut)by(intros ->;injection run as<- _;contradiction).
pose proof(B(dec_clock st)o u mapped_st A ok)as cost. cbn[clock dec_clock set_clock]in cost.
pose proof(Yp1 i body stride D(dec_clock st)idx V)as delta. rewrite A in delta.
destruct o as[res|]; [destruct res;cbn[Yvy]in delta;try contradiction;injection run as<- <-;nia|].
pose proof(Yxd project _ _ _ delta)as J. rewrite YGP in J by assumption.
specialize(IH(visits limit stride(Yva project u i))ltac:(rewrite J;lia)u eq_refl(YI _ _ _ _ A mapped_st)run). rewrite J in IH. nia. }
eapply N.le_trans; [exact(bound _ M E)|]. apply N.add_le_mono_r,N.mul_le_mono_l.
unfold visits;apply N.Div0.div_le_mono;lia.
Qed.
Lemma Ya4q {F} i rhs body b n: @YtV F body b ->Ya1s i(Ya1q rhs)body b=Some n -> @YtV F(While(Cmp Lower(Var Local i)rhs)body)n.
Proof.
apply(Ya4p w2n).
- intros w stride lt safe. unfold word_add. rewrite !w2n_n2w.
rewrite(N.mod_small stride(dimword 64))by lia. rewrite N.mod_small by lia;reflexivity.
- intros st w G nz. destruct(lower_true _ _ _ _ G nz)as[idx[upper[V[U L]]]].
exists idx;split; [exact V|pose proof(Ya1r _ _ _ U);lia].
Qed.
Lemma Ya4r {F} i rhs body b n: @YtV F body b ->Ya1s i(Y83 rhs)body b=Some n -> @YtV F(While(Cmp Less(Var Local i)rhs)body)n.
Proof.
apply(Ya4p YeQ); [intros w stride lt safe;exact(YO0 w stride _ lt safe)|].
intros st w;apply Ya0S.
Qed.
Lemma Ya4s {F} g l h x y: @YtV F l x -> @YtV F h y -> @YtV F(If g l h) (N.max x y).
Proof.
intros L H s r t M E good. rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[injection E as<- <-;lia].
destruct(negb _); [specialize(L _ _ _ M E good)|specialize(H _ _ _ M E good)];lia.
Qed.
Local Opaque Ya1U source_cost.
Theorem Ya4t {F} m(sound: @YN7 F m)p n:summarize m p=Some n -> @YtV F p n.
Proof.
revert p n. fix IH 1. intros p bound check. destruct p;cbn[summarize]in check.
all:match type of check with context[Ya1U ?q] =>destruct(Ya1U q)as[special|]eqn:price; [injection check as<-;apply Ya4R;intros st C;exact(Ya1V _ _ price st(proj1 C))|]end.
all:try solve[apply Ya4R;intros s _;exact(YFc _ _ check s)].
- apply Ya4f,IH;exact check.
- destruct(summarize m p1)as[x|]eqn:X; [|discriminate check].
destruct(summarize m p2)as[y|]eqn:Y; [|discriminate check].
injection check as<-;apply Ya4e; [apply IH;exact X|apply IH;exact Y].
- destruct(summarize m p1)as[x|]eqn:X; [|discriminate check].
destruct(summarize m p2)as[y|]eqn:Y; [|discriminate check].
injection check as<-;apply Ya4s; [apply IH;exact X|apply IH;exact Y].
- destruct e;try discriminate check. destruct c;try discriminate check;destruct e1;try discriminate check;destruct v;try discriminate check;destruct(summarize m p)as[b|]eqn:B;try discriminate check.
all:first[eapply Ya4r|eapply Ya4q]; [apply IH;exact B|exact check].
- destruct(FLOOKUP m m0)as[b|]eqn:B.
+destruct o as[[dest[[tag[slot h]]|]]|].
*destruct(summarize m h)as[k|]eqn:K; [|discriminate check].
injection check as<-. apply Ya4j; [exact(sound _ _ B)|].
apply IH;exact K.
*injection check as<-. apply Ya4i; [exact Logic.I|exact(sound _ _ B)].
*injection check as<-. apply Ya4i; [exact Logic.I|exact(sound _ _ B)].
+destruct o as[[dest[[tag[slot h]]|]]|];discriminate check.
- match type of check with context[FLOOKUP m ?called] =>destruct(FLOOKUP m called)as[b|]eqn:B end; [|discriminate check].
destruct(summarize m p)as[k|]eqn:K; [|discriminate check]. injection check as<-.
apply Ya4h; [exact(sound _ _ B)|apply IH;exact K].
Qed.
Lemma Ya4u {F} m f: @YN7 F m -> @YN7 F(Ya1y m f).
Proof.
intro S. unfold Ya1y. destruct(FLOOKUP m f); [exact S|].
destruct(FLOOKUP Yi f)as[[params[body ret]]|]eqn:L; [|exact S].
destruct(summarize m body)eqn:B; [|exact S]. intros g price E. rewrite FLOOKUP_UPDATE in E.
destruct(decide _)as[->|other].
- injection E as<-. exact(Ya4g _ _ _ _ _ L(Ya4t _ S _ _ B)).
- exact(S _ _ E).
Qed.
Lemma Ya4v {F} ds m: @YN7 F m -> @YN7 F(Ya20 m ds).
Proof.
revert m;induction ds as[|d ds IH];intros m S; [exact S|].
apply IH;destruct d;try exact S. apply Ya4u;exact S.
Qed.
Lemma Ya4w {F} (m:YoJ)f n: @YN7 F m -> @Y6V F f n -> @YN7 F(m|+ (f,n)).
Proof.
intros S P g k E. rewrite FLOOKUP_UPDATE in E. destruct(decide _)as[->|neq].
- injection E as<-;exact P.
- exact(S _ _ E).
Qed.
Lemma Ya4x {F} m: @Ya3F F m -> @YN7 F m.
Proof. intros S f b E;apply Ya4k;exact(S f b E). Qed.
End Qm5.
Module Q0D.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN.
Import QaY.
Local Opaque Yi guestAst.
Import Classical.
Import alignment.
Import SourceSemantics Parameters.
Import QfA Qt7 QQ QbR.
Definition Ya4y:=Op Add[local_arg "a";local_arg "i"].
Definition probe(byte:bool) :=if byte then LoadByte Ya4y else panLang.Load One Ya4y.
Definition Ya4z byte rhs yes no:=If(Cmp NotEqual(probe byte)rhs)yes no.
Lemma Ya50 {F} (s:state 64 F)v:eval s Ya4y=Some v ->exists base idx,Ya s(strlit "a")base/\ Ya s(strlit "i")idx/\ v=ValWord(base+idx)%w.
Proof.
cbn[Ya4y local_arg eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s) (strlit "a"))as[[[base]|fs|nm fs]|]eqn:B, (FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate.
intro E. change(Some(ValWord(base+(idx+n2w 0))%w) =Some v)in E. rewrite(proj1 WORD_ADD_0)in E.
injection E as<-. exists base,idx;repeat split;assumption.
Qed.
Lemma Ya51 {F} (s:state 64 F)base idx:Ya s(strlit "a")base ->Ya s(strlit "i")idx ->eval s Ya4y=Some(ValWord(base+idx)%w).
Proof. intros B I. cbn[Ya4y local_arg eval extra.OPT_MMAP]. rewrite B,I.
change(Some(ValWord(base+(idx+n2w 0))%w) =Some(ValWord(base+idx)%w)).
now rewrite(proj1 WORD_ADD_0).
Qed.
Lemma Ya52 {F} byte(s:state 64 F)v:memaddrs s=ordinaryDomain ->eval s(probe byte) =Some v ->exists w,eval s Ya4y=Some(ValWord w) /\ YJG w.
Proof.
intros M. destruct byte;cbn[probe eval is_wf_shape];destruct(eval s Ya4y)as[[[w]|fs|nm fs]|]eqn:A;try discriminate.
- unfold mem_load_byte. destruct(memory s(byte_align w)).
destruct(classical_dec _)as[D|]; [|discriminate]. intros _.
exists w;split; [reflexivity|]. apply Ya24;now rewrite<- M.
- unfold mem_load;cbn[mem_load_f]. destruct(classical_dec _)as[D|]; [|discriminate].
intro E. exists w;split; [reflexivity|]. rewrite M in D. destruct(YCD _ D);unfold YJG;lia.
Qed.
Definition Ya53 {F} (s:state 64 F)d:=match eval s Ya4y with|Some(Val(Word w)) =>Yxq w d|_=>0 end.
Lemma Ya54 {F} byte rhs yes no rest d(s t:state 64 F)r:let body:=Seq(Ya4z byte rhs yes no)rest in counter_effect(strlit "a")body=Some 0 ->counter_effect(strlit "i")body=Some d ->0<d<=32 ->memaddrs s=ordinaryDomain ->evaluate(body,s)=(r,t) -> (r=None \/r=Some panSem.Continue) ->r=None/\ Ya53 t d<Ya53 s d.
Proof.
intros body frame delta small M E active.
assert(success:exists v,eval s(probe byte) =Some v).
{ unfold body in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Ya4z _ _ _ _))in E;cbn[Ya4z evaluate_body eval]in E.
destruct(eval s(probe byte))as[v|]eqn:P; [eauto|].
destruct active as[->| ->];discriminate E. }
destruct success as[v V];destruct(Ya52 _ _ _ M V)as[w[A ok]].
destruct(Ya50 _ _ A)as[base[idx[B[I eq]]]]. injection eq as ->.
pose proof(Yp1 _ _ _ delta s idx I)as J. rewrite E in J.
destruct active as[->| ->]; [|contradiction]. split; [reflexivity|].
pose proof(Yp1 _ _ _ frame s base B)as K. rewrite E,(proj1 WORD_ADD_0)in K.
unfold Ya53;rewrite(Ya51 _ _ _ B I),(Ya51 _ _ _ K J),WORD_ADD_ASSOC.
now apply Ya25.
Qed.
Definition Ya55 d body:=match body with|Seq(If(Cmp NotEqual(panLang.Load One addr)rhs)l r)q|Seq(If(Cmp NotEqual(LoadByte addr)rhs)l r)q=>addr=Ya4y|_=>False end/\ counter_effect(strlit "a")body=Some 0/\ counter_effect(strlit "i")body=Some d/\ 0<d<=32/\ source_cost body=Some 0.
Lemma Ya56 {F} body d(s t:state 64 F)r:Ya55 d body ->memaddrs s=ordinaryDomain ->evaluate(body,s)=(r,t) -> (r=None \/r=Some panSem.Continue) ->r=None/\ Ya53 t d<Ya53 s d.
Proof.
intros[head[frame[delta[small free]]]]. destruct body;try contradiction.
destruct body1;try contradiction. destruct e;try contradiction. destruct c;try contradiction.
destruct e1;try contradiction.
- destruct s0;try contradiction. subst. exact(Ya54 false _ _ _ _ d s t r frame delta small).
- subst. exact(Ya54 true _ _ _ _ d s t r frame delta small).
Qed.
Theorem Ya57 {F} g body d:Ya55 d body -> @Ya2I F(While g body) (Yj3 d).
Proof.
intros check s domain.
assert(cost:forall(s:state 64 F),memaddrs s=ordinaryDomain ->clock s<=1+Ya53 s d+clock(snd(evaluate(While g body,s)))).
{ intros u. remember(Ya53 u d)as n eqn:R;revert u R.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros u ->D. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(eval u g)as[[[w]|fs|nm fs]|];try(cbn[snd];lia).
destruct(negb _); [|cbn[snd];lia]. destruct(clock u=? 0)eqn:clk; [apply N.eqb_eq in clk;lia|].
apply N.eqb_neq in clk. pose proof(YFc body 0(proj2(proj2(proj2(proj2 check)))) (dec_clock u))as B.
destruct(evaluate(body,dec_clock u))as[[r|]t]eqn:E;cbn[snd clock dec_clock set_clock]in B.
- destruct r;try(cbn[snd];lia).
destruct(Ya56 _ _(dec_clock u)_ _ check D E(or_intror eq_refl))as[X _];discriminate X.
- destruct(Ya56 _ _(dec_clock u)_ _ check D E(or_introl eq_refl))as[_ step].
change(Ya53(dec_clock u)d)with(Ya53 u d)in step.
specialize(IH _ step t eq_refl(eq_trans(proj1(evaluate_invariants _ _ _ _ E))D)). lia. }
eapply N.le_trans; [exact(cost _ domain)|]. apply N.add_le_mono_r,N.add_le_mono_l.
unfold Ya53. destruct(eval s Ya4y)as[[[w]|fs|nm fs]|];try lia. unfold Yxq.
apply N.Div0.div_le_mono;lia.
Qed.
Fixpoint compare_tree p:option N:=match p with|Dec _ _ _ b=>compare_tree b|Seq l r=>Yyj N.add(compare_tree l) (compare_tree r) |If _ l r=>Yyj N.max(compare_tree l) (compare_tree r) |While _ body=>option_map Yj3(counter_effect(strlit "i")body) |_=>source_cost p end.
Fixpoint compare_checks(p:prog 64) :Prop:=match p with|Dec _ _ _ b=>compare_checks b|Seq l r|If _ l r=>compare_checks l/\ compare_checks r|While _ b=>match counter_effect(strlit "i")b with Some d=>Ya55 d b|None=>False end|_=>True end.
Lemma Ya58 {F} p n:compare_checks p ->compare_tree p=Some n -> @YD4 F p n.
Proof.
revert n;induction p;intros n checks price;cbn[compare_tree]in price;try solve[match goal with|- YD4 ?p _=>intros st M;exact(YFc p _ price st)end].
- apply Ya39,IHp;assumption.
- destruct checks as[L R]. destruct(compare_tree p1)as[a|]eqn:A, (compare_tree p2)as[b|]eqn:B;try discriminate price.
injection price as<-. apply Ya38; [apply IHp1|apply IHp2];auto.
- destruct checks as[L R]. destruct(compare_tree p1)as[a|]eqn:A, (compare_tree p2)as[b|]eqn:B;try discriminate price.
injection price as<-. apply Ya3G; [apply IHp1|apply IHp2];auto.
- cbn[compare_checks]in checks. destruct(counter_effect _ p)as[d|]eqn:D;try discriminate price.
injection price as<-;intros s M;exact(Ya57 e p d checks s(proj2 M)).
Qed.
Definition memeq:=Yh guestFn_memeq.
Example memeq_checks:compare_checks memeq.
Proof. vm_compute;repeat split;discriminate||reflexivity. Qed.
Example Ya59:compare_tree memeq=Some 39853227350.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Example Ya5A:FLOOKUP Yi(strlit "memeq") =Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(memeq,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ya5B {F} : @Ya35 F(strlit "memeq")39853227350.
Proof. exact(Ya36 _ _ _ _ _ Ya5A(Ya58 _ _ memeq_checks Ya59)). Qed.
End Q0D.
Module Q7n.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import QcW.
Import Ast.
Import string.
Import panProps.
Import QT QN QpE Qt1.
Import QaY QBV.
Local Opaque Yi guestAst.
Import QQ Qa02.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QaR.
Import Qa07 Qah.
Import QdL Q0D QfA.
Definition acts {F} key(p:prog 64) (f:word 64 ->word 64) :=forall(s:state 64 F)w,Ya s key w ->let '(r,t) :=evaluate(p,s)in Yvy key(f w)r t.
Lemma Ya5C {F} key p d:counter_effect key p=Some d -> @acts F key p(fun w=> (w+n2w d)%w).
Proof. exact(Yp1 key p d). Qed.
Lemma Ya5D {F} key p:counter_effect key p=Some 0 -> @acts F key p(fun w=>w).
Proof. intros C s w W. pose proof(Yp1 key p _ C s w W)as H.
now rewrite(proj1 WORD_ADD_0)in H. Qed.
Lemma Ya5E {F} key name sh e p f:key<>name -> @acts F key p f -> @acts F key(Dec name sh e p)f.
Proof.
intros diff A s w W. rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|]; [|exact Logic.I]. destruct(bool_decide _); [|exact Logic.I].
set(entry:=set_locals _ s). assert(V:Ya entry key w).
{ unfold entry,Ya;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
specialize(A entry w V). destruct(evaluate(p,entry))as[[r|]t]; [destruct r;exact Logic.I||contradiction|].
unfold Yvy,Ya in*;cbn[locals set_locals]. rewrite FLOOKUP_pan_res_var_thm. destruct(decide _);congruence.
Qed.
Lemma Ya5F {F} key p q f h: @acts F key p f -> @acts F key q h -> @acts F key(Seq p q) (fun w=>h(f w)).
Proof.
intros P Q s w W. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
specialize(P _ _ W). destruct(evaluate(p,s))as[[r|]t]; [destruct r;exact Logic.I||contradiction|exact(Q _ _ P)].
Qed.
Lemma Ya5G {F} key g p q f: @acts F key p f -> @acts F key q f -> @acts F key(If g p q)f.
Proof.
intros P Q s w W. rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s g)as[[[u]|xs|nm xs]|];try exact Logic.I. destruct(negb _); [exact(P _ _ W)|exact(Q _ _ W)].
Qed.
Definition Ya5H:=Cmp Lower(local_arg "i") (local_arg "key_len").
Definition YHk:=scan_body guestFn_htab_first_diff.
Definition Ya5I:=Cmp Less(local_arg "j") (Const(n2w 8)).
Definition bit_body:=match first_loop YHk with Some(_,p) =>p|_=>panLang.Skip end.
Definition Ya5J:=Op Xor[probe true;LoadByte(Op Add[local_arg "b";local_arg "i"])].
Definition branch_guard:=Cmp NotEqual(local_arg "x") (Const(n2w 0)).
Definition Ya5K:=Dec(strlit "j")One(Const(n2w 0)) (While Ya5I bit_body).
Definition Ya5L:=Assign Local(strlit "i") (increment(strlit "i") (n2w 1)).
Example diff_structure:YHk=Dec(strlit "x")One Ya5J(Seq(If branch_guard Ya5K panLang.Skip)Ya5L).
Proof. reflexivity. Qed.
Lemma Ya5M {F} (s t:state 64 F) :evaluate(bit_body,s)<>(Some panSem.Break,t).
Proof.
intro E. let literal:=eval cbv[bit_body first_loop YHk scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(If ?g ?yes ?no,s)] =>rewrite(evaluate_eqn(If g yes no))in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[v]|xs|nm xs]|]end;try discriminate E.
destruct(negb _); [rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s _); [destruct(_<=? _)|];discriminate E|].
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _); [destruct(is_valid_value _ _ _ _)|];discriminate E.
Qed.
Lemma Ya5N {F} key:key<>strlit "j" ->counter_effect key bit_body=Some 0 -> @acts F key Ya5K(fun w=>w).
Proof. intros diff stable;apply Ya5E; [exact diff|]. exact(Ya3W key Ya5I bit_body stable Ya5M). Qed.
Lemma Ya5O {F} key f:key<>strlit "x" ->key<>strlit "j" ->counter_effect key bit_body=Some 0 -> @acts F key Ya5L f -> @acts F key YHk f.
Proof.
intros dx dj stable advance. rewrite diff_structure;apply Ya5E; [exact dx|].
apply(Ya5F key _ _(fun w=>w)f); [apply Ya5G; [apply Ya5N;assumption|apply Ya5D;reflexivity]|exact advance].
Qed.
Lemma Ya5P {F} : @YD4 F Ya5K 8.
Proof.
intros s M. unfold Ya5K. apply Ya19 with(w:=n2w 0); [reflexivity|]. cbv zeta.
set(entry:=set_locals _ s).
assert(I:Ya0G entry(strlit "j")=0).
{ apply(Ya0I entry _(n2w 0));unfold Ya,entry;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Ya0p(strlit "j") (n2w 8)bit_body 1 0 eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)entry ltac:(rewrite I;vm_compute;reflexivity))as B.
rewrite I in B;exact B.
Qed.
Lemma Ya5Q {F} : @YD4 F YHk 8.
Proof.
rewrite diff_structure;apply Ya39. change 8 with(N.max 8 0+0).
apply Ya38; [apply Ya3G; [exact Ya5P|]|];apply Ya4n,Ya2w;reflexivity.
Qed.
Lemma Ya5R {F} (s t:state 64 F)r:memaddrs s=ordinaryDomain ->evaluate(YHk,s)=(r,t) -> (r=None \/r=Some panSem.Continue) ->r=None/\ Ya53 t 1<Ya53 s 1.
Proof.
intros D run active.
assert(success:exists v,eval s(probe true)=Some v).
{ rewrite diff_structure,evaluate_eqn in run;cbn[evaluate_body]in run.
change(eval s Ya5J)with(eval s(Op Xor[probe true;LoadByte(Op Add[local_arg "b";local_arg "i"])]))in run.
cbn[eval extra.OPT_MMAP]in run.
destruct(eval s(probe true))as[v|]eqn:R; [eauto|]. destruct active as[->| ->];discriminate run. }
destruct success as[v P]. destruct(Ya52 true s v D P)as[addr[A ok]].
destruct(Ya50 _ _ A)as(base&idx&V&I&W). injection W as ->.
pose proof(Ya5O(F:=F) (strlit "a") (fun w=>w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5D(strlit "a")Ya5L eq_refl)s base V)as K.
pose proof(Ya5O(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5C(strlit "i")Ya5L 1 eq_refl)s idx I)as J.
rewrite run in K,J. destruct active as[->| ->]; [|contradiction]. split; [reflexivity|].
unfold Ya53. rewrite(Ya51 _ _ _ V I),(Ya51 _ _ _ K J),WORD_ADD_ASSOC.
apply Ya25; [lia|exact ok].
Qed.
Definition Ya5S:=9*Yj3 1.
Theorem Ya5T {F} : @YD4 F(While Ya5H YHk)Ya5S.
Proof.
intros s M. assert(by_rank:forall st:state 64 F,mapped st ->clock st<=9*(1+Ya53 st 1)+clock(snd(evaluate(While Ya5H YHk,st)))).
{ intro st. remember(Ya53 st 1)as n eqn:R;revert st R. induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros st ->dom. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(eval st Ya5H)as[[[w]|xs|nm xs]|];try(cbn[snd];lia).
destruct(negb _); [|cbn[snd];lia]. destruct(clock st=? 0)eqn:C; [apply N.eqb_eq in C;lia|]. apply N.eqb_neq in C.
pose proof(Ya5Q(dec_clock st)dom)as B.
destruct(evaluate(YHk,dec_clock st))as[[o|]t]eqn:A;cbn[clock dec_clock set_clock snd]in B.
- destruct o;try solve[cbn[snd];lia]. destruct(Ya5R(dec_clock st)_ _(proj2 dom)A(or_intror eq_refl))as[bad _];discriminate bad.
- destruct(Ya5R(dec_clock st)_ _(proj2 dom)A(or_introl eq_refl))as[_ less].
change(Ya53(dec_clock st)1)with(Ya53 st 1)in less.
specialize(IH _ less t eq_refl(YI _ _ _ _ A dom));lia. }
eapply N.le_trans; [exact(by_rank _ M)|]. apply N.add_le_mono_r,N.mul_le_mono_l. unfold Yj3,Ya53.
destruct(eval s Ya4y)as[[[w]|xs|nm xs]|];try lia. unfold Yxq;rewrite !N.div_1_r;lia.
Qed.
Theorem Ya5U {F} : @YD4 F(Yh guestFn_htab_first_diff)Ya5S.
Proof.
apply Ya39. replace Ya5S with(Ya5S+0)by lia.
apply Ya38; [exact Ya5T|apply Ya4n,Ya2w;reflexivity].
Qed.
End Q7n.
Module Qdx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU Q7n QdL.
Open Scope N_scope.
Fixpoint break_free(p:prog 64) :bool:=match p with|Assign _ _ _|panLang.Skip|Store _ _|panLang.Return _|Raise _ _|Call(Some(None,None))_ _=>true|Seq a b|If _ a b=>break_free a&&break_free b|Dec _ _ _ b|DecCall _ _ _ _ b=>break_free b|_=>false end.
Lemma break_free_sound {F} p:break_free p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros ok st t E;try discriminate ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(IHp ok _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];discriminate E.
- destruct(eval st e)as[[[w]|fs|nm fs]|],(eval st e0);try discriminate E;destruct(mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:U.
+injection E as -> ->;exact(IHp1 A _ _ U).
+exact(IHp2 B _ _ E).
- apply Bool.andb_true_iff in ok as[A B];destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct o as[[[dest|][handler|]]|];try discriminate ok.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E;destruct(negb _);discriminate E.
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:B;injection E as ->_;exact(IHp ok _ _ B).
- destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_&&_)%bool;discriminate E.
- destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma Ya5V {F} key dst fn args:key<>dst -> @acts F key(Call(Some(Some(Local,dst),None))fn args) (fun w=>w).
Proof.
intros diff s w W;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|exact Logic.I];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|exact Logic.I].
destruct(clock s=?0);[exact Logic.I|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try exact Logic.I.
destruct(negb _);[exact Logic.I|];destruct(is_valid_value _ _ _ _);[|exact Logic.I].
unfold Yvy,Ya;cbn[locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ya5W {F} key dst sh fn args p f:key<>dst -> @acts F key p f -> @acts F key(DecCall dst sh fn args p)f.
Proof.
intros diff A s w W;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|exact Logic.I];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|exact Logic.I].
destruct(clock s=?0);[exact Logic.I|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try exact Logic.I.
destruct(_&&_)%bool;[|exact Logic.I]. set(entry:=set_var _ _ _).
assert(V:Ya entry key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
specialize(A entry w V). destruct(evaluate(p,entry))as[[r|]z];[destruct r;exact A|].
unfold Yvy,Ya in*;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Fixpoint nested_stride key(p:prog 64) :option N:=match p with|Seq a b=>match nested_stride key a,nested_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end|If _ a b=>match nested_stride key a,nested_stride key b with|Some x,Some y=>if x=?y then Some x else None|_,_=>None end|Dec name _ _ q|DecCall name _ _ _ q=>if decide(key=name)then None else nested_stride key q|Call(Some(Some(Local,name),None))_ _=>if decide(key=name)then None else Some 0|Call(Some(None,None))_ _=>Some 0|Call _ _ _=>None|While _ b=>if break_free b then match counter_effect key b with Some 0=>Some 0|_=>None end else None|_=>counter_effect key p end.
Lemma Yhx {F} key p d:nested_stride key p=Some d -> @acts F key p(fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve[apply Ya5C;exact C].
- cbn[nested_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5E;auto.
- cbn[nested_stride]in C;destruct(nested_stride key p1)as[n|]eqn:A, (nested_stride key p2)as[k|]eqn:B;try discriminate C;injection C as<-.
set(f:=fun w:word 64=>(w+n2w n)%w);set(g:=fun w:word 64=>(w+n2w k)%w).
replace(fun w:word 64=>(w+n2w(n+k))%w)with(fun w=>g(f w))by(apply functional_extensionality;intro w;unfold f,g;rewrite<- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply Ya5F;[apply IHp1|apply IHp2];reflexivity.
- cbn[nested_stride]in C;destruct(nested_stride key p1)as[n|],(nested_stride key p2)as[k|];try discriminate C.
destruct(N.eqb_spec n k)as[<-|];[|discriminate C];injection C as<-;apply Ya5G;[apply IHp1|apply IHp2];reflexivity.
- cbn[nested_stride]in C;destruct(break_free p)eqn:B;[|discriminate C];destruct(counter_effect key p)as[[|k]|]eqn:A;try discriminate C;injection C as<-.
replace(fun w:word 64=>(w+n2w 0)%w)with(fun w:word 64=>w)by(apply functional_extensionality;intro;rewrite(proj1 WORD_ADD_0);reflexivity).
exact(Ya3W key e p A(break_free_sound p B)).
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+cbn[nested_stride]in C;destruct(decide(key=name));[discriminate C|].
injection C as<-. intros st w W;rewrite(proj1 WORD_ADD_0);exact(Ya5V _ _ _ _ n st w W).
+apply Ya5C;exact C.
- cbn[nested_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5W;auto.
Qed.
End Qdx.
Module Qqb.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
  Lemma Ya5X {F} g body(inv:state 64 F ->N ->Prop)charge(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->clock s<=charge+clock u/\ match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m|_=>0<n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->clock s<=charge*n+clock t.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb]in E;[injection E as<- <-;lia|].
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step s n v res u I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[spent next].
destruct res as[res|];[destruct res|];try solve[injection E as<- <-;nia].
all:destruct next as(m&smaller&next);pose proof(IH _ smaller u r t next E good);nia.
Qed.
End Qqb.
Module Qxt.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.
  Definition YDV(remaining header payload:word 64) :=0<w2n header+w2n payload/\ w2n header+w2n payload<=w2n remaining.
Lemma Ya5Y(remaining:word 64) :remaining<>n2w 0 ->YDV remaining(n2w 0) (n2w 1).
Proof.
intro nz;unfold YDV. change(0<1/\ 1<=w2n remaining).
destruct(w2n remaining)eqn:E;[exfalso;apply nz;rewrite<-(n2w_w2n remaining),E;reflexivity|lia].
Qed.
Lemma Ya5Z(remaining width payload:word 64) :remaining<>n2w 0 ->w2n width<=w2n(remaining-n2w 1)%w ->w2n payload<=w2n(remaining-n2w 1-width)%w ->YDV remaining(n2w 1+width)%w payload.
Proof.
intros nz Hwidth Hpayload. pose proof(Ya5Y remaining nz)as H.
change(0<1/\ 1<=w2n remaining)in H.
assert(D:w2n(remaining-n2w 1)%w=w2n remaining-1).
{ rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact(proj2 H)]. }
rewrite word_sub_w2n in Hpayload by(apply WORD_LS;exact Hwidth).
rewrite D in Hwidth,Hpayload. unfold YDV,word_add;rewrite w2n_n2w.
change(w2n(n2w 1:word 64))with 1.
rewrite N.mod_small by(pose proof(w2n_lt remaining);lia);lia.
Qed.
Lemma Ya5a(remaining payload:word 64) :remaining<>n2w 0 ->w2n payload<=w2n(remaining-n2w 1)%w ->YDV remaining(n2w 1)payload.
Proof. intros nz bound. pose proof(Ya5Z remaining(n2w 0)payload nz)as H.
rewrite WORD_SUB_RZERO in H;apply H;[apply N.le_0_l|exact bound]. Qed.
End Qxt.
Module QAa.
Import Base Classical.
Import words.
Import lemmas.
Import list.
Import panSem.
Import Qxt.
Open Scope N_scope.
Definition Ymj(base x:word 64) :=w2n(x-base)%w.
Lemma cursor_advance base start finish(d:word 64) :Ymj base start<=Ymj base finish ->w2n d<=w2n(finish-start)%w ->Ymj base(start+d)%w=Ymj base start+w2n d.
Proof.
unfold Ymj;intros Le D.
replace(finish-start)%w with((finish-base)-(start-base))%w in D by stack_removeProof.wring.
rewrite word_sub_w2n in D by(apply WORD_LS;exact Le).
rewrite WORD_ADD_SUB_SYM. unfold word_add at 1;rewrite w2n_n2w,N.mod_small;[reflexivity|].
pose proof(w2n_lt(finish-base)%w);lia.
Qed.
Definition Ya5b remaining depth:=1+2*remaining+depth.
Lemma Ya5c base pos finish h b:Ymj base pos<=Ymj base finish ->YDV(finish-pos)%w h b ->let payload:=(pos+h)%w in let after:=(payload+b)%w in Ymj base payload=Ymj base pos+w2n h/\ Ymj base after=Ymj base pos+w2n h+w2n b/\ Ymj base after<=Ymj base finish.
Proof.
intros Le[positive fits]payload after.
assert(H:Ymj base payload=Ymj base pos+w2n h)by(apply(cursor_advance base pos finish h);[exact Le|lia]).
assert(HB:w2n(h+b)%w=w2n h+w2n b).
{ unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt(finish-pos)%w);lia]. }
unfold after,payload;rewrite<- WORD_ADD_ASSOC. split;[exact H|].
rewrite(cursor_advance _ _ _ _ Le)by(rewrite HB;exact fits).
rewrite HB. unfold Ymj in Le|-*.
replace(finish-pos)%w with((finish-base)-(pos-base))%w in fits by stack_removeProof.wring.
rewrite word_sub_w2n in fits by(apply WORD_LS;exact Le);lia.
Qed.
  Fixpoint frames(mem:word 64->word_lab 64) (floor:N) (base:word 64) (limit:N) (top finish:word 64) (ends:list(word 64)) :Prop:=match ends with| []=>top=n2w 0/\ Ymj base finish<=limit|outer::rest=>top<>n2w 0/\ floor<=w2n top/\ floor<=w2n(top+n2w 8)%w/\ floor<=w2n(top+n2w 16)%w/\ mem top=Word finish/\ mem(top+n2w 8)%w=Word outer/\ Ymj base finish<=Ymj base outer/\ exists prev,mem(top+n2w 16)%w=Word prev/\ frames mem floor base limit prev outer rest end.
Lemma Ya5d mem floor base limit top finish ends:frames mem floor base limit top finish ends ->Ymj base finish<=limit.
Proof. revert top finish;induction ends as[|outer rest IH];intros top finish H;cbn[frames]in H.
- exact(proj2 H).
- destruct H as(_&_&_&_&_&_&le&prev&_&T). exact(N.le_trans _ _ _ le(IH _ _ T)).
Qed.
Lemma Ya5e mem mem' floor newfloor base limit top finish ends:newfloor<=floor -> (forall a,floor<=w2n a ->mem' a=mem a) ->frames mem floor base limit top finish ends ->frames mem' newfloor base limit top finish ends.
Proof.
intros F same;revert top finish;induction ends as[|outer rest IH];intros top finish H;[exact H|].
destruct H as(T&S0&S8&S16&E0&E8&L&prev&E16&chain).
cbn[frames];rewrite(same _ S0),(same _ S8),(same _ S16).
repeat split;try assumption;try lia. exists prev;split;[exact E16|apply IH,chain].
Qed.
Lemma Ya5f base pos finish limit depth h b flag:Ymj base pos<=Ymj base finish ->Ymj base finish<=limit ->YDV(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->let payload:=(pos+h)%w in let after:=(payload+b)%w in Ya5b(limit-Ymj base after)depth<Ya5b(limit-Ymj base pos)depth/\ (flag<>(n2w 0:word 64) ->Ya5b(limit-Ymj base payload) (1+depth) <Ya5b(limit-Ymj base pos)depth).
Proof.
intros L U fit tagged payload after. destruct(Ya5c _ _ _ _ _ L fit)as(P&A&End).
fold payload in P,A,End;fold after in A,End. unfold YDV in fit;unfold Ya5b;split;[lia|intros nz;destruct tagged;[contradiction|lia]].
Qed.
End QAa.
Module Q7x.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Local Opaque Yi guestAst.
Import QQ Qa02.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI Qap QaR QB3.
Import Qa07 Qah.
Definition YCX key:exp 64:=Cmp NotEqual(Var Local key) (Const(n2w 0)).
Definition leaf_body:=match Yh guestFn_htab_find_leaf with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))) =>b|_=>panLang.Skip end.
Definition YBI:=While(YCX(strlit "n"))leaf_body.
Lemma Ya5g {F} tmp key value new(s:state 64 F) :tmp<>key ->let inner:=set_var key new(set_var tmp value s)in set_locals(res_var(locals inner) (tmp,FLOOKUP(locals s)tmp))inner=set_var key new s.
Proof.
intros different. cbv zeta.
assert(M:forall lc,res_var((lc|+ (tmp,value)) |+ (key,new)) (tmp,FLOOKUP lc tmp) =lc|+ (key,new)).
{ intro lc. apply fmap_eq_flookup;intro x. rewrite FLOOKUP_pan_res_var_thm.
repeat rewrite FLOOKUP_UPDATE. repeat destruct(decide _);congruence. }
cbn[set_var upd_locals locals set_locals];rewrite M;destruct s;reflexivity.
Qed.
Definition Ya5h {F} key(s:state 64 F)r t:=clock t=clock s/\ (Ykp r=true ->exists v,t=set_var key v s).
Lemma Ya5i {F} key e(s:state 64 F)r t:evaluate(Assign Local key e,s)=(r,t) ->Ya5h key s r t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|]; [destruct(is_valid_value _ _ _ _)|];intros E;injection E as<- <-;split;try reflexivity;try discriminate;eauto.
Qed.
Lemma Ya5j {F} key g l h(s:state 64 F)r t:evaluate(If g(Assign Local key l) (Assign Local key h),s)=(r,t) ->Ya5h key s r t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s g)as[[[w]|fs|nm fs]|];try solve[intros E;injection E as<- <-;split; [reflexivity|discriminate]].
destruct(negb _);apply Ya5i.
Qed.
Lemma Ya5k {F} (s:state 64 F)r t:evaluate(leaf_body,s)=(r,t) ->Ya5h(strlit "n")s r t.
Proof.
unfold leaf_body,Yh,guestFn_htab_find_leaf;cbn[panLang.body].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|- context[match eval s ?e with _=>_ end] =>destruct(eval s e)as[v|]end; [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
destruct(bool_decide _); [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
match goal with|- context[evaluate(Seq ?first ?second,?st)] =>set(inner:=st);destruct(evaluate(Seq first second,inner))as[o u]eqn:S end.
intros E;injection E as<- <-. rewrite evaluate_eqn in S;cbn[evaluate_body]in S;rewrite fix_clock_evaluate in S.
match type of S with context[evaluate(If ?g panLang.Break panLang.Skip,inner)] =>rewrite(evaluate_eqn(If g panLang.Break panLang.Skip))in S;cbn[evaluate_body]in S;destruct(eval inner g)as[[[w]|xs|nm xs]|]end;try solve[injection S as<- <-;split; [reflexivity|discriminate]].
destruct(negb _).
- rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as<- <-;split; [reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in S;cbn[evaluate_body]in S.
apply Ya5j in S. destruct S as[C U];split; [exact C|]. intro repeat.
destruct(U repeat)as[new ->]. exists new. apply Ya5g;discriminate.
Qed.
Lemma Ya5l {F} key b(s:state 64 F) : (forall w,FLOOKUP(locals s)key<>Some(ValWord w)) ->evaluate(While(YCX key)b,s)=(Some panSem.Error,s).
Proof.
intro bad. rewrite evaluate_eqn;cbn[evaluate_body YCX eval lookup_kvar].
destruct(FLOOKUP(locals s)key)as[[[w]|xs|nm xs]|]eqn:L;try reflexivity.
exfalso;exact(bad w eq_refl).
Qed.
Lemma cursor_advance {F} key b(effect:forall(s:state 64 F)r t,evaluate(b,s)=(r,t) ->Ya5h key s r t) (s:state 64 F)r t:evaluate(While(YCX key)b,s)=(r,t) ->clock s<=1+clock t \/exists w,0<clock s/\ evaluate(While(YCX key)b,set_var key(ValWord w) (dec_clock s))=(r,t).
Proof.
intro run. rewrite evaluate_eqn in run;cbn[evaluate_body]in run.
destruct(eval s(YCX key))as[[[v]|fs|nm fs]|];try(injection run as<- <-;left;lia).
destruct(negb _); [|injection run as<- <-;left;lia].
destruct(clock s=? 0)eqn:C; [apply N.eqb_eq in C;left;lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate in run. destruct(evaluate(b,dec_clock s))as[o u]eqn:A.
destruct(effect _ _ _ A)as[saved update]. cbn[clock dec_clock set_clock]in saved.
destruct(Ykp o)eqn:again.
2: { destruct o as[res|]; [destruct res|];try discriminate again;injection run as<- <-;left;lia. }
assert(next:evaluate(While(YCX key)b,u)=(r,t)).
{ destruct o as[res|]; [destruct res|];try discriminate again;exact run. }
destruct(update eq_refl)as[val U]. destruct val as[[w]|xs|nm xs].
1:right;exists w;split; [lia|subst u;exact next].
all:subst u;rewrite Ya5l in next; [injection next as<- <-;left;lia|intros w H;cbn[set_var locals set_locals]in H;rewrite FLOOKUP_UPDATE in H;destruct(decide _)in H;unfold ValWord in H;congruence].
Qed.
Theorem Ya5m {F} key b(effect:forall(s:state 64 F)r t,evaluate(b,s)=(r,t) ->Ya5h key s r t) : @YtV F(While(YCX key)b) (1+dimword 64).
Proof.
intros s r t _ run good.
destruct(FLOOKUP(locals s)key)as[[[w]|xs|nm xs]|]eqn:L.
2-4:rewrite Ya5l in run; [injection run as<- <-;lia|intros w H;unfold ValWord in H;congruence].
set(frame:=fun i:N=>set_var key(ValWord(n2w i))s).
assert(adv:forall i k r' t',i<dimword 64 ->evaluate(While(YCX key)b,set_clock k(frame i))=(r',t') ->r'<>Some panSem.TimeOut ->k<=1+clock t' \/exists j,j<dimword 64/\ 0<k/\ evaluate(While(YCX key)b,set_clock(k-1) (frame j))=(r',t')).
{ intros i k o u _ E _.
destruct(cursor_advance _ _ effect _ _ _ E)as[ex|(new&pos&next)]; [left;exact ex|].
right. exists(w2n new);split; [apply w2n_lt|]. split; [exact pos|].
unfold frame;rewrite n2w_w2n. unfold frame in next.
unfold set_var in next;cbn[dec_clock set_clock clock set_locals locals]in next. rewrite FUPDATE_EQ in next. exact next. }
eapply(Ya4m(While(YCX key)b)frame(dimword 64)adv(clock s) (w2n w)); [apply w2n_lt| |exact good].
change(evaluate(While(YCX key)b,set_clock(clock s) (frame(w2n w)))=(r,t)).
unfold frame. rewrite n2w_w2n,(Ya4V s key w L).
replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact run.
Qed.
Definition Ya5n:=1+dimword 64.
Theorem leaf_budget {F} : @YtV F(Yh guestFn_htab_find_leaf)Ya5n.
Proof.
apply Ya4f,Ya4f,Ya4f. replace Ya5n with(Ya5n+0)by lia.
apply Ya4e; [exact(Ya5m _ _ Ya5k)|].
apply Ya4R,Ya4n,Ya2w;reflexivity.
Qed.
Example leaf_prices:YE YBI=4/\ block_bound YE leaf_body=Some 39.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ya5o:=4+43*Ya5n.
Theorem leaf_steps {F} (s:state 64 F)r t:mapped s ->evaluate(YBI,s)=(r,t) ->r<>Some panSem.TimeOut ->exists k,loop_work YE(YCX(strlit "n"))leaf_body s k/\ k<=Ya5o.
Proof.
intros M E good. destruct(Ya4d YE(YCX(strlit "n"))leaf_body 39(proj2 leaf_prices)s)as[k[work bound]].
change(k<=YE YBI+(YE YBI+39)*(clock s-clock(snd(evaluate(YBI,s)))))in bound.
rewrite(proj1 leaf_prices),E in bound. cbn[snd]in bound.
pose proof(Ya5m _ _ Ya5k s r t M E good)as cost.
exists k;split; [exact work|unfold Ya5o,Ya5n;lia].
Qed.
End Q7x.
Module QMZ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN QpE.
Import QaY.
Local Opaque Yi guestAst.
Import Classical.
Import alignment.
Import SourceSemantics Parameters.
Import QfA Qt7 QQ.
Definition Ya5p byte(e:exp 64) :=if byte:bool then LoadByte e else panLang.Load One e.
Lemma Ya5q {F} byte(s:state 64 F)addr w:memaddrs s=ordinaryDomain ->eval s addr=Some(ValWord w) -> ~YJG w ->eval s(Ya5p byte addr)=None.
Proof.
intros D A outside. destruct byte;cbn[Ya5p eval is_wf_shape];rewrite A;cbn[ValWord].
- unfold mem_load_byte;destruct(memory s(byte_align w));destruct(classical_dec(pred_set.IN(byte_align w) (memaddrs s)))as[inside|]; [exfalso;apply outside,Ya24;now rewrite<- D|reflexivity].
- unfold mem_load;cbn[mem_load_f]. destruct(classical_dec(pred_set.IN w(memaddrs s)))as[inside|]; [|reflexivity].
exfalso;apply outside;rewrite D in inside;destruct(YCD _ inside);unfold YJG;lia.
Qed.
Lemma Ya5r {F} (s:state 64 F)op xs e:In e xs ->eval s e=None ->eval s(Op op xs)=None.
Proof.
intros member fail. assert(M:extra.OPT_MMAP(eval s)xs=None).
{ induction xs as[|x xs IH]; [contradiction|]. destruct member as[<-|member].
- cbn[extra.OPT_MMAP];now rewrite fail.
- cbn[extra.OPT_MMAP];rewrite(IH member);destruct(eval s x);reflexivity. }
cbn[eval];rewrite M;reflexivity.
Qed.
Lemma Ya5s {F} (s:state 64 F)dst rhs rest:eval s rhs=None ->evaluate(Seq(Store dst rhs)rest,s)=(Some panSem.Error,s).
Proof.
intro bad. rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Store _ _));cbn[evaluate_body];rewrite bad.
destruct(eval s dst)as[[[w]|fs|nm fs]|];reflexivity.
Qed.
Definition absorb:=Yh guestFn_keccak_absorb_block.
Definition Ya5t:=match absorb with Dec _ _ _(Seq(If g(While _ x) (While _ y))finish) => (g,x,y,finish) |_=> (Const(n2w 0),panLang.Skip,panLang.Skip,panLang.Skip)end.
Definition Ya5u:=fst(fst(fst Ya5t)).
Definition Ya5v:=snd(fst(fst Ya5t)).
Definition Ya5w:=snd(fst Ya5t).
Definition Ya5x:=snd Ya5t.
Definition Ya5y:exp 64:=Op Add[local_arg "blk";local_arg "i"].
Definition absorb_guard:exp 64:=Cmp Less(local_arg "i") (Const(n2w 136)).
Lemma Ya5z {F} (s:state 64 F)nm x i:Ya s(strlit nm)x ->Ya s(strlit "i")i ->eval s(Op Add[local_arg nm;local_arg "i"]) =Some(ValWord(x+i)%w).
Proof.
intros X I. cbn[eval local_arg extra.OPT_MMAP]. rewrite X,I.
change(Some(ValWord(x+(i+n2w 0))%w)=Some(ValWord(x+i)%w)).
now rewrite(proj1 WORD_ADD_0).
Qed.
Lemma Ya60 {F} (s:state 64 F)w:memaddrs s=ordinaryDomain ->Ya s(strlit "blk")w ->Ya s(strlit "i") (n2w 0) -> ~YJG w ->evaluate(Ya5v,s)=(Some panSem.Error,s) /\ evaluate(Ya5w,s)=(Some panSem.Error,s).
Proof.
intros D B I bad. pose proof(Ya5z s "blk" _ _ B I)as A. rewrite(proj1 WORD_ADD_0)in A.
split;apply Ya5s.
- eapply Ya5r with(e:=panLang.Load One Ya5y); [cbn[In];auto|].
exact(Ya5q false s _ w D A bad).
- match goal with|- eval _(Op _[_;?right]) =None=>eapply Ya5r with(e:=right)end; [cbn[In];auto|].
eapply Ya5r with(e:=LoadByte Ya5y); [cbn[In];auto|]. exact(Ya5q true s _ w D A bad).
Qed.
Lemma Ya61 {F} (s:state 64 F)body:Ya s(strlit "i") (n2w 0) ->evaluate(body,dec_clock s)=(Some panSem.Error,dec_clock s) ->fails s(While absorb_guard body).
Proof.
intros I B. unfold fails. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
assert(G:eval s absorb_guard=Some(ValWord(n2w 1)))by(cbn[absorb_guard local_arg eval];rewrite I;reflexivity).
rewrite G. change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
destruct(clock s=? 0); [exact Logic.I|]. rewrite B;exact Logic.I.
Qed.
Theorem Ya62 {F} (s:state 64 F)w:memaddrs s=ordinaryDomain ->Ya s(strlit "blk")w -> ~YJG w ->fails s absorb.
Proof.
intros D B bad. change absorb with(Dec(strlit "i")One(Const(n2w 0)) (Seq(If Ya5u(While absorb_guard Ya5v) (While absorb_guard Ya5w))Ya5x)).
unfold fails;rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(bool_decide _); [|exact Logic.I].
set(entry:=set_locals _ s). assert(I:Ya entry(strlit "i") (n2w 0))by reflexivity.
assert(V:Ya entry(strlit "blk")w)by(unfold Ya,entry;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;exact B).
destruct(Ya60(dec_clock entry)w D V I bad)as[X Y].
assert(failed_if:fails entry(If Ya5u(While absorb_guard Ya5v) (While absorb_guard Ya5w))).
{ unfold fails;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval entry Ya5u)as[[[b]|fs|nm fs]|];try exact Logic.I.
destruct(negb _); [exact(Ya61 entry _ I X)|exact(Ya61 entry _ I Y)]. }
pose proof(Ya3b _ Ya5x entry failed_if)as fail. unfold fails in fail.
destruct(evaluate(Seq _ Ya5x,entry))as[[r|]t]; [destruct r|];exact Logic.I||contradiction.
Qed.
Lemma Ya63 {F} (s t:state 64 F)stp addr w:mapped s ->eval s addr=Some(ValWord w) ->evaluate(discard "keccak_absorb_block" [stp;addr],s)=(None,t) ->YJG w.
Proof.
intros M V E. destruct(Classical_Prop.classic(YJG w))as[ok|bad]; [exact ok|exfalso].
unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite V in E;destruct(eval s stp);try discriminate E. cbn[option.OPTION_BIND]in E.
unfold lookup_code in E. rewrite(proj1 M),absorption_lookup in E.
destruct(_&&_)%bool; [|discriminate E]. destruct(clock s=? 0); [discriminate E|].
rewrite fix_clock_evaluate in E. match type of E with context[evaluate(absorption,?entry)] =>pose proof(Ya62 entry w(proj2 M)eq_refl bad)as failed_call;unfold fails in failed_call;change absorb with absorption in failed_call;destruct(evaluate(absorption,entry))as[[r|]st]; [destruct r|];discriminate E||contradiction end.
Qed.
End QMZ.
Module QJH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN.
Import QaY QBV.
Local Opaque Yi guestAst.
Import Classical.
Import alignment.
Import SourceSemantics Parameters.
Import QfA Qt7 QQ QaZ QMZ.
Definition YGI:exp 64:=Op Add[local_arg "p";local_arg "i"].
Definition hash_step:=snd(fst Ya14).
Definition Ya64 {F} (s:state 64 F) :=match eval s YGI with|Some(Val(Word w)) =>Yxq w 136|_=>0 end.
Lemma Ya65 w:YJG w ->Yxq(w+n2w 136)%w 136<Yxq w 136.
Proof.
intro H;unfold YJG in H. unfold Yxq,word_add;rewrite w2n_n2w.
change(w2n(n2w 136:word 64))with 136. rewrite N.mod_small by(change(w2n w+136<18446744073709551616);change(2701131776<=w2n w<33806089704)in H;lia).
rewrite !N.max_r by lia. destruct(N.leb_spec(w2n w+136)heapEnd).
- replace(heapEnd-w2n w+(136-1))with((heapEnd-(w2n w+136)+(136-1))+1*136)by lia. rewrite N.div_add by lia;lia.
- replace(heapEnd-(w2n w+136))with 0 by lia. change(0< (heapEnd-w2n w+135)/136). apply N.div_str_pos;lia.
Qed.
Lemma Ya66 {F} (s t:state 64 F) :mapped s ->evaluate(hash_step,s)=(None,t) ->Ya64 t<Ya64 s.
Proof.
intros M E.
change hash_step with(Seq(discard "keccak_absorb_block" [local_arg "stp";YGI]) (Assign Local(strlit "i") (increment(strlit "i") (n2w 136))))in E.
destruct(Ya2 _ _ _ _ E)as[u[call next]].
destruct(YyI _ _ _ _ call)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(local_arg "stp")), (eval s YGI)as[actual|]eqn:ptr;try discriminate args.
cbn[YGI local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B, (FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(Ya5z s "p" base idx B I)as A.
pose proof(Ya63 s u(local_arg "stp")YGI _ M A call)as ok.
pose proof(Yp1(strlit "p")hash_step 0 eq_refl s base B)as K.
pose proof(Yp1(strlit "i")hash_step 136 eq_refl s idx I)as S.
change(evaluate(hash_step,s)=(None,t))in E. rewrite E,(proj1 WORD_ADD_0)in K;rewrite E in S.
unfold Ya64,YGI;rewrite A,(Ya5z _ _ _ _ K S),WORD_ADD_ASSOC. apply Ya65;exact ok.
Qed.
Definition Ya67:=44*Yj3 136.
Theorem Ya68 {F} : @YD4 F Y1E Ya67.
Proof.
intros s M. assert(bound:forall t:state 64 F,mapped t ->clock t<= (1+Ya64 t)*44+clock(snd(evaluate(Y1E,t)))).
{ intro t. remember(Ya64 t)as n eqn:R;revert t R.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros t ->T. unfold Y1E;fold hash_step. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(eval t _)as[[[w]|fs|nm fs]|];try(cbn[snd];lia).
destruct(negb _); [|cbn[snd];lia]. destruct(clock t=? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z.
pose proof(Ya1X 32 hash_step 43 eq_refl(dec_clock t) (proj1 T))as B.
destruct(evaluate(hash_step,dec_clock t))as[[r|]u]eqn:E;cbn[snd clock dec_clock set_clock]in B.
- destruct r;try(cbn[snd];lia). exfalso;exact(Ya3z hash_step eq_refl _ _ E).
- pose proof(Ya66(dec_clock t)u T E)as progress. change(Ya64(dec_clock t))with(Ya64 t)in progress.
specialize(IH _ progress u eq_refl(YI _ _ _ _ E T)).
unfold Y1E in IH;fold hash_step in IH. lia. }
eapply N.le_trans; [exact(bound _ M)|]. apply N.add_le_mono_r. unfold Ya67;rewrite(N.mul_comm 44(Yj3 136)).
apply N.mul_le_mono_r. unfold Yj3;apply N.add_le_mono_l. unfold Ya64.
destruct(eval s YGI)as[[[w]|fs|nm fs]|];try lia;unfold Yxq;apply N.Div0.div_le_mono;lia.
Qed.
Import QdL.
Definition Ya69:= [nested;right_seq;nested;left_seq].
Example actual_hash_site:site Ya69 hash_body=Y1E.
Proof. reflexivity. Qed.
Definition keccak_price:=surround_price Ya3O Ya69 hash_body Ya67.
Example keccak_checked:keccak_price=Some 49916596231.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Example Ya6A:FLOOKUP Yi(strlit "keccak256") =Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst Ya3O hash_body.
Theorem Ya6B {F} : @Ya35 F(strlit "keccak256")49916596231.
Proof.
eapply Ya36; [exact Ya6A|]. eapply(Ya3Z Ya3O Ya69 hash_body Ya67 _ Ya3P).
- rewrite actual_hash_site. exact Ya68.
- exact keccak_checked.
Qed.
End QJH.
Module Qa08.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN.
Import QbR.
Local Opaque Yi guestAst.
Import QQ QA5 QJH Q0D.
Definition block_seed:=Ya4N|+ (strlit "keccak256",49916596231) |+ (strlit "memeq",39853227350).
Definition Ya6C:=Ya20(Ya20(Ya20 block_seed guestAst)guestAst)guestAst.
Theorem Ya6D {F} : @Ya3F F Ya6C.
Proof. apply Ya3J,Ya3J,Ya3J,Ya3L; [apply Ya3L; [exact Ya4O|exact Ya6B]|exact Ya5B]. Qed.
End Qa08.
Module Qa09.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Local Opaque Yi guestAst.
Import QQ.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI QaR.
Definition Ya6E:=match Yh guestFn_nodedb_build with|Dec _ _ _(Seq _ tail) =>tail|_=>panLang.Skip end.
Lemma Ya6F {F} n: @YtV F Ya6E n -> @YtV F(Yh guestFn_nodedb_build) (62+n).
Proof.
intros tail s r t M E good.
change(evaluate(Dec(strlit "cap")One(Const(n2w 4)) (Seq YNz Ya6E),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
set(start:=set_locals(locals s|+ (strlit "cap",ValWord(n2w 4)))s).
assert(V:Ya start(strlit "cap") (n2w 4)).
{ unfold Ya,start;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(bool_decide _)in E; [|injection E as<- <-;lia].
change((let '(o,u) :=evaluate(Seq YNz Ya6E,start)in(o,set_locals(res_var(locals u) (strlit "cap",FLOOKUP(locals s) (strlit "cap")))u))=(r,t))in E.
destruct(evaluate(Seq YNz Ya6E,start))as[o u]eqn:A. injection E as<- <-.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
destruct(evaluate(YNz,start))as[[v|]a]eqn:L.
- injection A as<- <-. pose proof(Ya4b start _ _ V L good)as B.
cbn[clock set_locals]in*;unfold start in B;cbn[clock set_locals]in B;lia.
- pose proof(Ya4b start _ _ V L ltac:(discriminate))as B.
specialize(tail a _ _(YI _ _ _ _ L M)A good).
unfold start in B;cbn[clock set_locals]in*;lia.
Qed.
End Qa09.
Module Qxa.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Local Opaque Yi guestAst.
Import QQ.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI Qap QaR.
Import Qa07.
Import Q7x QdL.
Definition Ya6G:= [nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;left_seq].
Definition YsI:=site Ya6G(Yh guestFn_htab_set).
Definition YJ0:=match YsI with While _ b=>b|_=>panLang.Skip end.
Example insert_shape:YsI=While(YCX(strlit "n"))YJ0.
Proof. reflexivity. Qed.
Definition Ya6H {F} cursor parent old(s:state 64 F)r t:=clock t=clock s/\ (Ykp r=true ->exists new,t=set_var cursor new(set_var parent(ValWord old)s)).
Lemma Ya6I {F} tmp parent key v a b(s:state 64 F) :tmp<>parent ->tmp<>key ->let inner:=set_var key b(set_var parent a(set_var tmp v s))in set_locals(res_var(locals inner) (tmp,FLOOKUP(locals s)tmp))inner=set_var key b(set_var parent a s).
Proof.
intros d1 d2;cbv zeta.
assert(M:forall lc,res_var(((lc|+ (tmp,v)) |+ (parent,a)) |+ (key,b)) (tmp,FLOOKUP lc tmp) = (lc|+ (parent,a)) |+ (key,b)).
{ intro lc;apply fmap_eq_flookup;intro x. rewrite FLOOKUP_pan_res_var_thm.
repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
cbn[set_var upd_locals locals set_locals];rewrite M;destruct s;reflexivity.
Qed.
Lemma Ya6J {F} cursor parent g l h(s:state 64 F)r t old:Ya s cursor old ->evaluate(Seq(Assign Local parent(Var Local cursor)) (If g(Assign Local cursor l) (Assign Local cursor h)),s)=(r,t) ->Ya6H cursor parent old s r t.
Proof.
intro W. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Assign _ _ _));cbn[evaluate_body eval];rewrite W.
destruct(is_valid_value _ _ _ _); [|intro E;injection E as<- <-;split; [reflexivity|discriminate]].
intro E. exact(Ya5j _ _ _ _ _ _ _ E).
Qed.
Lemma Ya6K {F} (s:state 64 F)r t old:Ya s(strlit "n")old ->evaluate(YJ0,s)=(r,t) ->Ya6H(strlit "n") (strlit "p")old s r t.
Proof.
intro W. let literal:=eval cbv[YJ0 YsI Ya6G site Yh guestFn_htab_set panLang.body]in YJ0 in change YJ0 with literal.
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|- context[match eval s ?e with _=>_ end] =>destruct(eval s e)as[v|]end; [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
destruct(bool_decide _); [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
match goal with|- context[evaluate(Seq ?first ?second,?st)] =>set(inner:=st);destruct(evaluate(Seq first second,inner))as[o u]eqn:S end.
intros E;injection E as<- <-. rewrite evaluate_eqn in S;cbn[evaluate_body]in S;rewrite fix_clock_evaluate in S.
match type of S with context[evaluate(If ?g panLang.Break panLang.Skip,inner)] =>rewrite(evaluate_eqn(If g panLang.Break panLang.Skip))in S;cbn[evaluate_body]in S;destruct(eval inner g)as[[[w]|xs|nm xs]|]end;try solve[injection S as<- <-;split; [reflexivity|discriminate]].
destruct(negb _).
- rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as<- <-;split; [reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in S;cbn[evaluate_body]in S.
assert(I:Ya inner(strlit "n")old).
{ unfold Ya,inner;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
apply(Ya6J _ _ _ _ _ _ _ _ old I)in S. destruct S as[C U];split; [exact C|].
intro repeat;destruct(U repeat)as[new ->]. exists new. apply Ya6I;discriminate.
Qed.
Lemma Ya6L {F} key parent b(effect:forall(s:state 64 F)r t old,Ya s key old ->evaluate(b,s)=(r,t) ->Ya6H key parent old s r t) (s:state 64 F)r t:evaluate(While(YCX key)b,s)=(r,t) ->clock s<=1+clock t \/exists old w,0<clock s/\ evaluate(While(YCX key)b,set_var key(ValWord w) (set_var parent(ValWord old) (dec_clock s)))=(r,t).
Proof.
intro run. destruct(FLOOKUP(locals s)key)as[[[old]|xs|nm xs]|]eqn:W.
2-4:rewrite Ya5l in run; [injection run as<- <-;left;lia|intros w H;unfold ValWord in H;congruence].
rewrite evaluate_eqn in run;cbn[evaluate_body]in run.
destruct(eval s(YCX key))as[[[v]|fs|nm fs]|];try(injection run as<- <-;left;lia).
destruct(negb _); [|injection run as<- <-;left;lia].
destruct(clock s=? 0)eqn:C; [apply N.eqb_eq in C;left;lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate in run. destruct(evaluate(b,dec_clock s))as[o u]eqn:A.
destruct(effect(dec_clock s)_ _ old W A)as[saved update]. cbn[clock dec_clock set_clock]in saved.
destruct(Ykp o)eqn:again.
2: { destruct o as[res|]; [destruct res|];try discriminate again;injection run as<- <-;left;lia. }
assert(next:evaluate(While(YCX key)b,u)=(r,t)).
{ destruct o as[res|]; [destruct res|];try discriminate again;exact run. }
destruct(update eq_refl)as[val U]. destruct val as[[w]|xs|nm xs].
1:right;exists old,w;split; [lia|subst u;exact next].
all:subst u;rewrite Ya5l in next; [injection next as<- <-;left;lia|intros w H;cbn[set_var locals set_locals]in H;rewrite FLOOKUP_UPDATE in H;destruct(decide _)in H;unfold ValWord in H;congruence].
Qed.
Definition word_pair(a b:word 64) :=w2n b+w2n a*dimword 64.
Definition Ya6M:=dimword 64*dimword 64.
Lemma Ya6N a b:word_pair a b<Ya6M.
Proof. unfold word_pair,Ya6M. pose proof(w2n_lt a);pose proof(w2n_lt b);nia. Qed.
Lemma pair_high a b:n2w(word_pair a b/dimword 64)=a.
Proof.
unfold word_pair. rewrite N.div_add by discriminate.
rewrite N.div_small by apply w2n_lt. cbn[N.add];apply n2w_w2n.
Qed.
Lemma pair_low a b:n2w(word_pair a b mod dimword 64)=b.
Proof. unfold word_pair. rewrite N.Div0.mod_add,N.mod_small by apply w2n_lt. apply n2w_w2n. Qed.
Definition YNm {F} key parent a b(s:state 64 F) :=set_var key b(set_var parent a s).
Lemma Ya6O {F} key parent a b c d k(s:state 64 F) :YNm key parent c d(dec_clock(set_clock k(YNm key parent a b s))) =set_clock(k-1) (YNm key parent c d s).
Proof.
assert(M:forall lc, (((lc|+ (parent,a)) |+ (key,b)) |+ (parent,c)) |+ (key,d) = (lc|+ (parent,c)) |+ (key,d)).
{ intro lc;apply fmap_eq_flookup;intro x. repeat rewrite FLOOKUP_UPDATE.
repeat destruct(decide _);congruence. }
unfold YNm,set_var.
destruct s;cbn[panSem.locals set_locals dec_clock set_clock panSem.clock];unfold set_clock,set_locals;cbn;rewrite M;reflexivity.
Qed.
Definition Ya6P:=2+Ya6M.
Theorem Ya6Q {F} : @YtV F YsI Ya6P.
Proof.
rewrite insert_shape. intros s r t _ run good.
set(walk:=While(YCX(strlit "n"))YJ0).
set(frame:=fun i=>YNm(strlit "n") (strlit "p") (ValWord(n2w(i/dimword 64))) (ValWord(n2w(i mod dimword 64)))s).
assert(decode:forall a b,frame(word_pair a b)=YNm(strlit "n") (strlit "p") (ValWord a) (ValWord b)s).
{ intros a b;unfold frame;now rewrite pair_high,pair_low. }
assert(adv:forall i k o u,i<Ya6M ->evaluate(walk,set_clock k(frame i))=(o,u) ->o<>Some panSem.TimeOut ->k<=1+clock u \/exists j,j<Ya6M/\ 0<k/\ evaluate(walk,set_clock(k-1) (frame j))=(o,u)).
{ intros i k o u _ E _. destruct(Ya6L _ _ _ Ya6K _ _ _ E)as[stop|(old&new&pos&next)].
- left;exact stop.
- right;exists(word_pair old new);split; [apply Ya6N|]. split; [exact pos|].
rewrite decode. fold walk in next. change(evaluate(walk,YNm(strlit "n") (strlit "p") (ValWord old) (ValWord new) (dec_clock(set_clock k(frame i))))=(o,u))in next.
unfold frame in next;rewrite Ya6O in next;exact next. }
destruct(Ya6L _ _ _ Ya6K _ _ _ run)as[stop|(old&new&pos&next)].
- unfold Ya6P;lia.
- fold walk in next. change(evaluate(walk,set_clock(clock s-1) (YNm(strlit "n") (strlit "p") (ValWord old) (ValWord new)s))=(r,t))in next.
rewrite<- decode in next. pose proof(Ya4m walk frame Ya6M adv(clock s-1) (word_pair old new)r t(Ya6N old new)next good)as bound. unfold Ya6P;lia.
Qed.
Example insert_prices:YE YsI=4/\ block_bound YE YJ0=Some 42.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ya6R {F} (s:state 64 F)r t:mapped s ->evaluate(YsI,s)=(r,t) ->r<>Some panSem.TimeOut ->exists k,loop_work YE(YCX(strlit "n"))YJ0 s k/\ k<=4+46*Ya6P.
Proof.
intros M E good. destruct(Ya4d YE(YCX(strlit "n"))YJ0 42(proj2 insert_prices)s)as[k[work B]]. rewrite<- insert_shape in B.
rewrite(proj1 insert_prices),E in B. cbn[snd]in B. pose proof(Ya6Q s r t M E good).
exists k;split; [exact work|lia].
Qed.
End Qxa.
Module Qa0A.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import QbR.
Local Opaque Yi guestAst.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QaR QB3.
Import Qa07.
Import Qm5 Q7x Qa08.
Local Transparent Yi guestAst.
Example leaf_decl:FLOOKUP Yi(strlit "htab_find_leaf") =Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition Ya6S:=Ya6C|+ (strlit "htab_find_leaf",Ya5n).
Definition lookup_table:=Ya20(Ya20 Ya6S guestAst)guestAst.
Lemma Ya6T {F} : @YN7 F lookup_table.
Proof.
apply Ya4v,Ya4v,Ya4w; [apply Ya4x,Ya6D|].
eapply Ya4g; [exact leaf_decl|exact leaf_budget].
Qed.
End Qa0A.
Module Qa0B.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import QbR.
Local Opaque Yi guestAst.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI QaR QB3.
Import Qa07.
Import Qm5 Qa09 Q7n Qxa Qa0A QdL.
Lemma Ya6U {F} m path p n b: @YN7 F m -> @YtV F(site path p)n ->surround_price m path p n=Some b -> @YtV F p b.
Proof.
intros S. revert p b. induction path as[|edge path IH];intros p b core check.
- injection check as<-. exact core.
- destruct edge;destruct p;cbn[surround_price]in check;try discriminate check;cbn[site]in core.
+apply Ya4f;exact(IH _ _ core check).
+match type of check with context[FLOOKUP m ?name] =>destruct(FLOOKUP m name)as[c|]eqn:L end; [|discriminate check].
destruct(surround_price m path p n)as[k|]eqn:Q; [|discriminate check].
injection check as<-. apply Ya4h; [exact(S _ _ L)|exact(IH _ _ core Q)].
+destruct(surround_price m path p1 n)as[k|]eqn:Q; [|discriminate check].
destruct(summarize m p2)as[c|]eqn:A; [|discriminate check].
injection check as<-. apply Ya4e; [exact(IH _ _ core Q)|exact(Ya4t _ S _ _ A)].
+destruct(summarize m p1)as[c|]eqn:A; [|discriminate check].
destruct(surround_price m path p2 n)as[k|]eqn:Q; [|discriminate check].
injection check as<-. apply Ya4e; [exact(Ya4t _ S _ _ A)|exact(IH _ _ core Q)].
Qed.
Local Transparent Yi guestAst.
Example database_declarations:FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)) /\ FLOOKUP Yi(strlit "nodedb_build")=Some([(strlit "slice_arr",One);(strlit "n",One)],(Yh guestFn_nodedb_build,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition Ya6V:=lookup_table|+ (strlit "htab_first_diff",Ya5S).
Lemma Ya6W {F} : @YN7 F Ya6V.
Proof.
apply Ya4w; [exact Ya6T|].
eapply Ya4g; [exact(proj1 database_declarations)|].
apply Ya4R,Ya5U.
Qed.
Definition Ya6X:=surround_price Ya6V Ya6G(Yh guestFn_htab_set)Ya6P.
Definition database_price:=match Ya6X with None=>None|Some b=>option_map(N.add 62) (summarize(Ya6V|+ (strlit "htab_set",b))Ya6E)end.
Definition Ya6Y:=340282366920938463481821352263661112686.
Definition Ya6Z:=6277101735386680763835789438114479303120512280952185905875.
Example db_prices_checked:Ya6X=Some Ya6Y/\ database_price=Some Ya6Z.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ya6a {F} : @Y6V F(strlit "htab_set")Ya6Y.
Proof.
eapply Ya4g; [exact(proj1(proj2 database_declarations))|].
exact(Ya6U Ya6V Ya6G _ _ _ Ya6W Ya6Q(proj1 db_prices_checked)).
Qed.
Definition Ya6b:=Ya6V|+ (strlit "htab_set",Ya6Y).
Lemma Ya6c {F} : @YN7 F Ya6b.
Proof. apply Ya4w; [exact Ya6W|exact Ya6a]. Qed.
Theorem Ya6d {F} : @Y6V F(strlit "nodedb_build")Ya6Z.
Proof.
eapply Ya4g; [exact(proj2(proj2 database_declarations))|].
pose proof(proj2 db_prices_checked)as check. unfold database_price in check.
rewrite(proj1 db_prices_checked)in check. fold Ya6b in check.
destruct(summarize Ya6b Ya6E)as[n|]eqn:calc; [|discriminate check].
injection check as<-. apply Ya6F. exact(Ya4t Ya6b Ya6c _ _ calc).
Qed.
Definition Ya6e:=Ya6b|+ (strlit "nodedb_build",Ya6Z).
Lemma Ya6f {F} : @YN7 F Ya6e.
Proof. apply Ya4w; [exact Ya6c|exact Ya6d]. Qed.
End Qa0B.
Module QPH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import QU.
Import Ast.
Import string.
Import panProps.
Import QT QN.
Local Opaque Yi guestAst.
Import QBL.
Definition Ya6g i:=Assign Local i(panLang.Shift ast.Lsr(Var Local i) (Const(n2w 8))) :prog 64.
Lemma Ya6h {F} i rest(s:state 64 F)w:Ya s i w ->counter_effect i rest=Some 0 ->let '(r,t) :=evaluate(Seq(Ya6g i)rest,s)in Yvy i(word_lsr w 8)r t.
Proof.
intros V K. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Ya6g i)). cbn[Ya6g evaluate_body].
assert(A:eval s(panLang.Shift ast.Lsr(Var Local i) (Const(n2w 8))) =Some(ValWord(word_lsr w 8))).
{ cbn[eval extra.OPT_MMAP]. rewrite V. reflexivity. }
rewrite A.
destruct(is_valid_value s Local i(ValWord(word_lsr w 8)))eqn:valid; [|exact Logic.I].
match goal with|- context[evaluate(rest,?entry)] =>assert(D:Ya entry i(word_lsr w 8))by(unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence);pose proof(Yp1 i rest 0 K entry(word_lsr w 8)D)as T;destruct(evaluate(rest,entry));rewrite(proj1 WORD_ADD_0)in T;exact T end.
Qed.
Definition Ya6i i:=Cmp Lower(Const(n2w 0)) (Var Local i) :exp 64.
Theorem Ya6j {F} i rest ticks(K:counter_effect i rest=Some 0) (cost:source_cost(Seq(YxZ i)rest) =Some ticks) :forall(s:state 64 F)w,Ya s i w ->clock s<= (1+ticks)*w2n w+clock(snd(evaluate(While(Ya6i i) (Seq(YxZ i)rest),s))).
Proof.
intros s w. remember(w2n w)as k eqn:R. revert s w R.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s w ->W. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
cbn[Ya6i eval]. rewrite W. cbn[ValWord word_cmp]. rewrite word_lo_w2n.
change(w2n(n2w 0:word 64))with 0.
destruct(0<? w2n w)eqn:cmp; [change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true|change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];lia].
apply N.ltb_lt in cmp.
destruct(clock s=? 0)eqn:C; [apply N.eqb_eq in C;lia|]. apply N.eqb_neq in C.
assert(pred:w2n(w-n2w 1)%w=w2n w-1).
{ rewrite word_sub_w2n; [reflexivity|rewrite word_ls_w2n;change((1<=? w2n w) =true);apply N.leb_le;lia]. }
pose proof(Ya2N i rest(dec_clock s)w W K)as step.
pose proof(YFc _ _ cost(dec_clock s))as B.
destruct(evaluate(Seq(YxZ i)rest,dec_clock s))as[[r|]t]eqn:E.
- destruct r;cbn[Yvy clock dec_clock set_clock snd]in*;try contradiction;nia.
- specialize(IH(w2n(w-n2w 1)%w)ltac:(rewrite pred;lia)t(w-n2w 1)%w eq_refl step).
cbn[clock dec_clock set_clock snd]in*;rewrite pred in IH;nia.
Qed.
Definition Ya6k i:=Cmp NotEqual(Var Local i) (Const(n2w 0)) :exp 64.
Lemma Ya6l {F} i rest(keep:counter_effect i rest=Some 0) (free:source_cost(Seq(Ya6g i)rest)=Some 0)fuel:forall(s:state 64 F)w,Ya s i w ->w2n w<256^fuel ->clock s<=fuel+clock(snd(evaluate(While(Ya6k i) (Seq(Ya6g i)rest),s))).
Proof.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0).
intros s w W small. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
cbn[Ya6k eval];rewrite W;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];lia.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
assert(nz:0<w2n w).
{ destruct(N.eq_dec(w2n w)0);[|lia]. assert(w=n2w 0)by(apply word_eq_w2n;exact e).
apply(proj2(bool_decide_spec _))in H;congruence. }
assert(pos:n<>0)by(intros ->;cbn in small;lia).
assert(shr:w2n(word_lsr w 8)<256^(n-1)).
{ rewrite w2n_lsr. apply N.div_lt_upper_bound;[discriminate|]. change(w2n w<256*256^(n-1)).
rewrite<- N.pow_succ_r' ;replace(N.succ(n-1))with n by lia;exact small. }
destruct(clock s=?0)eqn:clk;[apply N.eqb_eq in clk;lia|]. apply N.eqb_neq in clk.
pose proof(Ya6h i rest(dec_clock s)w W keep)as P.
pose proof(YFc _ _ free(dec_clock s))as B.
destruct(evaluate(Seq(Ya6g i)rest,dec_clock s))as[[r|]u]eqn:E.
+destruct r;cbn[Yvy snd clock dec_clock set_clock]in*;try contradiction;lia.
+specialize(IH(n-1)ltac:(lia)u(word_lsr w 8)P shr).
cbn[snd clock dec_clock set_clock]in*;lia.
Qed.
End QPH.
Module Qa0C.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import Qke.
Local Opaque Yi guestAst.
Import Qa02.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI QaR QB3.
Import Qa07.
Import Qm5 QdL Qa0B QBL.
Local Transparent Yi guestAst.
Import QPH.
Definition Ya6m(d:decl 64) :prog 64:=match Yh d with Dec _ _ _(Seq(While _(Seq _ tail))_) =>tail|_=>panLang.Skip end.
Definition Ya6n:=While(Ya6k(strlit "v")) (Seq(Ya6g(strlit "v")) (Ya6m guestFn_rlp_be_len)).
Definition Ya6o:=While(Ya6i(strlit "i")) (Seq(YxZ(strlit "i")) (Ya6m guestFn_rlp_put_be)).
Lemma Ya6p {F} : @YSP F Ya6n 8.
Proof.
intros s _. destruct(FLOOKUP(locals s) (strlit "v"))as[[[w]|xs|nm xs]|]eqn:W.
1:exact(Ya6l(strlit "v") (Ya6m guestFn_rlp_be_len)eq_refl eq_refl 8 s w W(w2n_lt w)).
all:unfold Ya6n;rewrite evaluate_eqn;cbn[evaluate_body Ya6k eval];rewrite W;cbn[snd];lia.
Qed.
Lemma Ya6q {F} : @YSP F Ya6o(dimword 64-1).
Proof.
intros s _. destruct(FLOOKUP(locals s) (strlit "i"))as[[[w]|xs|nm xs]|]eqn:W.
1: { pose proof(Ya6j(strlit "i") (Ya6m guestFn_rlp_put_be)0 eq_refl eq_refl s w W).
pose proof(w2n_lt w). unfold Ya6o;lia. }
all:unfold Ya6o;rewrite evaluate_eqn;cbn[evaluate_body Ya6i eval];rewrite W;change(clock s<=dimword 64-1+clock s);apply N.le_add_l.
Qed.
Definition Ya6r:=Ya6e|+ (strlit "rlp_be_len",8) |+ (strlit "rlp_put_be",dimword 64-1).
Lemma Ya6s {F} : @YN7 F Ya6r.
Proof.
apply Ya4w;[apply Ya4w;[apply Ya6f|]|].
- eapply(Ya4g _[(strlit "v",One)] (Yh guestFn_rlp_be_len)One).
+vm_compute;reflexivity.
+apply Ya4R;intros s M. refine(Ya1j _ _ _ _ _ _ s(proj1 M)).
change(@YSP F(Seq Ya6n(panLang.Return(Var Local(strlit "n"))))8).
change 8 with(8+0). apply Ya1i;[apply Ya6p|apply Ya2w;reflexivity].
- eapply(Ya4g _[(strlit "dst",One);(strlit "v",One);(strlit "n",One)] (Yh guestFn_rlp_put_be)One).
+vm_compute;reflexivity.
+apply Ya4R;intros s M. refine(Ya1j _ _ _ _ _ _ s(proj1 M)).
change(@YSP F(Seq Ya6o(panLang.Return(Const(n2w 0)))) (dimword 64-1)).
rewrite<- (N.add_0_r(dimword 64-1)). apply Ya1i;[apply Ya6q|apply Ya2w;reflexivity].
Qed.
End Qa0C.
Module Qp5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import QbR.
Local Opaque Yi guestAst.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QaR.
Import Qa07.
Import Qm5 QdL.
Local Transparent Yi guestAst.
Import Qa0C.
Definition Ya6t:=List.map strlit["rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"rlp_put_u256";"encode_header";"header_hash"].
Definition Ya6u:=fold_left Ya1y Ya6t Ya6r.
Lemma Ya6v {F} : @YN7 F Ya6u.
Proof.
unfold Ya6u. generalize(@Ya6s F). generalize Ya6r.
induction Ya6t as[|f fs IH];intros table sound;cbn[fold_left]; [exact sound|apply IH,Ya4u,sound].
Qed.
End Qp5.
Module Qa0D.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import QbR.
Local Opaque Yi guestAst.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QaR.
Import Qa07.
Import Qm5 QdL.
Local Transparent Yi guestAst.
Import Qp5.
Definition Ya6w:=fold_left Ya1y(List.map strlit["rlp_fail";"rlp_read_length";"rlp_item_header"])Ya6u.
Lemma Ya6x {F} : @YN7 F Ya6w.
Proof. unfold Ya6w;cbn[List.map fold_left];apply Ya4u,Ya4u,Ya4u,Ya6v. Qed.
End Qa0D.
Module Qa0E.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
  Lemma Ya6y {F} g body(P:state 64 F ->Prop) (potential:state 64 F ->N) (step:forall s v r u,P s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with|None|Some panSem.Continue=>P u/\ potential u<potential s/\ clock s+potential u<=potential s+clock u|_=>clock s<=potential s+clock u end) :forall s r t,P s ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->clock s<=potential s+clock t.
Proof.
intro s;remember(potential s)as fuel eqn:rank;revert s rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s rank r t inv E good;subst fuel.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb]in E;[injection E as<- <-;lia|].
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
specialize(step s v res u inv G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as H.
destruct res as[res|];[destruct res|];try solve[injection E as<- <-;exact H].
all:destruct H as(P' &smaller&spent);pose proof(IH _ smaller u eq_refl r t P' E good);lia.
Qed.
End Qa0E.
Module Qa0F.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Import QbR.
Local Opaque Yi guestAst.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI QaR.
Import Qa07.
Import Qm5 QdL.
Local Transparent Yi guestAst.
Import Qa0D.
Definition Yo2:=match Yh guestFn__rlp_validate_items_body with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)_))))=> (g,b) |_=>(Const(n2w 0),panLang.Skip)end.
Definition Ya6z:=Ya1y Ya6w(strlit "scratch_alloc").
Definition Ya70:=summarize Ya6z(snd Yo2).
Definition Ya71:=36893488147419103248.
Lemma Ya72:Ya70=Some Ya71.
Proof. vm_compute;reflexivity. Qed.
Lemma Ya73 {F} : @YN7 F Ya6z.
Proof. exact(Ya4u _ _(@Ya6x F)). Qed.
Local Opaque Ya6z Yo2 Ya6w.
Theorem Ya74 {F} : @YtV F(snd Yo2)Ya71.
Proof. exact(Ya4t Ya6z(@Ya73 F) (snd Yo2)Ya71 Ya72). Qed.
End Qa0F.
Module Qa0G.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QAa QU QaZ.
Open Scope N_scope.
Definition Ya75 name i:=Assign Local name(panLang.Load One(increment(strlit "top") (n2w i))).
Definition Ya76:=Seq(Ya75(strlit "pos")0) (Seq(Ya75(strlit "end")8) (Ya75(strlit "top")16)).
Lemma Ya77 {F} (s t:state 64 F)key i top w:Ya s(strlit "top")top ->memory s(top+n2w i)%w=Word w ->evaluate(Ya75 key i,s)=(None,t) ->t=set_locals(locals s|+ (key,ValWord w))s.
Proof.
intros T M E;unfold Ya75 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
pose proof(Ybg s _ _(n2w i)T)as A.
assert(L:forall v,eval s(panLang.Load One(increment(strlit "top") (n2w i)))=Some v ->v=ValWord w).
{ intros v H;change(match eval s(increment(strlit "top") (n2w i))with|Some(Val(Word a))=>mem_load One a(memaddrs s) (memory s) (structs s) |_=>None end=Some v)in H.
rewrite A in H;cbn[ValWord mem_load mem_load_f]in H.
destruct(classical_dec(pred_set.IN(top+n2w i)%w(memaddrs s)));[rewrite M in H;injection H as<-;reflexivity|discriminate H]. }
destruct(eval s _)as[v|]eqn:V;[|discriminate E].
specialize(L _ eq_refl);subst v;destruct(is_valid_value _ _ _ _);[injection E as<-;reflexivity|discriminate E].
Qed.
Theorem Ya78 {F} (s t:state 64 F)top finish floor base limit outer rest:Ya s(strlit "top")top ->frames(memory s)floor base limit top finish(outer::rest) ->evaluate(Ya76,s)=(None,t) ->exists prev,frames(memory t)floor base limit prev outer rest/\ Ymj base finish<=Ymj base outer/\ t=set_locals(((locals s|+ (strlit "pos",ValWord finish)) |+ (strlit "end",ValWord outer)) |+ (strlit "top",ValWord prev))s.
Proof.
intros T(_&_&_&_&M0&M8&le&prev&M16&chain)E.
destruct(Ya2 _ _ _ _ E)as(u&A&tail).
destruct(Ya2 _ _ _ _ tail)as(v&B&C).
assert(M0':memory s(top+n2w 0)%w=Word finish)by(rewrite(proj1 WORD_ADD_0);exact M0).
apply(Ya77 _ _ _ _ _ _ T M0')in A;subst u.
apply(Ya77 _ _ _ _ top outer)in B;[subst v| |exact M8].
- apply(Ya77 _ _ _ _ top prev)in C;[subst t| |exact M16].
+exists prev;repeat split;assumption||reflexivity.
+unfold Ya;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold Ya;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;exact T.
Qed.
End Qa0G.
Module Qa0H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QU QAa Qa0G Qa0F QaZ.
Open Scope N_scope.
Definition Ya79 {F} (s:state 64 F)floor:=exists p low:word 64,FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\ FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\ w2n p=floor/\ w2n low<=floor.
Definition Ytd {F} (s:state 64 F)base limit pos finish top floor ends:=Ya s(strlit "pos")pos/\ Ya s(strlit "end")finish/\ Ya s(strlit "top")top/\ Ymj base pos<=Ymj base finish/\ frames(memory s)floor base limit top finish ends/\ (ends<>[] ->Ya79 s floor).
Definition Ya7A base limit pos(ends:list(word 64)) :=Ya5b(limit-Ymj base pos) (N.of_nat(List.length ends)).
Definition Ya7B {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\ n=0) \/exists pos finish top floor ends,Ytd s base limit pos finish top floor ends/\ n=Ya7A base limit pos ends.
Lemma Ya7C {F} (s t:state 64 F)base limit pos finish top floor ends:Ytd s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya76,s)=(None,t) ->exists n,n<Ya7A base limit pos ends/\ Ya7B base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya78 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(Ya7A base limit finish rest);split.
- unfold Ya7A;cbn[List.length];rewrite Nat2N.inj_succ;unfold Ya5b;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Ytd;subst t.
assert(Hfloor:Ya79 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Definition Ya7D:=match snd Yo2 with If _ p _=>p|_=>panLang.Skip end.
Example complete_item_shape:Ya7D=If(Cmp asm.Equal(Var Local(strlit "top")) (Const(n2w 0))) (Assign Local(strlit "go") (Const(n2w 0)))Ya76.
Proof. reflexivity. Qed.
Lemma Ya7E {F} (s t:state 64 F)base limit pos finish top floor ends:Ytd s base limit pos finish top floor ends ->pos=finish ->evaluate(Ya7D,s)=(None,t) ->exists n,n<Ya7A base limit pos ends/\ Ya7B base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3s _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold Ya7A,Ya5b;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(Ya7C s t base limit pos finish top floor ends); [unfold Ytd;auto 8|exact P|exact Diff|exact E].
Qed.
End Qa0H.
Module QaB.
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
Import QU.
Open Scope N_scope.
Import Qa0H.
Definition YcU {F} (s t:state 64 F)key:=set_locals(res_var(locals t) (key,FLOOKUP(locals s)key))t.
Lemma YdW {F} name sh e p(s t:state 64 F) :evaluate(Dec name sh e p,s)=(None,t) ->exists v u,eval s e=Some v/\ evaluate(p,set_var name v s)=(None,u) /\ t=YcU s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B.
intros[= -> <-];exists v,u;auto.
Qed.
Lemma Yhp {F} name sh f es p(s t:state 64 F) :evaluate(DecCall name sh f es p,s)=(None,t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\ t=YcU s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption||reflexivity.
Qed.
Definition Ya7F key:=key<>strlit "pos" /\ key<>strlit "end" /\ key<>strlit "top".
Lemma Ycy {F} (s t:state 64 F)key name w:key<>name ->Ya t name w ->Ya(YcU s t key)name w.
Proof.
intros D W;unfold YcU,Ya;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
Lemma Ya7G {F} (s t:state 64 F)key base limit pos finish top floor ends:Ya7F key ->Ytd t base limit pos finish top floor ends ->Ytd(YcU s t key)base limit pos finish top floor ends.
Proof.
intros(A&B&C) (P&E&T&H);split;[apply Ycy;assumption|].
split;[apply Ycy;assumption|split;[apply Ycy;assumption|exact H]].
Qed.
End QaB.
Module QhC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QfA.
Definition indexed_address base key scale:exp 64:=Op Add[Var Local base;if scale=?1 then Var Local key else Panop Mul[Var Local key;Const(n2w scale)]].
Lemma Ya7H(w:word 64) : (w*n2w 1)%w=w.
Proof. exact(proj1(proj2(proj2(proj2(WORD_MULT_CLAUSES w w))))). Qed.
Definition YgU(p i:word 64)scale:= (p+i*n2w scale)%w.
Lemma YuZ {F} (s:state 64 F)base key p i scale:Ya s base p ->Ya s key i ->eval s(indexed_address base key scale)=Some(ValWord(YgU p i scale)).
Proof.
intros P I;unfold indexed_address,YgU;destruct(N.eqb_spec scale 1)as[->|].
- cbn[eval extra.OPT_MMAP];rewrite P,I. change(Some(ValWord(p+(i+n2w 0))%w)=Some(ValWord(p+i*n2w 1)%w)).
rewrite(proj1 WORD_ADD_0),Ya7H;reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite P,I. change(Some(ValWord(p+((i*n2w scale)+n2w 0))%w)=Some(ValWord(p+i*n2w scale)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Ya7I {F} (s:state 64 F)base key scale v:eval s(indexed_address base key scale)=Some v ->exists p i,Ya s base p/\ Ya s key i/\ v=ValWord(YgU p i scale).
Proof.
unfold indexed_address;destruct(N.eqb_spec scale 1)as[->|nz];cbn[eval extra.OPT_MMAP];destruct(FLOOKUP(locals s)base)as[[[p]|fs|nm fs]|]eqn:P, (FLOOKUP(locals s)key)as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
- intro H;change(Some(ValWord(p+(i+n2w 0))%w)=Some v)in H;injection H as<-.
exists p,i;split;[exact P|split;[exact I|unfold YgU;rewrite(proj1 WORD_ADD_0),Ya7H;reflexivity]].
- intro H;change(Some(ValWord(p+((i*n2w scale)+n2w 0))%w)=Some v)in H;injection H as<-.
exists p,i;split;[exact P|split;[exact I|unfold YgU;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Definition Ya7J(byte:bool)a:exp 64:=if byte then LoadByte a else panLang.Load One a.
Lemma Ya7K {F} byte a(s:state 64 F)v:memaddrs s=ordinaryDomain ->eval s(Ya7J byte a)=Some v ->exists w,eval s a=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M;destruct byte;cbn[Ya7J eval is_wf_shape];destruct(eval s a)as[[[w]|xs|nm xs]|];try discriminate.
- unfold mem_load_byte;destruct(memory s(byte_align w));destruct(classical_dec _)as[D|];[|discriminate].
intros _;exists w;split;[reflexivity|apply Ya24;now rewrite<-M].
- unfold mem_load;cbn[mem_load_f];destruct(classical_dec _)as[D|];[|discriminate].
intro;exists w;split;[reflexivity|rewrite M in D;destruct(YCD _ D);lia].
Qed.
End QhC.
Module Qa0I.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcW QbR QQ QeI Qdx Qqb.
Open Scope N_scope.
Lemma Ya7L {F} (project:word 64->N)key guard body limit b(next:forall w,project w<limit ->project(w+n2w 1)%w=project w+1) (taken:forall(s:state 64 F)v,eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit) :nested_stride key body=Some 1 -> @YtV F body b -> @YtV F(While guard body) ((1+b)*limit).
Proof.
intros stride price s r t M E good.
set(remaining:=fun st:state 64 F=>limit-Yva project st key).
assert(bounded:clock s<=(1+b)*remaining s+clock t).
{ eapply(Ya5X _ _(fun st k=>mapped st/\ k=remaining st) (1+b)); [|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u[Map ->]G nz clk B nt.
destruct(taken st v G nz)as(w&W&Lt).
pose proof(price(dec_clock st)res u Map B nt)as spent.
pose proof(Yhx key body 1 stride(dec_clock st)w W)as delta;rewrite B in delta.
unfold remaining;rewrite(Yxd project _ _ _ W).
split;[cbn[clock set_clock dec_clock]in spent;lia|].
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-Yva project u key);rewrite(Yxd project _ _ _ delta),next by exact Lt.
split;[lia|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
}
unfold remaining in bounded. eapply N.le_trans;[exact bounded|];apply N.add_le_mono_r,N.mul_le_mono_l;lia.
Qed.
Definition Ya7M key limit body b:=if(limit<? dimword 64)then match nested_stride key body with Some 1=>Some((1+b)*limit)|_=>None end else None.
Lemma price_checked key limit body b n:Ya7M key limit body b=Some n ->limit<dimword 64/\ nested_stride key body=Some 1/\ n=(1+b)*limit.
Proof.
unfold Ya7M;destruct(N.ltb_spec limit(dimword 64));[|discriminate].
destruct(nested_stride _ _)as[[|[p|p|]]|];try discriminate;intros[= <-];auto.
Qed.
Lemma Ya7N {F} key rhs body b n: @YtV F body b ->Ya7M key(Ya1q rhs)body b=Some n -> @YtV F(While(Cmp Lower(Var Local key)rhs)body)n.
Proof.
intros B P;destruct(price_checked _ _ _ _ _ P)as(safe&stride& ->);apply(Ya7L w2n key);try assumption.
- intros w lt;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
- intros s v G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&W&U&L).
exists w;split;[exact W|pose proof(Ya1r _ _ _ U);lia].
Qed.
Lemma Ya7O {F} key rhs body b n: @YtV F body b ->Ya7M key(Y83 rhs)body b=Some n -> @YtV F(While(Cmp Less(Var Local key)rhs)body)n.
Proof.
intros B P;destruct(price_checked _ _ _ _ _ P)as(safe&stride& ->);apply(Ya7L YeQ key);try assumption.
- intros w L;apply(YO0 w 1(Y83 rhs)L);lia.
- intros st v;apply Ya0S.
Qed.
End Qa0I.
Module Qnv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QcW QbR QeI Qm5 QB3.
Open Scope N_scope.
Import Qa0I QN.
Fixpoint nested_quote m(p:prog 64) :=match summarize m p with Some b=>Some b|None=>match p with|Seq a b=>Yyj N.add(nested_quote m a) (nested_quote m b) |If _ a b=>Yyj N.max(nested_quote m a) (nested_quote m b) |Dec _ _ _ b=>nested_quote m b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>Yyj(fun c n=>1+c+n) (FLOOKUP m f) (nested_quote m b) |While(Cmp Less(Var Local key)rhs)b=>match nested_quote m b with Some n=>Ya7M key(Y83 rhs)b n|None=>None end|While(Cmp Lower(Var Local key)rhs)b=>match nested_quote m b with Some n=>Ya7M key(Ya1q rhs)b n|None=>None end|_=>None end end.
Local Opaque summarize.
Theorem Ya7P {F} m(sound:@YN7 F m)p n:nested_quote m p=Some n -> @YtV F p n.
Proof.
revert p n;fix IH 1;intros p n P;destruct p;cbn[nested_quote]in P.
all:match type of P with context[summarize ?tbl ?p]=>destruct(summarize tbl p)eqn:C; [injection P as<-;exact(Ya4t _ sound _ _ C)|]end;try discriminate P.
- apply Ya4f,IH,P.
- destruct(nested_quote m p1)as[a|]eqn:A,(nested_quote m p2)as[b|]eqn:B;try discriminate P.
injection P as<-;apply Ya4e;apply IH;assumption||reflexivity.
- destruct(nested_quote m p1)as[a|]eqn:A,(nested_quote m p2)as[b|]eqn:B;try discriminate P.
injection P as<-;apply Ya4s;apply IH;assumption||reflexivity.
- destruct e;try discriminate P;destruct c;try discriminate P;destruct e1;try discriminate P;destruct v;try discriminate P.
all:destruct(nested_quote m p)as[b|]eqn:B;[|discriminate P];first[eapply Ya7O|eapply Ya7N];[apply IH;exact B|exact P].
- destruct o as[[dest[[tag[key h]]|]]|];try discriminate P.
destruct(FLOOKUP m m0)as[b|]eqn:K,(nested_quote m h)as[a|]eqn:A;try discriminate P.
injection P as<-;apply Ya4j;[exact(sound _ _ K)|apply IH;exact A].
- match type of P with context[FLOOKUP ?tbl ?f]=>destruct(FLOOKUP tbl f)as[b|]eqn:K end;destruct(nested_quote m p)as[a|]eqn:A;try discriminate P.
injection P as<-;apply Ya4h;[exact(sound _ _ K)|apply IH;exact A].
Qed.
Definition Ya7Q m f:=match FLOOKUP m f with Some _=>m|None=>match FLOOKUP Yi f with|Some(_, (p,_))=>match nested_quote m p with Some n=>m|+ (f,n)|None=>m end|None=>m end end.
Lemma Ya7R {F} m f: @YN7 F m -> @YN7 F(Ya7Q m f).
Proof.
intros S;unfold Ya7Q;destruct(FLOOKUP m f);[exact S|].
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:L;[|exact S].
destruct(nested_quote m p)eqn:P;[|exact S];apply Ya4w;[exact S|].
exact(Ya4g _ _ _ _ _ L(Ya7P _ S _ _ P)).
Qed.
End Qnv.
Module QaO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QdL.
Open Scope N_scope.
Definition resumes(r:option(result 64)) :=match r with|None|Some panSem.Break|Some panSem.Continue=>True|_=>False end.
Definition Ya7S {F} key(p:prog 64) :=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->resumes r ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Lemma Ya7T {F} key g b: @Ya7S F key b -> @Ya7S F key(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body _ _ _ B Logic.I)|rewrite(IH(clock u)ltac:(lia)u eq_refl t r E ok);exact(body _ _ _ B Logic.I)].
Qed.
Fixpoint framed key(p:prog 64) :bool:=match p with|Assign Local name _=>negb(bool_decide(key=name)) |Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>framed key b|Seq a b|If _ a b=>framed key a&&framed key b|Call(Some(None,None))_ _=>true|Call(Some(Some(Local,name),None))_ _=>negb(bool_decide(key=name)) |panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true|_=>false end.
Lemma Ya7U {F} key name(s u t:state 64 F) :FLOOKUP(locals u)key=FLOOKUP(locals t)key -> (key<>name ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->FLOOKUP(res_var(locals u) (name,FLOOKUP(locals s)name))key=FLOOKUP(locals s)key.
Proof. intros E same;rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma Ybf {F} key p:framed key p=true -> @Ya7S F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply Ya7T,IHp,C].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7U key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|reflexivity];cbn[framed]in C;cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ U ok).
+rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all:destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction];destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+injection E as<- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(Ya7U key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End QaO.
Module QEx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcW QeI QB3 Qqb.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QT Qe7.
Import Ast.
Import QBL QaY Qke Q7n.
Definition Ya7V:=match Yh guestFn_div64by32 with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _(Seq _ p))_)))=>p|_=>panLang.Skip end.
Definition Ya7W:=match Yh guestFn_div64by32 with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ p)))=>p|_=>panLang.Skip end.
Lemma Ya7X {F} : @YSP F(Yh guestFn_div64by32)32.
Proof.
set(i:=strlit "i").
change(Yh guestFn_div64by32)with(Dec(strlit "q")One(Const(n2w 0)) (Dec(strlit "r")One(Var Local(strlit "hi")) (Dec i One(Const(n2w 32)) (Seq(While(Ya2O i) (Seq(YxZ i)Ya7V))Ya7W)))).
apply Ya1j,Ya1j;intros s C;apply Ya19 with(w:=n2w 32);[reflexivity|].
cbv zeta;set(entry:=set_locals _ s);apply(YSf _ _ entry 32 0).
- exact(Ya2P i Ya7V 0 eq_refl eq_refl entry(n2w 32)ltac:(unfold Ya,entry;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)).
- intros t _;exact(YFc Ya7W 0 eq_refl t).
Qed.
Lemma Ya7Y {F} : @Y6V F(strlit "div64by32")32.
Proof.
eapply(Ya4g _[(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] (Yh guestFn_div64by32) (Comb[One;One])).
- vm_compute;reflexivity.
- apply Ya4R;intros s M;exact(Ya7X s(proj1 M)).
Qed.
Definition Ya7Z:=match Yh guestFn_digits_len with Seq(While _ b)_=>b|_=>panLang.Skip end.
Definition Ya7a:=match Ya7Z with Seq a _=>a|_=>panLang.Skip end.
Definition positive_guard key:=Cmp Lower(Const(n2w 0)) (Var Local key):exp 64.
Lemma Ya7b {F} (s:state 64 F)key val:eval s(positive_guard key)=Some(ValWord val) ->val<>n2w 0 ->exists w,Ya s key w/\ 0<w2n w.
Proof.
cbn[positive_guard eval];destruct(FLOOKUP(locals s)key)as[[[w]|xs|nm xs]|]eqn:W;try discriminate.
cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0.
destruct(N.ltb_spec 0(w2n w));[intros;exists w;split;[exact W|assumption]|intros E nz;injection E as<-;contradiction].
Qed.
Lemma Ya7c {F} : @acts F(strlit "n")Ya7Z(fun w=>(w-n2w 1)%w).
Proof.
change Ya7Z with(Seq Ya7a(YxZ(strlit "n"))).
apply(Ya5F _ _ _(fun w=>w) (fun w=>(w-n2w 1)%w));[apply Ya5D;reflexivity|].
intros s w W;rewrite evaluate_eqn;cbn[YxZ evaluate_body eval extra.OPT_MMAP];rewrite W.
change(let '(r,t):=if is_valid_value s Local(strlit "n") (ValWord(w-n2w 1)%w)then(None,set_var(strlit "n") (ValWord(w-n2w 1)%w)s)else(Some Error,s)in Yvy(strlit "n") (w-n2w 1)%w r t).
destruct(is_valid_value _ _ _ _);[unfold Yvy,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Logic.I].
Qed.
Lemma Ya7d {F} (s t:state 64 F)r:evaluate(While(positive_guard(strlit "n"))Ya7Z,s)=(r,t) ->r<>Some TimeOut ->clock s<=Yva w2n s(strlit "n")+clock t.
Proof.
intros E nt. set(rank:=fun st:state 64 F=>Yva w2n st(strlit "n")).
assert(B:clock s<=1*rank s+clock t).
{ eapply(Ya5X _ _(fun st k=>k=rank st)1);[|reflexivity|exact E|exact nt].
intros st k val res u ->G nz clk R good.
destruct(Ya7b _ _ _ G nz)as(w&W&pos).
pose proof(YFc Ya7Z 0 eq_refl(dec_clock st))as spent;rewrite R in spent.
split;[cbn[snd clock set_clock dec_clock]in spent;lia|].
unfold rank;rewrite(Yxd w2n _ _ _ W).
pose proof(Ya7c(dec_clock st)w W)as delta;rewrite R in delta.
destruct res as[res|];[destruct res|];try solve[exact pos|contradiction].
exists(rank u);split;[|reflexivity]. unfold rank;rewrite(Yxd w2n _ _ _ delta).
rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;exact pos|| (change(1<=w2n w);lia)]. }
unfold rank in B;lia.
Qed.
Lemma Ya7e {F} : @Y6V F(strlit "digits_len") (dimword 64-1).
Proof.
eapply(Ya4g _[(strlit "p",One);(strlit "n",One)] (Yh guestFn_digits_len)One).
- vm_compute;reflexivity.
- change(Yh guestFn_digits_len)with(Seq(While(positive_guard(strlit "n"))Ya7Z) (panLang.Return(Const(n2w 0)))).
rewrite<- (N.add_0_r(dimword 64-1));apply Ya4e.
+intros s r t M E nt;pose proof(Ya7d _ _ _ E nt)as B.
unfold Yva in B;destruct(FLOOKUP _ _)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);lia.
+intros s r t M E _;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as<- <-;apply N.le_refl.
Qed.
End QEx.
Module QE1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcW QQ QeI Qm5 Qqb.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QT Qe7.
Import Ast.
Import QBL QaO QEx QdL.
Lemma Ya7f {F} key(s:state 64 F)w:Ya s key w ->let '(r,t):=evaluate(YxZ key,s)in match r with None=>Ya t key(w-n2w 1)%w|Some panSem.Continue=>False|Some panSem.Break=>False|_=>True end.
Proof.
intros W;rewrite evaluate_eqn;cbn[YxZ evaluate_body eval extra.OPT_MMAP];rewrite W.
change(let '(r,t):=if is_valid_value s Local key(ValWord(w-n2w 1)%w)then(None,set_var key(ValWord(w-n2w 1)%w)s)else(Some(@Error 64),s)in match r with None=>Ya t key(w-n2w 1)%w|Some panSem.Continue=>False|Some panSem.Break=>False|_=>True end).
destruct(is_valid_value _ _ _ _);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Logic.I].
Qed.
Lemma Ya7g {F} key rest(s t:state 64 F)w r:framed key rest=true ->Ya s key w ->evaluate(Seq(YxZ key)rest,s)=(r,t) -> (r=None \/r=Some panSem.Continue) ->Ya t key(w-n2w 1)%w.
Proof.
intros frame W E active;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(Ya7f key s w W)as sub;destruct(evaluate(YxZ key,s))as[[res|]u]eqn:U.
- injection E as Er Et;rewrite<- Er in active;destruct active as[bad|bad];[discriminate bad|injection bad as ->;contradiction].
- unfold Ya;rewrite(Ybf _ _ frame u t r E ltac:(destruct active as[->| ->];exact Logic.I));exact sub.
Qed.
Theorem Ya7h {F} key rest b(s t:state 64 F)r:framed key rest=true -> @YtV F(Seq(YxZ key)rest)b ->mapped s ->evaluate(While(positive_guard key) (Seq(YxZ key)rest),s)=(r,t) ->r<>Some TimeOut ->clock s<=(1+b)*Yva w2n s key+clock t.
Proof.
intros frame cost Map E nt;eapply(Ya5X _ _(fun st k=>mapped st/\ k=Yva w2n st key) (1+b)); [|split;[exact Map|reflexivity]|exact E|exact nt].
intros st k v res u[M ->]G nz clk B good;destruct(Ya7b _ _ _ G nz)as(w&W&positive).
pose proof(cost(dec_clock st)_ _ M B good)as spent;rewrite(Yxd _ _ _ _ W).
split;[cbn[clock set_clock dec_clock]in spent;lia|].
destruct res as[res|];[destruct res|];try exact positive.
all:pose proof(Ya7g key rest(dec_clock st)u w _ frame W B ltac:(auto))as post;exists(Yva w2n u key);split;[rewrite(Yxd _ _ _ _ post),word_sub_w2n; [change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]|split;[exact(YI _ _ _ _ B M)|reflexivity]].
Qed.
Theorem Ya7i {F} key rest b:framed key rest=true -> @YtV F(Seq(YxZ key)rest)b -> @YtV F(While(positive_guard key) (Seq(YxZ key)rest)) ((1+b)*(dimword 64-1)).
Proof.
intros frame price s r t M E nt;pose proof(Ya7h key rest b s t r frame price M E nt)as B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_r,N.mul_le_mono_l.
unfold Yva;destruct(FLOOKUP _ _)as[[[w]|xs|nm xs]|];try lia;pose proof(w2n_lt w);lia.
Qed.
Definition Ya7j:=match first_loop(Yh guestFn_divmnu)with|Some(g,b)=>While g b|None=>panLang.Skip end.
Definition Ya7k:=match Ya7j with While _(Seq _ q)=>q|_=>panLang.Skip end.
Definition Ya7l:=FEMPTY|+ (strlit "div64by32",32).
Lemma Ya7m {F} : @YN7 F Ya7l.
Proof. unfold Ya7l;apply(@Ya4w F FEMPTY(strlit "div64by32")32).
- intros f b L;change(None=Some b)in L;discriminate L.
- exact(@Ya7Y F).
Qed.
End QE1.
