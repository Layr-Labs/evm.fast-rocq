From Candidate Require Import ProofBatch0023 ProofBatch0014 ProofBatch0004 ProofBatch0010 ProofBatch0000 ProofBatch0008 ProofBatch0007 ProofBatch0006 ProofBatch0009 ProofBatch0005 ProofBatch0001 ProofBatch0003 ProofBatch0012 ProofBatch0022 ProofBatch0020 ProofBatch0017 ProofBatch0021 ProofBatch0015 ProofBatch0018 ProofBatch0016 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module QaAa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Local Opaque evaluate Yi.
Definition YgbK := match Ysp with
|If _ _(Dec _ _ _(Seq _(Seq _(If _ _(If _ ext branch)))))=>(ext,branch)
|_=>(panLang.Skip,panLang.Skip)end.
Definition Yanv:=fst YgbK.
Definition YaHS:=snd YgbK.
Definition Ybrt:=match Yanv with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ p _)))=>p|_=>panLang.Skip end.
Definition Yfw5:=match YaHS with If _ _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
End QaAa.

Module Qol.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Local Opaque evaluate Yi.
Import QaAa QaJ QiC Qa5.
Lemma YlVs {F} p(s t:state 64 F):
forallb(fun k=>framed k p)YdA7=true ->evaluate(p,s)=(None,t) ->Yb6o s ->Yb6o t.
Proof.
intros C E;apply Yge4;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybl k p C s t None E I)|exact H].
Qed.
Lemma YlVI {F} k(s t:state 64 F):YbaJ YdA7 k=true ->Yb6o t ->Yb6o(YcP s t k).
Proof.
intros Good;apply Yge4;intros key H;apply YanL;intros ->.
unfold YbaJ in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))YdA7=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma YbcM {F} (s:state 64 F)a b x y:
Ya s a x ->Ya s b y ->
eval s(Cmp Equal(Var Local a)(Var Local b))=Some(ValWord(if bool_decide(x=y)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma Yyq {F} (s:state 64 F)node off w val:
Ya s(strlit "node")node ->memory s(node+n2w off)%w=panSem.Word w ->
eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some val -> val=ValWord w.
Proof.
intros Node M E;cbn[eval]in E;rewrite(Ybc _ _ _ _ Node)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _);[rewrite M in E;now injection E|discriminate].
Qed.
Lemma YIA {F} k sh fn args p(s t:state 64 F):
evaluate(DecCall k sh fn args p,s)=(None,t) -> clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
End Qol.

Module QaEp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import QadM QafX Qol.
Local Opaque evaluate.
Definition Ys2 {F} (s:state 64 F)cursor :=
let length:=n2w(YMk s "klen"):word 64 in
Yuf(fun w=>w2n(length-w)%w)s(strlit cursor).
Definition Y33 {F} (s:state 64 F):=
inactive(strlit "go")s \/ Ys2 s "next_level"<Ys2 s "level".
Definition cursor_keys:=map strlit["go";"level";"next_level";"klen"].
Lemma remaining_frame {F} (s t:state 64 F)key:
FLOOKUP(locals t)(strlit "klen")=FLOOKUP(locals s)(strlit "klen") ->
FLOOKUP(locals t)(strlit key)=FLOOKUP(locals s)(strlit key) ->Ys2 t key=Ys2 s key.
Proof. intros L K;unfold Ys2,YMk,Yuf;now rewrite L,K. Qed.
Lemma YkGv {F} (s:state 64 F)key:Ys2 s key<YffE.
Proof. unfold Ys2,Yuf;destruct(FLOOKUP(locals s)(strlit key))as[[[w]| | ]|];try reflexivity;exact(w2n_lt(_ :word 64)). Qed.
Lemma Yc2q {F} (s t:state 64 F):YAr cursor_keys s t ->Y33 s ->Y33 t.
Proof.
intros Keep[Off|Less];[left;unfold inactive,Ya in *;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma YjJc(length level step:word 64):0<w2n step<=w2n(length-level)%w ->
w2n(length-(level+step))%w<w2n(length-level)%w.
Proof. intros(Pos & Bound);rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma YkGp {F} d(s t:state 64 F)level length step:
Ya s(strlit "level")level ->Ya s(strlit "klen")length ->
eval s d=Some(ValWord step) ->0<w2n step<=w2n(length-level)%w ->
evaluate(YcG7 d,s)=(None,t) ->Y33 t.
Proof.
intros L K D B E;destruct(Ypm _ _ _ _ E)as(u & A & Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite V in A;destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;destruct(is_valid_value _ _ _ _)in Tail;[injection Tail as <-|discriminate].
right;unfold Ys2,YMk,Yuf;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step))%w<w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply YjJc;exact B.
Qed.
End QaEp.

Module QbcS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Local Opaque evaluate Yi.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Lemma YeSR {F} p(s t:state 64 F):
forallb(fun k=>framed k p)cursor_keys=true ->evaluate(p,s)=(None,t) ->Y33 s ->Y33 t.
Proof.
intros C E;apply Yc2q;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybl k p C s t None E I)|exact H].
Qed.
Lemma YbR5 {F} k(s t:state 64 F):YbaJ cursor_keys k=true ->Y33 t ->Y33(YcP s t k).
Proof.
intros Good;apply Yc2q;intros key H;apply YanL;intros ->.
unfold YbaJ in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

Lemma YfDc {F} a b c d(s t:state 64 F)level length step:
framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true ->
(forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->
Ya s(strlit "level")level ->Ya s(strlit "klen")length ->0<w2n step<=w2n(length-level)%w ->
evaluate(Seq a(Seq b(Seq c(YcG7 d))),s)=(None,t) ->Y33 t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(Ypm _ _ _ _ E)as(u & A & T).
destruct(Ypm _ _ _ _ T)as(v & B1 & Rest);destruct(Ypm _ _ _ _ Rest)as(z & C & Run).
assert(Keep:forall k,framed k(Seq a(Seq b c))=true -> FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn[framed]in H;apply Bool.andb_true_iff in H as[Fa H];apply Bool.andb_true_iff in H as[Fb Fc].
rewrite(Ybl k c Fc v z None C I),(Ybl k b Fb u v None B1 I);exact(Ybl k a Fa s u None A I). }
apply(YkGp d z t level length step);[unfold Ya;rewrite(Keep _ Fr);exact Lv|unfold Ya;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma YiHG {F} (s t:state 64 F)level length step:
Ya s(strlit "level")level ->Ya s(strlit "klen")length ->Ya s(strlit "pl")step ->
0<w2n step<=w2n(length-level)%w ->evaluate(Ybrt,s)=(None,t) ->Y33 t.
Proof.
intros L K P B E;eapply YfDc in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn[eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Lemma Yhrv(level length:word 64):level<>length ->1<=w2n(length-level)%w.
Proof.
intros D;destruct(N.eq_dec(w2n(length-level)%w)0)as[Zero|Nonzero];[|lia].
assert(E:(length-level)%w=n2w 0)by(rewrite <-(n2w_w2n(length-level)%w),Zero;reflexivity).
exfalso;apply D;rewrite <-(WORD_SUB_ADD length level),E,(proj2 WORD_ADD_0);reflexivity.
Qed.
Theorem YdkG {F} (s t:state 64 F):evaluate(YaHS,s)=(None,t) ->Y33 s ->Y33 t.
Proof.
intros E Old;let p:=eval hnf in YaHS in change(evaluate(p,s)=(None,t))in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
destruct(FLOOKUP(locals s)(strlit "level"))as[[[level]| | ]|]eqn:L;try discriminate Test;
destruct(FLOOKUP(locals s)(strlit "klen"))as[[[len]| | ]|]eqn:K;try discriminate Test.
pose proof(YbcM s _ _ level len L K)as Guard;destruct(bool_decide(level=len))eqn:Eq.
- rewrite(Yrz _ _ _ _ Guard)in E;eapply YeSR;[|exact E|exact Old];reflexivity.
- rewrite(Yn1 _ _ _ _ Guard)in E;destruct(YdH _ _ _ _ _ _ E)as(idx & done0 & Read & Body & ->).
apply YbR5;[reflexivity|].
eapply YfDc in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply Yav;[discriminate|exact L]|apply Yav;[discriminate|exact K]|].
change(0<1<=w2n(len-level)%w);split;[reflexivity|apply Yhrv;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same].
Qed.
End QbcS.

Module QmY.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qb3 Qdn Qb6 Q4G QxP Qkn QhB Qjs Qib QeI Qay Qdt.
Open Scope N_scope.
Import QkC Qlp QayZ QmR Qdz QQ.
Local Opaque YlO Y9t YeBd Yem5 Yetg Yi evaluate.





Import QzC Qio.
Lemma Yi7E g a b:YaAn a ->YaAn b ->YaAn(If g a b).
Proof.
intros A B F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate.
destruct(negb _);[exact(A _ _ _ E)|exact(B _ _ _ E)].
Qed.
Fixpoint YbOU(p:prog 64):bool:=match p with
| While _ _=>true | Seq a b|If _ a b=>YbOU a && YbOU b
| Dec _ _ _ b|DecCall _ _ _ _ b=>YbOU b | _=>no_continue_check p end.
Lemma Yb9P p:YbOU p=true ->YaAn p.
Proof.
induction p;try solve[intro H;intro F;apply YFQ;exact H].
- intro H;apply YdqN;exact(IHp H).
- cbn[YbOU];intros H;apply Bool.andb_true_iff in H as[A B];exact(YdWq _ _(IHp1 A)(IHp2 B)).
- cbn[YbOU];intros H;apply Bool.andb_true_iff in H as[A B];exact(Yi7E _ _ _(IHp1 A)(IHp2 B)).
- intros _ F;apply QzC.YcFt.
- intro H;apply YfuW;exact(IHp H).
Qed.
End QmY.

Module Qbd8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import QadM QafX Qol.
Local Opaque evaluate.
Import QaEp QmY Qkn Qb3 Qay Qib.
Local Opaque evaluate.
Lemma Yh84 {F} (s t:state 64 F):Y33 s ->
evaluate(YbY1,s)=(None,t) ->inactive(strlit "go")t \/Ys2 t "level"<Ys2 s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn[YbY1 evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "next_level"))as[v|]eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate].
destruct P as[H|H];[left;unfold inactive,Ya in *|right;unfold Ys2,YMk,Yuf in *;rewrite V in H];
cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma Yd1F {F} (s t:state 64 F):Y33 s ->evaluate(YXN,s)=(None,t) ->
inactive(strlit "go")t \/Ys2 t "level"<Ys2 s "level".
Proof.
intros P E;destruct(Ypm _ _ _ _ E)as(u & A & T).
destruct(Ypm _ _ _ _ T)as(v & B & T');destruct(Ypm _ _ _ _ T')as(z & C & End).
assert(Keep:YAr cursor_keys s z).
{ intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];repeat match goal with
|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(Ybl key q ltac:(reflexivity)st u None Run I)
end;reflexivity. }
destruct(Yh84 z t(Yc2q _ _ Keep P)End)as[H|H];[left;exact H|right].
rewrite(remaining_frame s z "level")in H;try exact H;apply Keep;cbn;tauto.
Qed.
Definition Ydqq {F} root(start:state 64 F)p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
inactive(strlit "go")t \/Ys2 t "level"<Ys2 s "level".
Lemma YikX {F} root(start:state 64 F)key sh e p:
key<>strlit "go" ->key<>strlit "level" ->key<>strlit "klen" ->Ydqq root start p ->Ydqq root start(Dec key sh e p).
Proof.
intros G L K Body s t Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Site(dec_run key sh e p s v Val Shape))as R.
destruct(Body _ _ R T)as[H|H];[left;exact(Yb2v _ _ s z G H)|right].
change(Ys2(YcP s z key)"level"<Ys2 s "level").
rewrite(remaining_frame z(YcP s z key) "level")by(apply YanL;assumption).
rewrite(remaining_frame s(set_var key v s) "level")in H;try exact H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YjJl {F} root(start:state 64 F):
(forall s t,reached root start Ysp s ->evaluate(Ysp,s)=(None,t) ->Y33 s ->Y33 t) ->
Ydqq root start Yeq.
Proof.
intro Choice;repeat(apply YikX;[discriminate|discriminate|discriminate|]).
intros s t Site E;destruct(Ypm _ _ _ _ E)as(u & Reset & T).
destruct(Ypm _ _ _ _ T)as(v & Select & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as R.
assert(Here:reached root start Ysp u)by(eapply reached_child;[exact R|apply seq_left_run]).
assert(Old:inactive(strlit "go")u).
{ rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate].
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yd1F v t(Choice _ _ Here Select(or_introl Old))End)as[H|H];[left;exact H|right].
rewrite(remaining_frame u v "level"),(remaining_frame s u "level")in H;try exact H;
match goal with |- FLOOKUP(locals ?b)?name=FLOOKUP(locals ?a)?name=>match goal with Run:evaluate(?p,a)=(None,b)|-_=>exact(Ybl name p eq_refl a b None Run I)end end.
Qed.
End Qbd8.

Module Qbfu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import QadM QafX Qol.
Local Opaque evaluate.
Import QaEp QmY Qkn Qb3 Qay Qib.
Local Opaque evaluate.
Import QeI Qbd8 QmR QQ Qa5 QkC QayZ Qb6 Qay QaH.
Lemma Yks2 {F} root(start:state 64 F)g p price(credit:state 64 F->N):
(forall s,0<credit s<=YffE) ->YaAn p ->
YlCZ root start g p(fun s t=>credit t<credit s) ->
@Ycm F YI p price ->
forall s r t k,reached root start(While g p)s ->mapped s ->evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(While g p)s=Some k ->
k<=YI(While g p)+(YI(While g p)+price)*credit s.
Proof.
intros Cap Free Drop Row s r t k Site M E NT W.
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While g p)st /\mapped st /\
((~YapC g st /\ j=0) \/ j=credit st)).
eapply(YnI YI g p inv price);[|exact(conj Site(conj M(or_intror eq_refl)))|exact E|exact NT|exact W].
intros st n v res u(Here & Map & Info)Guard NZ Clock Run Good.
assert(On:YapC g st)by(exists v;auto).
destruct Info as[(Off & _)| ->];[contradiction|].
split;[intros h H;exact(Row(dec_clock st)res u h Map Run Good H)|].
pose proof(Cap st)as Bound;destruct res as[exit|];[destruct exit|];try solve[lia|exfalso;exact(Free F _ _ Run)].
assert(Next:reached root start(While g p)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Run|auto]]).
pose proof(YP _ _ _ _ Run Map)as Mu;destruct(classical_dec(YapC g u))as[Active|Off].
- exists(credit u);split;[exact(Drop st u Here Map On ltac:(lia)Run Active)|exact(conj Next(conj Mu(or_intror eq_refl)))].
- exists 0;split;[lia|exact(conj Next(conj Mu(or_introl(conj Off eq_refl))))].
Qed.

Theorem YjJk {F} root(start s:state 64 F)r t k:
Ydqq root start Yeq ->reached root start(While Yff Yeq)s ->mapped s ->
evaluate(While Yff Yeq,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(While Yff Yeq)s=Some k ->
k<=4+(4+YlO Yeq Ya5m)*(1+Ys2 s "level").
Proof.
intros Row Site M Run NT W.
unshelve refine(Yks2 root start Yff Yeq(YlO Yeq Ya5m)
(fun st=>1+Ys2 st "level")_ _ _ _ s r t k Site M Run NT W).
- intro st;pose proof(YkGv st "level");lia.
- intros F0;apply Qib.YFQ;reflexivity.
- intros st u Here Map(w & Guard & NZ)Clock Body(v & Again & On).
destruct(Row _ _(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ Guard NZ Clock))Body)as[Off|Less].
+ unfold inactive,Ya in Off;cbn[Yff Yyv eval]in Again;rewrite Off in Again;injection Again as <-;contradiction On;reflexivity.
+ change(1+Ys2 u "level"<1+Ys2(dec_clock st)"level");lia.
- exact YeBh.
Qed.
End Qbfu.

Module QbcT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Local Opaque evaluate Yi.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Definition YdMG {F} (s:state 64 F):=forall node len,Ya s(strlit "node")node ->
memory s(node+n2w 40)%w=panSem.Word len ->0<w2n len.
Lemma Yd0A {F} (s:state 64 F)off v:
eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some v ->
exists node w,Ya s(strlit "node")node /\memory s(node+n2w off)%w=panSem.Word w /\v=ValWord w.
Proof.
intros Read;assert(N:exists node,Ya s(strlit "node")node).
{ unfold Ya;cbn[eval increment extra.OPT_MMAP]in Read;destruct(FLOOKUP(locals s)(strlit "node"))as[[[node]| | ]|]eqn:H;[exists node;reflexivity| | |];destruct(is_wf_shape(structs s)One)in Read;discriminate Read. }
destruct N as(node & N);destruct(memory s(node+n2w off)%w)as[w]eqn:W;exists node,w;split;[exact N|split;[exact W|exact(Yyq s node off w v N W Read)]].
Qed.
Lemma Ydqk {F} (b:state 64 F)vs seg sl:
Ya b(strlit "seg")seg ->Ya b(strlit "sl")sl ->extra.OPT_MMAP(eval b)YaBV=Some vs ->
exists key level len,Ya b(strlit "key")key /\Ya b(strlit "level")level /\Ya b(strlit "klen")len.
Proof.
intros S L A;cbn[YaBV extra.OPT_MMAP eval]in A;rewrite S,L in A;unfold Ya.
destruct(FLOOKUP(locals b)(strlit "key"))as[[[key]| | ]|];destruct(FLOOKUP(locals b)(strlit "level"))as[[[level]| | ]|];try discriminate A;
destruct(FLOOKUP(locals b)(strlit "klen"))as[[[len]| | ]|];try discriminate A;exists key,level,len;repeat split;reflexivity.
Qed.
Theorem Yesu {F} (s t:state 64 F):
code s=Yi ->YdMG s ->evaluate(Yanv,s)=(None,t) ->
Y33 s ->Y33 t.
Proof.
intros Code Positive E Pending.
destruct(YdH _ _ _ _ _ _ E)as(x & u & Read & B & ->).
destruct(Yd0A s 32 x Read)as(node & seg & Node & Seg & ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdH _ _ _ _ _ _ B)as(y & v & Read2 & Call & ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;rewrite(Yyq a node 40 sl y Na Len Read2)in Call.
pose proof(Positive node sl Node Len)as Pos.
set(b:=set_var(strlit "sl")(ValWord sl)a)in *.
pose proof(YIA _ _ _ _ _ b v Call)as Clock.
destruct(Yhj _ _ _ _ _ _ _ Call)as(vs & pc & ls & rt & val & z & done0 & Args & Look & Run & Tail & ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")sl)by apply YaS.
destruct(Ydqk b vs seg sl S L Args)as(key & level & klen & K & Lv & Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")YaBV pc ls rt)by(exists vs;auto).
destruct(YbIx b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run)as(w & -> & _ & Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z))in *.
assert(Has:Ya after(strlit "pl")w /\ Ya after(strlit "sl")sl /\ Ya after(strlit "level")level).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl & Sl & Current).
assert(Length:Ya after(strlit "klen")klen)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply YbR5;[reflexivity|apply YbR5;[reflexivity|apply YbR5;[reflexivity|]]].
pose proof(YbcM after _ _ w sl Pl Sl)as Guard;destruct(bool_decide(w=sl))eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(Yrz _ _ _ _ Guard)in Tail.
exact(YiHG after done0 level klen sl Current Length Pl(conj Pos Bound)Tail).
- rewrite(Yn1 _ _ _ _ Guard)in Tail;eapply YeSR;[|exact Tail|];[reflexivity|].
apply(Yc2q s);[|exact Pending]. intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbcT.

Module QaCX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Local Opaque evaluate Yi.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YaY4 p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->Y33 s ->Y33 t.
Lemma YdEI p : forallb(fun k=>framed k p)cursor_keys=true -> YaY4 p.
Proof. intros C s t _;exact(YeSR p s t C). Qed.
Lemma Yg4I a b:YaY4 a ->YaY4 b ->YaY4(Seq a b).
Proof.
intros Left Right s t Site E Pre;destruct(Ypm _ _ _ _ E)as(u & A & B).
eapply(Right u t);[eapply reached_child;[exact Site|eapply seq_right_run;exact A]|exact B|].
eapply(Left s u);[eapply reached_child;[exact Site|constructor]|exact A|exact Pre].
Qed.
Lemma Yezs g a b:YaY4 a ->YaY4 b ->YaY4(If g a b).
Proof.
intros Left Right s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run g a b s w G))as Child.
destruct(negb _)in *;[exact(Left s t Child E Pre)|exact(Right s t Child E Pre)].
Qed.
Lemma dec_post k sh e p:YbaJ cursor_keys k=true ->YaY4 p ->YaY4(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(YbR5 k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(Yc2q s);[exact(unshadowed cursor_keys k s s v(proj1(Bool.negb_true_iff _)Good))|exact Pre].
Qed.
Definition YgL9:=forall s,reached root start Yanv s ->YdMG s.
Theorem Ykb6:code start=Yi ->YgL9 ->YaY4 Ysp.
Proof.
intros C P;assert(X:YaY4 Yanv)by(intros s t Here;exact(Yesu s t(YN _ _ C _ _ Here)(P s Here))).
assert(Y:YaY4 YaHS)by(intros s t _;exact(YdkG s t)).
apply Yezs;[apply YdEI;reflexivity|apply dec_post;[reflexivity|]].
apply Yg4I;[apply YdEI;reflexivity|apply Yg4I;[apply YdEI;reflexivity|]].
apply Yezs;[apply YdEI;reflexivity|apply Yezs;assumption].
Qed.
Definition YeBn remaining:=4+(4+YlO Yeq Ya5m)*(1+remaining).
Theorem priced_descent s r t k:code start=Yi ->YgL9 ->reached root start(While Yff Yeq)s ->
mapped s ->evaluate(While Yff Yeq,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(While Yff Yeq)s=Some k ->k<=YeBn(Ys2 s "level").
Proof.
intros C P Site M E NT W;apply(YjJk root start s r t k(YjJl root start(Ykb6 C P))Site M E NT W).
Qed.
End Remaining.
End QaCX.

Module QaEq.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qb3 Qdn Qb6 Q4G QxP Qkn QhB Qjs Qib QeI Qay Qdt.
Open Scope N_scope.
Import QkC Qlp QayZ QmR Qdz QQ.
Import QmY QG3 QbP QxP Qml.
Local Opaque Yi Y9t YeBd Yem5 Yetg.
Lemma YckB:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcNu:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One)],(Yh guestFn__mpt_delete_node_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbXj:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YaGw:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcNC:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
End QaEq.

Module QaNL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Definition Yanw:=Seq(While Yff Yeq)(panLang.Return(Var Local(strlit "result"))).
Definition YaBT k n p:=Dec(strlit k)One(Const(n2w n))p:prog 64.
Definition YaBW:=YaBT "result" 0(YaBT "slot" 0(YaBT "go" 1 Yanw)).
Example insertion_prologue_checked:Yh guestFn__mpt_insert_node=YaBW.
Proof. reflexivity. Qed.


Local Opaque YeBn.



Local Transparent YeBn.
End QaNL.

Module Qs8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import extra.
Import alist.
Import QaEq QaNL QaC.
Definition YdWw:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));
RField 1(Var Local(strlit "nk"));Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")].




Local Opaque Yi Yh.
Theorem Yk8o {F} (s:state 64 F)ptr n pc ls sh:
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) ->
entry_call s(strlit "_mpt_insert_node")YdWw pc ls sh ->code s=Yi ->
pc=Yh guestFn__mpt_insert_node /\
Ya(set_locals ls(dec_clock s))(strlit "klen")n /\
Ya(set_locals ls(dec_clock s))(strlit "level")(n2w 0).
Proof.
intros Pair(vs & Args & Lookup & Clock)Code.
cbn[YdWw OPT_MMAP eval]in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root")), (FLOOKUP(locals s)(strlit "vptr")), (FLOOKUP(locals s)(strlit "vlen"));try discriminate Args.
change(Some[v;ptr;ValWord n;ValWord(n2w 0);v0;v1]=Some vs)in Args.
injection Args as <-.
unfold lookup_code in Lookup.
rewrite Code,YckB in Lookup.
lazymatch type of Lookup with(if ?ok then _ else _)=_=>destruct ok eqn:Ok end.
2: discriminate Lookup.
injection Lookup as Pc Ls Sh.
subst pc ls sh.
split;[reflexivity|];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qs8.

Module QbO.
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
Import Qs8.
Import QaP.
Fixpoint mark_preserved key(p:prog 64) : bool :=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>mark_preserved key b
| Seq a b | If _ a b=>mark_preserved key a && mark_preserved key b
| Call(Some(None,None))_ _=>true
| Call(Some(Some(Local,name),None))_ _=>negb(bool_decide(key=name))
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| StoreByte _ _|Store32 _ _|panLang.Continue|panLang.Break=>true
| _=>false end.

Lemma YeIv {F} key p : mark_preserved key p=true -> @Ya5E F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YbA9,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(Ya8x key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|reflexivity];cbn[mark_preserved]in C;cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[mark_preserved]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as <- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- repeat match type of E with context[match ?scrut with _=>_ end]=>destruct scrut end;injection E as <- <-;reflexivity.
- repeat match type of E with context[match ?scrut with _=>_ end]=>destruct scrut end;injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ U ok).
+ rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- injection E as <- <-;reflexivity.
- injection E as <- <-;reflexivity.
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction];
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[mark_preserved]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+ injection E as <- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
eapply(Ya8x key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;contradiction];destruct(_ && _)%bool;injection E as <- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;contradiction.
Qed.
Definition erase_mark k(marks:list mlstring):=filter(fun x=>negb(bool_decide(x=k)))marks.
Definition surviving_marks p(marks:list mlstring):=filter(fun x=>mark_preserved x p)marks.
Definition YdlX k f(args:list(exp 64))marks:=
if bool_decide(f=strlit "heap_mark")then match args with[]=>k::marks|_=>erase_mark k marks end else erase_mark k marks.
Definition YcK8 f(args:list(exp 64))marks:=if bool_decide(f=strlit "heap_release")then
match args with[Var Local k]=>existsb(fun x=>bool_decide(x=k))marks|_=>false end else true.
Fixpoint YjK marks(p:prog 64):bool:=match p with
|Seq a b=>YjK marks a && YjK(surviving_marks a marks)b
|If _ a b=>YjK marks a && YjK marks b
|While _ b=>YjK(surviving_marks b marks)b
|Dec k _ _ b=>YjK(erase_mark k marks)b
|DecCall k _ f args b=>YcK8 f args marks && YjK(YdlX k f args marks)b
|Call(Some(_,Some(_, (k,b))))f args=>YcK8 f args marks && YjK(erase_mark k marks)b
|Call _ f args=>YcK8 f args marks
|_=>true end.
Definition YjCo(d:funname*(list(varname*shape)*(prog 64*shape))):=YjK[] (fst(snd(snd d))).
Example all_heap_releases_checked:forallb YjCo(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbO.

Module QkR.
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
Import Qs8.
Import QaP.
Import QbO Qdw QG.
Section Marks.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Ybck c(v:panSem.v 64):=exists st key sh tail,
reached root start(DecCall key sh(strlit "heap_mark") []tail)st /\
c<clock st /\ FLOOKUP(globals st)(strlit "heap_ptr")=Some v.
Lemma Yege c d v:d<=c ->Ybck c v ->Ybck d v.
Proof. intros H(st & key & sh & tail & Site & T & Ptr);exists st,key,sh,tail;repeat split;auto;lia. Qed.
Definition Ya6f names(s:state 64 F):=forall k,List.In k names ->
exists v,FLOOKUP(locals s)k=Some v /\ Ybck(clock s)v.
Lemma no_marks s:Ya6f[]s.
Proof. intros k[]. Qed.
Lemma Ygns names(s t:state 64 F)p r:
Ya6f names s ->evaluate(p,s)=(r,t) ->resumes r ->Ya6f(surviving_marks p names)t.
Proof.
intros Marks Run Ok k Inside;apply filter_In in Inside as[In Check];destruct(Marks k In)as[v[V B]].
exists v;split;[rewrite(YeIv k p Check s t r Run Ok);exact V|].
apply(Yege _ _ _(evaluate_clock _ _ _ _ Run)B).
Qed.
Lemma Yc6f names k(s t:state 64 F)v:Ya6f names s ->clock t<=clock s ->
Ya6f(erase_mark k names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Marks C x Inside;apply filter_In in Inside as[In Dif];apply Bool.negb_true_iff in Dif.
destruct(Marks x In)as[w[W B]];exists w;split;[|exact(Yege _ _ _ C B)].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dif;discriminate|exact W].
Qed.
Local Opaque Yi evaluate.
Lemma YhVq names k sh f args q(s t:state 64 F)b ls rt v:
code s=Yi ->reached root start(DecCall k sh f args q)s ->Ya6f names s ->
QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
Ya6f(YdlX k f args names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Code Site Marks(vs & Args & L & Clock)Run.
pose proof(evaluate_clock _ _ _ _ Run)as Spent;change(clock t<=clock s-1)in Spent.
assert(Le:clock t<=clock s)by lia;unfold YdlX.
destruct(bool_decide(f=strlit "heap_mark"))eqn:Name;[|exact(Yc6f _ _ _ _ _ Marks Le)].
apply bool_decide_spec in Name;subst f;destruct args as[|a args];[|exact(Yc6f _ _ _ _ _ Marks Le)].
change(Some[]=Some vs)in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,YM5 in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in Run;cbn[Yh guestFn_heap_mark body evaluate_body eval lookup_kvar globals set_locals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[w|]eqn:W;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as <- _|discriminate Run].
intros x In;destruct(decide(x=k))as[->|Ne].
- exists w;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
exists s,k,sh,q;split;[exact Site|split;[change(clock t<clock s);lia|exact W]].
- apply(Yc6f names k s t w Marks Le x);apply filter_In;split;[destruct In as[Eq|In];congruence || assumption|].
apply Bool.negb_true_iff;destruct(bool_decide(x=k))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity].
Qed.
End Marks.
End QkR.

Module Qk0.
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
Import Qs8.
Import QaP.
Import Qdw QbO QkR QG.
Lemma YkBp f ps p sh:
FLOOKUP Yi f=Some(ps,(p,sh)) ->YjK[]p=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(p,sh)) ->YjK[]p=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_heap_releases_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque Yi evaluate.
Lemma Ygm5 {F} (s:state 64 F)f args b ls sh:
code s=Yi ->QJ.entry_call s f args b ls sh ->YjK[]b=true.
Proof.
intros C(vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];exact(YkBp _ _ _ _ D).
Qed.
Lemma YjDk p names:surviving_marks p(surviving_marks p names)=surviving_marks p names.
Proof. unfold surviving_marks;induction names as[|x xs IH];[reflexivity|];cbn;destruct(mark_preserved x p)eqn:E;cbn;rewrite ?E,IH;reflexivity. Qed.
Section Paths.
Context {F:Type} (start:state 64 F).
Variable root:prog 64.
Hypothesis root_checked:YjK[]root=true.
Lemma YfM7 names s:Ya6f root start names s ->Ya6f root start names(dec_clock s).
Proof.
intros H k In;destruct(H k In)as[v[V Before]];exists v;split;[exact V|].
apply(Yege root start(clock s));[cbn[clock dec_clock set_clock];lia|exact Before].
Qed.
Theorem YgLK(p:prog 64)s:code start=Yi ->reached root start p s ->
exists names,YjK names p=true /\Ya6f root start names s.
Proof.
intros C Site;induction Site.
- exists[];split;[exact root_checked|apply no_marks].
- destruct IHSite as(names & Syn & Marks);pose proof(YN _ _ C _ _ Site)as Code.
destruct H;cbn[YjK]in Syn.
+ exists(erase_mark x names);split;[exact Syn|];apply(Yc6f root start names x s s val Marks(N.le_refl _)).
+ exists names;apply andb_true_iff in Syn;tauto.
+ exists(surviving_marks p names);apply andb_true_iff in Syn;split;[tauto|exact(Ygns root start names s u p None Marks H I)].
+ exists names;apply andb_true_iff in Syn;destruct(negb _);tauto.
+ exists[];split;[exact(Ygm5 s _ _ _ _ _ Code H)|apply no_marks].
+ exists[];split;[exact(Ygm5 s _ _ _ _ _ Code H)|apply no_marks].
+ exists(surviving_marks p names);split;[exact Syn|];apply YfM7.
intros x In;apply filter_In in In as[In _];exact(Marks x In).
+ exists(surviving_marks p names);split;[cbn[YjK];rewrite YjDk;exact Syn|].
apply(Ygns root start names(dec_clock s)u p r(YfM7 names s Marks)H2);destruct H3 as[->| ->];exact I.
+ exists(erase_mark key names);apply andb_true_iff in Syn as[_ Syn];split;[exact Syn|].
pose proof(evaluate_clock _ _ _ _ H0)as Cl;change(clock u<=clock s-1)in Cl.
exact(Yc6f root start names key s u exn Marks ltac:(lia)).
+ exists(YdlX key f args names);apply andb_true_iff in Syn;split;[tauto|].
eapply(YhVq root start);eassumption.
Qed.
Lemma Yf6V s args b ls sh names:
YcK8(strlit "heap_release")args names=true ->Ya6f root start names s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->code s=Yi ->
forall w,Ya(set_locals ls(dec_clock s))(strlit "m")w ->Ybck root start(clock s)(ValWord w).
Proof.
intros Check Values(vs & A & Lookup & _)Code w Arg.
unfold YcK8 in Check;destruct(decide(strlit "heap_release"=strlit "heap_release"));[|contradiction].
destruct args as[|a[|aa tail]];try discriminate Check;destruct a;try discriminate Check;destruct v;try discriminate Check.
apply existsb_exists in Check as(x & In & Eq);apply bool_decide_spec in Eq;subst x.
destruct(Values _ In)as[v[V Before]];cbn[OPT_MMAP eval]in A;rewrite V in A;injection A as <-.
unfold lookup_code in Lookup;rewrite Code,YbfC in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold Ya in Arg;cbn[locals set_locals list.ZIP list.MAP List.map]in Arg;rewrite FLOOKUP_FUPDATE_LIST in Arg.
change(Some v=Some(ValWord w))in Arg;injection Arg as ->;exact Before.
Qed.
Theorem YeWf kind args s b ls sh w:
code start=Yi ->reached root start(Call kind(strlit "heap_release")args)s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->
Ya(set_locals ls(dec_clock s))(strlit "m")w ->Ybck root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(YgLK _ _ C Site)as(names & Syn & Values).
refine(Yf6V s args b ls sh names _ Values Entry(YN _ _ C _ _ Site)w Arg).
destruct kind as[[dst[[tag[key handler]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
Qed.
Theorem YeVU k shape args q s b ls sh w:
code start=Yi ->reached root start(DecCall k shape(strlit "heap_release")args q)s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->
Ya(set_locals ls(dec_clock s))(strlit "m")w ->Ybck root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(YgLK _ _ C Site)as(names & Syn & Values).
apply andb_true_iff in Syn as[Checked _].
exact(Yf6V s args b ls sh names Checked Values Entry(YN _ _ C _ _ Site)w Arg).
Qed.
End Paths.
End Qk0.

Module QcA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qaw.
Open Scope N_scope.

Import Qdw Qae QqB QbL Qk0 QkR QbO QJ.
Local Opaque evaluate Yi.
Definition Yf4 {F} (s:state 64 F):=exists hp,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\YsP hp.
Lemma Yi3a {F} root(start s:state 64 F)w:
(forall st k sh tail,reached root start(DecCall k sh(strlit "heap_mark")[]tail)st ->
clock s<clock st ->Yf4 st) ->Ybck root start(clock s)(ValWord w) ->YsP w.
Proof.
intros H(st & k & sh & tail & Visit & Earlier & Value).
destruct(H _ _ _ _ Visit Earlier)as(hp & V & Range);rewrite V in Value;injection Value as ->;exact Range.
Qed.
Definition Yac3:=map strlit["mem_init";"alloc";"heap_release"].
Lemma Yi24 {F} (s t:state 64 F)bytes value:code s=Yi ->
Ya s(strlit "n")bytes ->Yf4 s ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return value),t) ->
Yf4 t.
Proof.
intros C Narg(hp & H & Lo & Cap & Align)E.
destruct(YdK _ _ _ _ C Narg E)as(p & P & Room & Upper & _ & _ & G).
rewrite H in P;injection P as <-;specialize(Room Cap);exists(Yaa hp bytes);split.
- rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold YsP;split;[lia|split;[exact Upper|apply aligned_align]].
Qed.
Lemma Yi3u {F} (s t:state 64 F)w v:Ya s(strlit "m")w ->
YsP w ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return v),t) ->Yf4 t.
Proof.
intros W B R;unfold Yh in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn[globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma Yi3f {F} (s t:state 64 F)f ps p rt tag v:
List.In f Yac3 ->FLOOKUP Yi f=Some(ps,(p,rt)) ->code s=Yi ->Yf4 s ->
evaluate(p,s)=(Some(Exception tag v),t) ->Yf4 t.
Proof.
intros In Decl C(hp & Ptr & Range)E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f Yace)by(cbv[Yac3 Yace List.map List.In]in *;tauto).
apply forallb_forall with(x:=f)in T;[|exact Member];unfold YbGq in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr")in T;[|left;reflexivity].
exists hp;split;[rewrite(YbUq _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Local Opaque Yi evaluate.
Lemma Yi3B {F} (s t:state 64 F)f args b ls sh v:
List.In f Yac3 ->lookup_code Yi f args=Some(b,(ls,sh)) ->code s=Yi ->
base_addr s=n2w sourceBase ->Yf4 s ->
(f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->YsP w) ->
evaluate(b,set_locals ls s)=(Some(panSem.Return v),t) ->Yf4 t.
Proof.
intros Listed Entry Code Base R Saved Run;cbn[Yac3 List.map List.In]in Listed.
destruct Listed as[<-|[<-|[<-|[]]]].
- assert(D:FLOOKUP Yi(strlit "mem_init")=Some([],(Yh guestFn_mem_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Entry;rewrite D in Entry;destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate Entry].
destruct(YeAe(set_locals ls s)t v Base Run)as(hp & fp & sp & (P & _) & Lo & Hi & _ & _ & _ & A & _).
exists hp;exact(conj P(conj Lo(conj Hi A))).
- assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D Entry)as(n & _ & NArg & ->).
exact(Yi24(set_locals ls s)t n v Code NArg R Run).
- destruct(YdY _ _ _ _ _ _ _ _ YbfC Entry)as(m & _ & M & ->).
exact(Yi3u(set_locals ls s)t m v M(Saved eq_refl m M)Run).
Qed.
End QcA.

Module Qcu.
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
Definition Y5D {a} (r:option(result a)):=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>False|_=>True end.
Definition Ya4R {F} lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
Y5D r ->lower<=clock t ->Yf4 s ->Yf4 t.
Definition Yex3 {F} lower p(s:state 64 F):=forall q u,child_run p s q u ->Ya4R lower q u.
Definition YhO p:=keeps_key(strlit "heap_ptr")(fun _=>true)p.
Lemma Yatx {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
Yf4 s ->Yf4 t.
Proof. intros E(hp & H & B);exists hp;rewrite E;auto. Qed.
Lemma Yi3d {F} kind k v(s:state 64 F):Yavd(strlit "heap_ptr")(Some(kind,k))=true ->
Yf4 s ->Yf4(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn[Yavd];intro Ne;apply bool_decide_spec in Ne.
apply Yatx;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate Yi Yf4.
Theorem Yi28 {F} lower kind f args(s:state 64 F):
YhO(Call kind f args)=true ->Yex3 lower(Call kind f args)s ->
Ya4R lower(Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(called_run kind _ _ _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|].
destruct kind as[[[[k key]|]h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
apply Yi3d;[unfold YhO in Q;change((true && (Yavd(strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>YhO b0|None=>true end))%bool=true)in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem Yi27 {F} lower key shape f args q(s:state 64 F):
Yex3 lower(DecCall key shape f args q)s ->Ya4R lower(DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(bound_run key shape _ _ q _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[res z]eqn:Tail;injection E as <- <-.
refine(Children _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T)_ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail)as Bound;change(clock z<=clock u)in Bound.
change(lower<=clock z)in Lower;lia.
Qed.
End Qcu.

Module Qpw.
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
Import Qcu.
Lemma Ycta k:forallb(entry_ok k(fun _=>false))(functions guestAst)=true.
Proof. apply forallb_forall;intros item In;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yizv {F} lower p(s:state 64 F):
code s=Yi ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->Ya4R lower p s.
Proof. intros C Q r t E _ _;apply Yatx;exact(Yao _ _(Ycta _) (p,s)C Q _ _ E). Qed.
Theorem Yi3y {F} lower p(s:state 64 F):
code s=Yi ->YhO p=true ->Yex3 lower p s ->Ya4R lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply Yizv;[exact C|exact Q]|apply Yi28;assumption|apply Yi27;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
exact(Children _ _(dec_run _ _ _ _ _ _ V Sh)_ _ B Ok Low Range).
- destruct(evaluate(p1,s))as[[x|]u]eqn:B.
+ injection E as <- <-;exact(Children _ _(seq_left_run p1 p2 s)_ _ B Ok Low Range).
+ refine(Children _ _(seq_right_run _ _ _ _ B)_ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _(seq_left_run p1 p2 s)_ _ B I ltac:(lia)Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G)as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s))as[exit u]eqn:B;pose proof(Children _ _(while_body_run _ _ _ _ G Nz K)exit u B)as Body.
destruct exit as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End Qpw.

Module QaN.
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
Import Qs8.
Import QaP.
Import Qdw QbO QkR QG.
Import Qk0 QcA Qbw.
Lemma YA8 {F} p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
intro Step;pose proof(YLd _ _ _ _ Step);unfold eval_lt in *;cbn[fst snd]in *;lia.
Qed.
Lemma YaH {F} root(start:state 64 F)p s:reached root start p s ->clock s<=clock start.
Proof. intro Path;induction Path;[lia|eapply N.le_trans;[apply(YA8 _ _ _ _ H)|assumption]]. Qed.
Section Induction.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YcoK(p:prog 64)args:=match p with
|Call _ f xs|DecCall _ _ f xs _=>f=strlit "heap_release" /\xs=args|_=>False end.
Definition YWD lower:=forall p s args b ls sh w,
reached root start p s ->YcoK p args ->lower<=clock s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->
Ya(set_locals ls(dec_clock s))(strlit "m")w ->YsP w.
Definition Yf6I lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[]tail)s ->lower<=clock s ->Yf4 s.
Lemma YgRT lower:code start=Yi ->YjK[]root=true ->
Yf6I(lower+1) ->YWD lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:Ybck root start(clock s)(ValWord w)).
{ destruct p;cbn[YcoK]in Release;try contradiction;destruct Release as[-> ->].
- eapply YeWf;eassumption.
- eapply YeVU;eassumption. }
apply(Yi3a root start s w);[|exact Old];intros st k sh0 tail Site Before;eapply Capt;[exact Site|lia].
Qed.
Theorem Yal0:
code start=Yi ->YjK[]root=true ->
(forall lower,YWD lower ->Yf6I lower) ->
YWD 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->YWD lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(YaH _ _ _ _ Site);lia.
- apply(YgRT lower C Check);apply Propagate.
apply(IH(fuel-1)ltac:(lia) (lower+1));lia. }
apply(R(clock start+1)0);lia.
Qed.
End Induction.
End QaN.

Module Qn3.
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
Import Parameters.
Open Scope N_scope.


Import Qah QcA.
Import QT Qcu QbL QqB.
Fixpoint writer_exit_check(normal:bool) (p:prog 64):bool:=match p with
|panLang.Skip|Assign _ _ _|Call(Some(None,None))_ _=>normal
|panLang.Return _=>true
|Seq a b=>writer_exit_check true a &&writer_exit_check normal b
|Dec _ _ _ b=>writer_exit_check normal b
|If _ a b=>writer_exit_check normal a &&writer_exit_check normal b
|_=>false end.
Definition YhBU {a} normal(r:option(result a)):=match r with
|None=>normal=true|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Local Opaque evaluate Yi.
Lemma YbSV {F} p:forall normal,writer_exit_check normal p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->YhBU normal r.
Proof.
induction p;intros ok Q st t r Run;cbn[writer_exit_check]in Q;try discriminate Q;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- injection Run as <- <-;exact Q.
- destruct(eval st e)as[val|];[|injection Run as <- <-;exact I];destruct(bool_decide _);[|injection Run as <- <-;exact I].
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as <- <-;exact(IHp _ Q _ _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;exact Q || exact I.
- apply andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[x|]u]eqn:L.
+ injection Run as <- <-;pose proof(IHp1 _ A _ _ _ L)as H;destruct x;exact H.
+ exact(IHp2 _ B _ _ _ Run).
- apply andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection Run as <- <-;exact I].
destruct(negb _);[exact(IHp1 _ A _ _ _ Run)|exact(IHp2 _ B _ _ _ Run)].
- destruct o as[[[dest|][handler|]]|];try discriminate Q.
destruct(OPT_MMAP _ _);[|injection Run as <- <-;exact I];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection Run as <- <-;exact I].
destruct(clock st=?0);[injection Run as <- <-;exact I|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try destruct(negb _)in Run;injection Run as <- <-;exact Q || exact I.
- destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;exact I.
Qed.
Lemma YfkC f ps p sh:List.In f Yac3 ->FLOOKUP Yi f=Some(ps,(p,sh)) ->writer_exit_check false p=true.
Proof.
intro Listed;cbn[Yac3 List.map List.In]in Listed;destruct Listed as[<-|[<-|[<-|[]]]].
all: lazymatch goal with |- FLOOKUP Yi ?name = _ -> _ =>
let b:=match name with strlit "mem_init"=>constr:(guestFn_mem_init)|strlit "alloc"=>constr:(guestFn_alloc)|_=>constr:(guestFn_heap_release)end in
let D:=fresh "D" in assert(D:exists ps rt,FLOOKUP Yi name=Some(ps,(Yh b,rt)))by
(eexists;exists One;vm_compute;reflexivity);destruct D as(params0 & rt0 & D);rewrite D;intros[= <- <- <-];reflexivity end.
Qed.
Lemma YlSR {F} lower f args b ls sh(s:state 64 F):
List.In f Yac3 ->lookup_code Yi f args=Some(b,(ls,sh)) ->code s=Yi ->base_addr s=n2w sourceBase ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->Qdw.YsP w) ->
Ya4R lower b(set_locals ls s).
Proof.
intros In Lookup C Base Marks r t E Ok Low Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(YbSV body false(YfkC f ps body rt In D)_ _ _ E)as Exits.
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- refine(Yi3B s t f args body ls sh v In Lookup C Base Range(Marks _)E).
pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock s)in Bound;lia.
- exact(Yi3f(set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qn3.

Module Qp3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qah QN QbU QT.
Open Scope N_scope.
Definition Ybbr k:=map fst(filter(fun item=>negb(keeps_key k(fun _=>true) (fst(snd(snd item))))) (functions guestAst)).
Example writer_lists:
(Ybbr(strlit "heap_ptr"),Ybbr(strlit "frame_mem_ptr"),Ybbr(strlit "scratch_ptr"))=
(map strlit["mem_init";"alloc";"heap_release"],map strlit["mem_init";"frame_mem_alloc";"frame_mem_release"],
map strlit["mem_init";"scratch_alloc";"scratch_release"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YfP8 k f ps body rt:
FLOOKUP Yi f=Some(ps,(body,rt)) ->List.In f(Ybbr k) \/keeps_key k(fun _=>true)body=true.
Proof.
intro L;destruct(keeps_key k(fun _=>true)body)eqn:K;[right;reflexivity|left].
unfold Ybbr;apply in_map_iff;exists(f,(ps,(body,rt)));split;[reflexivity|apply filter_In;split;[|cbn[fst snd];rewrite K;reflexivity]].
unfold Yi in L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(alist.ALOOKUP _ _)as[x|]eqn:A;[|discriminate].
injection L as ->;apply alist.ALOOKUP_In in A;apply List.in_rev in A;exact A.
Qed.
End Qp3.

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
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Definition YJ(p:prog 64)f args:=match p with
|Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Definition Ycl7 {F} p(s:state 64 F)q u:=exists f args ls sh,
List.In f Yac3 /\YJ p f args /\entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Local Opaque Yi evaluate Ybbr.
Lemma Yi3i f ps q rt:FLOOKUP Yi f=Some(ps,(q,rt)) ->
List.In f Yac3 \/YhO q=true.
Proof.
intro D;destruct(YfP8(strlit "heap_ptr")f ps q rt D)as[Writer|Safe];[left|right;exact Safe].
pose proof(f_equal(fun z=>fst(fst z))writer_lists)as H;cbn[fst]in H;rewrite H in Writer;exact Writer.
Qed.
Lemma Ydy6 {F} p(s:state 64 F)q f args ls sh:
YJ p f args ->entry_call s f args q ls sh ->code s=Yi ->
YhO q=true \/Ycl7 p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(Yi3i _ _ _ _ D)as[Writer|Normal];[right;exists f,args,ls,sh;auto|auto].
Qed.
Lemma Yb0u {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->YhO p=true ->
YhO q=true \/Ycl7 p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q];cbn[YhO keeps_key]in Q.
all:try solve[left;apply andb_true_iff in Q;tauto|left;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply Ydy6;[split;reflexivity|exact H|exact C].
- eapply Ydy6;[split;reflexivity|exact H|exact C].
- left;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Lemma YOq {F} root(start:state 64 F)p s:reached root start p s ->base_addr s=base_addr start.
Proof.
intro Path;induction Path;[reflexivity|];rewrite <-IHPath;destruct H;try reflexivity.
all:match goal with R:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))end.
Qed.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis C:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YWD root start lower.
Lemma YdPe p s q u:reached root start p s ->Ycl7 p s q u ->Ya4R lower q u.
Proof.
intros Site(f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(YN _ _ C _ _ Site)as Code;pose proof L as Lookup;rewrite Code in Lookup.
refine(YlSR lower f vs q ls sh(dec_clock s)In Lookup Code(eq_trans(YOq _ _ _ _ Site)Base)_).
intros Low -> w M;refine(Releases p s args q ls sh w Site _ _ _ M).
- destruct p;exact Here.
- change(lower<=clock s-1)in Low;lia.
- exists vs;auto.
Qed.
Theorem Yvw x:reached root start(fst x)(snd x) ->YhO(fst x)=true ->Ya4R lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YN _ _ C _ _ Site)as Code;apply(Yi3y lower p s Code Normal).
intros q u Edge;destruct(Yb0u p s q u Edge Code Normal)as[Safe|W].
- exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YdPe _ _ _ _ Site W).
Qed.
End Post.
End Qao.

Module Qch.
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
Definition Yi6(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>marked a || marked b
|Dec _ _ _ a|DecCall _ _ _ _ a=>marked a
|While _ a=>marked a || marked p
|Call(Some(_,Some(_,(_,a))))_ _=>marked a
|_=>false end.
Definition YhI(p:prog 64):=Yi6 p &&negb(allowed_parent p).
Definition YqF(d:funname*(list(varname*shape)*(prog 64*shape))):=
negb(marked(fst(snd(snd d)))) || allowed_call(fst d).
Hypothesis declarations:forallb YqF(functions guestAst)=true.
Hypothesis parents:forallb(YaE YhI(fun _=>true))(functions guestAst)=true.
Lemma Ylvd fs f ps q sh:forallb YqF fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof.
intros Checks D B;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checks;specialize(Checks _ V).
unfold YqF in Checks;cbn[fst snd]in Checks;rewrite B in Checks;exact Checks.
Qed.
Lemma Yjhd f ps q sh:FLOOKUP Yi f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof. exact(Ylvd(functions guestAst)f ps q sh declarations). Qed.
Local Opaque guestAst Yi.
Lemma Yakc {F} (s:state 64 F)f args b ls rt:code s=Yi ->
entry_call s f args b ls rt ->marked b=true ->allowed_call f=true.
Proof.
intros C(vs & A & L & Tick)B;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(Yjhd f ps q sh D B).
Qed.
Local Opaque Yi.
Theorem Ygb {F} root(start s:state 64 F)q:
code start=Yi ->excludes_site YhI(fun _=>true)root=true ->marked root=false ->
reached root start q s ->marked q=true ->
exists p u,reached root start p u /\child_run p u q s /\
(allowed_parent p=true \/exists f args ls rt,allowed_call f=true /\YJ p f args /\
entry_call u f args q ls rt /\s=set_locals ls(dec_clock u)).
Proof.
intros C Good Off R M;inversion R as[|p u q' v At Edge];subst;[congruence|].
exists p,u;split;[exact At|split;[exact Edge|]].
pose proof(YaT _ _ parents root start p u C Good At)as Safe.
assert(Parent:Yi6 p=true ->allowed_parent p=true).
{ intro K;unfold YhI in Safe;rewrite K in Safe;destruct(allowed_parent p);[reflexivity|discriminate Safe]. }
pose proof(YN _ _ C _ _ At)as Cu.
destruct Edge;try solve[left;apply Parent;exact M].
- left;apply Parent;cbn[Yi6];rewrite M;reflexivity.
- left;apply Parent;cbn[Yi6];rewrite M;apply orb_true_r.
- left;apply Parent;cbn[Yi6];destruct(negb _)in M;rewrite M;[reflexivity|apply orb_true_r].
- right;exists f,args,ls,rt;split;[eapply Yakc;eassumption|split;[split;reflexivity|auto]].
- right;exists f,args,ls,rt;split;[eapply Yakc;eassumption|split;[split;reflexivity|auto]].
- left;apply Parent;cbn[Yi6];rewrite M;reflexivity.
- left;apply Parent;cbn[Yi6];rewrite M;apply orb_true_r.
Qed.
End incoming.
End Qch.

Module Qe7.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YrI {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\Yx t=Yx last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End)as(t & Tail & Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite H0;destruct(bool_decide _)eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End)as(t & Tail & Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End)as(t & Tail & Mem).
destruct H0 as(vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End Qe7.

Module Qcl.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaa QaQ Q7i QN QT Qay Qb3 Qb6 Qdn QpK QQ QaM Qbu QaB Qdt QaH.
Open Scope N_scope.
Definition start_call:prog 64:=Call(Some(None,None))(strlit "frame_start")[].
Definition Ycq:=Seq start_call YDi.
Example root_frame_launch_path:prefix_target(Ylj "frame_start") []prepared=Some Ycq.
Proof. reflexivity. Qed.
Definition Ye9j:=before_mark(Ylj "frame_start")prepared.







Import panProps.
Import extra.
Import option.
Import QJ Qa8 Qav Qam Qc2 QdG Qbl.
Local Opaque Yi evaluate source_work.







Definition returned_work {F} root(s:state 64 F)p j:=exists entry mid rv,
reached root s p entry /\mapped entry /\evaluate(p,entry)=(Some(panSem.Return rv),mid) /\source_work YI p entry=Some j.
Import Qe7 Qag.
End Qcl.

Module QnT.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Inductive arena_kind:=ScratchMark|FrameMark.
Definition Yd1L a:=match a with ScratchMark=>strlit "scratch_mark"|FrameMark=>strlit "frame_mem_mark" end.
Definition Ye0R a:=match a with ScratchMark=>strlit "scratch_release"|FrameMark=>strlit "frame_mem_release" end.
Definition YjCF a(key:mlstring) (off:word 64):=let n:=w2n off in
(bool_decide(key=strlit "out") && (n=?match a with ScratchMark=>80|FrameMark=>88 end)) ||
(bool_decide(key=strlit "rec") && (n=?match a with ScratchMark=>48|FrameMark=>56 end)) ||
(bool_decide(key=strlit "child") && (n=?match a with ScratchMark=>208|FrameMark=>224 end)).
Definition Yb8k a(e:exp 64):=match e with
|panLang.Load One(Op Add[Var Local key;panLang.Const off])=>YjCF a key off|_=>false end.
Definition YeDJ a(e:exp 64)names:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))names|_=>Yb8k a e end.
Definition YfqZ a f(args:list(exp 64))names:=
if bool_decide(f=Ye0R a)then match args with[e]=>YeDJ a e names|_=>false end else true.
Definition Yg8a a k e names:=if Yb8k a e then k::names else erase_mark k names.
Definition Ylew a k f(args:list(exp 64))names:=
if bool_decide(f=Yd1L a)then match args with[]=>k::names|_=>erase_mark k names end else erase_mark k names.
Definition Yg8f k(d:option(varkind*varname)):=match d with Some(Local,x)=>negb(bool_decide(k=x))|_=>true end.
Fixpoint Yf3 k(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>Yf3 k a &&Yf3 k b
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>Yf3 k q
|panLang.Call(Some(dst,Some(_, (x,h))))_ _=>Yg8f k dst && negb(bool_decide(k=x)) && Yf3 k h
|_=>mark_preserved k p end.
Definition Ydwv p(names:list mlstring):=filter(fun x=>Yf3 x p)names.
Definition YiPf a f:=match a with ScratchMark=>bool_decide(f=strlit "_decode_witness_node_mpt")|FrameMark=>false end.
Definition YcGi a f(args:list(exp 64))names:=YfqZ a f args names &&
if YiPf a f then match args with[_;_;_;e]=>YeDJ a e names|_=>false end else true.
Fixpoint arena_sources a names(p:prog 64):bool:=match p with
|Seq l r=>arena_sources a names l &&arena_sources a(Ydwv l names)r
|If _ l r=>arena_sources a names l &&arena_sources a names r
|While _ b=>arena_sources a(Ydwv b names)b
|Dec k _ e b=>arena_sources a(Yg8a a k e names)b
|DecCall k _ f args b=>YcGi a f args names &&arena_sources a(Ylew a k f args names)b
|panLang.Call(Some(_,Some(_, (k,b))))f args=>YcGi a f args names &&arena_sources a(erase_mark k names)b
|panLang.Call _ f args=>YcGi a f args names
|_=>true end.
End QnT.

Module Qoj.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT.
Local Opaque evaluate.
Lemma YleJ {F} k dst tag x h f args(s:state 64 F):
Yg8f k dst=true ->k<>x ->@Ya5E F k h ->
forall res t,evaluate(panLang.Call(Some(dst,Some(tag,(x,h))))f args,s)=(res,t) ->resumes res ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Dest Other Keep res t R Ok;rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(OPT_MMAP _ _);[|injection R as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection R as <- <-;contradiction].
destruct(clock s=?0);[injection R as <- <-;contradiction|];rewrite fix_clock_evaluate in R.
destruct(evaluate(b,_))as[[v|]u];[destruct v|];try solve[injection R as <- <-;contradiction].
- destruct(negb _)in R;[injection R as <- <-;contradiction|];destruct dst as[[vk key]|];[|injection R as <- <-;reflexivity].
destruct(is_valid_value _ _ _ _)in R;injection R as <- <-;[|contradiction];destruct vk;[|reflexivity].
apply Bool.negb_true_iff in Dest;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dest;discriminate|reflexivity].
- destruct(bool_decide _)in R;[|injection R as <- <-;contradiction].
destruct(FLOOKUP _ _)in R;[|injection R as <- <-;contradiction];destruct(_ && _)%bool in R;[|injection R as <- <-;contradiction].
rewrite(Keep _ _ _ R Ok);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ylc {F} key p:Yf3 key p=true ->@Ya5E F key p.
Proof.
revert p;fix Rec 1;intro p;destruct p;intro Q;try solve[apply YeIv;exact Q|apply YbA9,Rec,Q].
all:try lazymatch goal with |- Ya5E _(panLang.Call ?kind _ _)=>destruct kind as[[dst[[tag[binding handler]]|]]|];try solve[apply YeIv;exact Q];
cbn[Yf3]in Q;apply andb_true_iff in Q as[Pair H];apply andb_true_iff in Pair as[D N];
intros st t r E O;eapply(YleJ key dst tag binding handler _ _ st);[exact D|apply Bool.negb_true_iff in N;intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|apply Rec;exact H|exact E|exact O]end.
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(Ya8x key m st u);[exact(Rec p Q _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[r1|]u]eqn:U.
+ injection E as <- <-;exact(Rec p1 A _ _ _ U ok).
+ rewrite(Rec p2 B _ _ _ E ok);exact(Rec p1 A _ _ _ U I).
- apply andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(Rec p1 A _ _ _ E ok)|exact(Rec p2 B _ _ _ E ok)].
- destruct(OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:U;injection E as <- <-.
eapply(Ya8x key m st z);[exact(Rec p Q _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qoj.

Module QJM.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Definition Ydh5 a:=match a with ScratchMark=>strlit "scratch_ptr"|FrameMark=>strlit "frame_mem_ptr" end.
Lemma mark_lookup a:FLOOKUP Yi(Yd1L a)=Some([],(panLang.Return(Var Global(Ydh5 a)),One)).
Proof. destruct a;vm_compute;reflexivity. Qed.










Local Opaque evaluate Yi.
Lemma YjCq {F} a f args b ls sh(s u:state 64 F)v:
f=Yd1L a ->args=[] ->code s=Yi ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->FLOOKUP(globals s)(Ydh5 a)=Some v.
Proof.
intros -> -> C(vs & A & L & _)E;change(Some[]=Some vs)in A;injection A as <-.
unfold lookup_code in L;rewrite C,mark_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
rewrite evaluate_eqn in E;cbn[evaluate_body eval lookup_kvar globals set_locals set_clock dec_clock]in E.
destruct(FLOOKUP(globals s)(Ydh5 a))as[w|];[|discriminate E].
destruct(_<=?_)in E;[injection E as -> _;reflexivity|discriminate].
Qed.
End QJM.

Module QJD.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Import QJM QcA.
Definition Yhmk(p:prog 64)e:=match p with
|Dec _ _ rhs _=>rhs=e |panLang.Call _ _ args|DecCall _ _ _ args _=>List.In e args|_=>False end.
Inductive arena_origin {F} a root(start:state 64 F)v:Prop:=
|origin_capture k sh q s:reached root start(DecCall k sh(Yd1L a)[]q)s ->
FLOOKUP(globals s)(Ydh5 a)=Some v ->arena_origin a root start v
|origin_record p s e:reached root start p s ->Yhmk p e ->Yb8k a e=true ->
eval s e=Some v ->arena_origin a root start v.








Lemma Yk43 {F} (s:state 64 F)x y z e b ls sh:
entry_call s(strlit "_decode_witness_node_mpt")[x;y;z;e]b ls sh ->code s=Yi ->
exists val,eval s e=Some val /\FLOOKUP ls(strlit "mark")=Some val.
Proof.
intros(vs & A & L & _)C;cbn[OPT_MMAP]in A.
destruct(eval s x),(eval s y),(eval s z),(eval s e)eqn:E;try discriminate A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eexists;split;[reflexivity|cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Local Opaque Yi evaluate.
End QJD.

Module QxI.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Local Opaque guestAst.




Local Opaque evaluate Yi.
Section Sources.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Variable Checked:arena_sources a[]root=true.
Variable Code:code start=Yi.
Let Origin:=arena_origin a root start.


Definition YgRV(p:prog 64)f args:=match p with
|panLang.Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Lemma Y8O p f args names:YgRV p f args ->arena_sources a names p=true ->YfqZ a f args names=true.
Proof.
destruct p;cbn[YgRV];try contradiction;intros[-> ->]H;cbn[arena_sources]in H.
- destruct o as[[dst[[tag[k h]]|]]|];try apply andb_true_iff in H as[H _];unfold YcGi in *;tauto || (apply andb_true_iff in H;tauto).
- apply andb_true_iff in H as[A _];unfold YcGi in A;apply andb_true_iff in A;tauto.
Qed.


End Sources.
End QxI.

Module QAb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.

Import Parameters SourceSemantics.
Import Qae Qaw QQ QZ QYp QaFx.
Open Scope N_scope.

Definition Yb6w(p:word 64) :=
sourceBase<=w2n p /\ w2n p+416<=scratchStart /\ aligned 3 p=true.
Lemma Y5E(p:word 64) :
sourceBase<=w2n p -> w2n p<scratchStart -> aligned 3 p=true -> ordinaryDomain p.
Proof.
intros Low High Align;apply aligned_iff in Align;change(w2n p mod 8=0)in Align.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n p-sourceBase)/8);split.
- change(p=(n2w sourceBase+n2w((w2n p-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n p)at 1;f_equal.
unfold sourceBase in *;lia.
- change((w2n p-2701131776)/8<3888119741);change(w2n p<2952790016)in High;lia.
Qed.
Lemma YeRT {F} (s:state 64 F)p : mapped s -> Yb6w p -> YxS s p.
Proof.
intros[_ Dom] (Low & Room & A)j k J K;cbn zeta.
assert(Val:w2n(p+n2w(32*j+8*k))%w=w2n p+(32*j+8*k)).
{ apply Yq;change(dimword 64)with 18446744073709551616;change(w2n p+416<=2952790016)in Room;lia. }
assert(Al:aligned 3(p+n2w(32*j+8*k))%w=true).
{ apply aligned_iff in A;apply aligned_iff;rewrite Val;change((w2n p+(32*j+8*k))mod 8=0);change(w2n p mod 8=0)in A;lia. }
split;[exact Al|rewrite Dom;apply Y5E;try rewrite Val;lia || assumption].
Qed.
Definition YY4(hp:word 64)i :=(hp+n2w(416*i))%w.
Lemma YjMm hp : aligned 3 hp=true -> w2n hp<=scratchStart ->
w2n(Yaa hp(n2w 416))=w2n hp+416.
Proof.
intros A B;apply aligned_iff in A;change(w2n hp mod 8=0)in A;change(w2n hp<=2952790016)in B.
unfold Yaa;rewrite w2n_align;change(w2n(hp+n2w 423)%w/8*8=w2n hp+416).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YcHL hp i : w2n hp+416*i<dimword 64 -> w2n(YY4 hp i)=w2n hp+416*i.
Proof. apply Yq. Qed.
Definition YbIF(hp:word 64) := sourceBase<=w2n hp /\ w2n hp+2496<=scratchStart /\ aligned 3 hp=true.
Lemma YeBX hp i:YbIF hp -> i<6 -> Yb6w(YY4 hp i).
Proof.
intros(Low & Cap & A)I;assert(Addr:w2n(YY4 hp i)=w2n hp+416*i)by(apply YcHL;change(w2n hp+2496<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite Addr;lia|split;[rewrite Addr;lia|]];apply aligned_iff;apply aligned_iff in A;rewrite Addr;change((w2n hp+416*i)mod 8=0);change(w2n hp mod 8=0)in A;lia.
Qed.
End QAb.

Module Qa7T.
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
Import QT QN QAb QhD Qaw Qae Qdw QhI QQ QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YOO:=List.map strlit["r0";"r1";"s0";"s1";"q";"tmp"].
Fixpoint Ybnt names(tail:prog 64) :=
match names with[]=>tail | key::rest=>DecCall key One(strlit "alloc") [panLang.Const(n2w 416)] (Ybnt rest tail)end.
Definition YajV:=match Yh guestFn_fq12_inv with
|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ tail))))))=>tail
|_=>panLang.Skip end.
Example checked_allocation_prefix:Yh guestFn_fq12_inv=
DecCall(strlit "mark")One(strlit "heap_mark") [] (Ybnt YOO YajV).
Proof. reflexivity. Qed.
Fixpoint bind_arrays(hp:word 64)offset names(ls:fmap decname(v 64)) :=
match names with[]=>ls|key::rest=>bind_arrays hp(offset+1)rest(ls |+ (key,ValWord(YY4 hp offset)))end.
Definition YcYA {F} (s:state 64 F)hp :=
forall name idx,List.nth_error YOO idx=Some name -> Ya s name(YY4 hp(N.of_nat idx)).







Lemma Ylc0 {F} (s:state 64 F)hp ls :
locals s=bind_arrays hp 0 YOO ls -> YcYA s hp.
Proof.
intros L name idx H;unfold Ya;rewrite L;do 6(destruct idx as[|idx];[injection H as <-;cbn[YOO List.map bind_arrays];rewrite !FLOOKUP_UPDATE;reflexivity|]).
destruct idx;discriminate H.
Qed.
End Qa7T.
