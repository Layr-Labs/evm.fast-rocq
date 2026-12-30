From Candidate Require Import ProofBatch0063 ProofBatch0013 ProofBatch0012 ProofBatch0000 ProofBatch0004 ProofBatch0014 ProofBatch0022 ProofBatch0005 ProofBatch0064 ProofBatch0024 ProofBatch0059 ProofBatch0008 ProofBatch0058 ProofBatch0043 ProofBatch0056 ProofBatch0055 ProofBatch0047 ProofBatch0054 ProofBatch0034 ProofBatch0051 ProofBatch0023 ProofBatch0015 ProofBatch0018 ProofBatch0026 ProofBatch0045 ProofBatch0038 ProofBatch0039 ProofBatch0011 ProofBatch0060 ProofBatch0030 ProofBatch0052 ProofBatch0053 ProofBatch0006 ProofBatch0061 ProofBatch0046 ProofBatch0042 ProofBatch0035 ProofBatch0062 ProofBatch0009 ProofBatch0044 ProofBatch0001 ProofBatch0036 ProofBatch0027 ProofBatch0007 ProofBatch0033 ProofBatch0019 ProofBatch0049 ProofBatch0037 ProofBatch0029 ProofBatch0050 ProofBatch0003 ProofBatch0016 ProofBatch0040 ProofBatch0028 ProofBatch0057 ProofBatch0025 ProofBatch0032 ProofBatch0041 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaDJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad QaB Qac Qat.
Import Q0o Qao QJ Qaf Qa3 Qfe QgM QOW QbN Qd9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaPH(family:funname->bool)(p:prog 64):bool:=
match p with Skip|Assign Local _ _|panLang.Return _=>true
|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>family f |_=>false end.
Definition Yb9q {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)p f args:=
forall s body ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->P t.
Theorem Yh0p {F} root(en:state 64 F)(P:state 64 F->Prop)family:
normal_region_check(YaPH family)family root=true ->
(forall s t,Yl t=Yl s ->P s ->P t) ->
(forall p f args,family f=true ->YJ p f args ->Yb9q root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YaPH family p=true ->YPw root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YaPH]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
- destruct v;try discriminate;destruct(YcU _ _ _ _ Run)as(x & _ & ->);eapply(Same u);[reflexivity|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+ destruct(YqM _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
eapply(Same z);[reflexivity|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YE6 _ _ _ _ _ Run)))|exact Body].
+ destruct(call_none _ _ _ _ Run)as(body & ls & rt & val & z & Enter & Body & ->).
eapply(Same z);[reflexivity|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(Yb4A root en P(YaPH family)family Same Atom Bind q s Check Initial Site)as[(_ & Done)|(p & u & Leaf & At & Own & Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(? & ? & Edge & _)];[exact Own|].
inversion Edge;subst;cbn[YaPH]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
End QaDJ.

Module QaBi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Qbo6 QbNq Qoi Qcd QwO Qaq Qa4 QaG Qar QaS QhU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YyT {F} primary secondary(protect:word 64->Prop)(s:state 64 F):=
exists hp r peer,Yo s hp /\w2n hp<=w2n Yy /\Yv r=primary /\Yv peer=secondary /\
Yas r=20 /\Yas peer=20 /\YaM s hp r /\YaM s hp peer /\Yat(YV peer)r /\
forall a,protect a ->YaKM hp r a /\YaKM hp peer a.
Lemma YdRE {F} primary secondary protect(s:state 64 F):
YyT primary secondary protect s ->YyT secondary primary protect s.
Proof.
intros(hp & r & peer & H & L & A & B & X & Y & R & Q & Apart & P).
exists hp,peer,r;split;[exact H|split;[exact L|split;[exact B|split;[exact A|split;[exact Y|split;[exact X|split;[exact Q|split;[exact R|split;[exact(YCx _ _ Apart)|]]]]]]]]].
intros a Hit;destruct(P a Hit);auto.
Qed.
Lemma Yc82(hp stop:word 64)row a:
w2n hp<=w2n stop ->YaKM hp row a ->YaKM stop row a.
Proof.
intros Grow(b & n & Low & Sz & Top & Apart & Own);exists b,n;split;[exact Low|split;[exact Sz|split;[lia|exact(conj Apart Own)]]].
Qed.
Theorem YgSX {F}(s t:state 64 F)primary secondary protect key value ret:
YyT primary secondary protect s ->(forall hp,Yo s hp ->aligned 3 hp) ->
w2n key+20+7<=w2n primary ->mapped s ->Ya s(strlit "t")primary ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YyT primary secondary protect t /\forall a,protect a ->memory t a=memory s a.
Proof.
intros(hp & r & peer & H & Lim & <- & <- & Size & Bytes & Row & Peer & Apart & Protect)A Fit M T K V Run.
rewrite <-Size in Fit.
split;[|intros a Hit;exact(YF4 s t hp r key value ret a(proj1 Row)H Lim M T K V Run(proj1(Protect a Hit)))].
assert(Alloc:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YF6(w2n hp)s t _ M Alloc Run Logic.I)as(top & Ptr & Grow & Limit).
destruct(YgtD s t hp r peer key value ret Row Peer Apart H(A hp H)Lim Fit M T K V Run)as(P & [Same|(nodes & ord & stop & S & Al & New & Siblings)]).
- exists top,r,peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact(Ya2H _ hp top _ Same Grow)|split;[exact(Ya2H _ hp top _ P Grow)|split;[exact Apart|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X & Y);split;apply(Yc82 hp top);assumption.
- unfold Yo in S;rewrite Ptr in S;injection S as <-.
exists top,(relocated_row r hp nodes ord),peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact New|split;[exact(Ya2H _ hp top _ P Grow)|split;[exact Siblings|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X & Y);split;[exact(YjJT t hp top r nodes ord a(proj1 New)Grow X)|exact(Yc82 hp top peer a Grow Y)].
Qed.
End QaBi.

Module QaBz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import Qavk QaDI Qbo6 QbI Qa9 Qbb QaO Qe0 Qa4 QaG Qar Qcd QnD QcD Qaq Qbf QlG QJ Qa3 QaBy Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YoY:prog 64:=match YDN with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example new_decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YkHT {F}(en caller:state 64 F)hp cache target:
mapped en ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaM en hp cache ->
target<>YDN ->lreach YDN en target caller ->
exists u last roots,Yv roots=hp /\Yas roots=20 /\Ya u(strlit "new_roots")hp /\
mapped u /\Yo u last /\aligned 3 last /\w2n hp+88<=w2n last<=w2n Yy /\
YaM u last cache /\YaM u last roots /\Yat(YV cache)roots /\
lreach YDN en YoY u /\lreach YoY u target caller.
Proof.
intros M H Al L Cache Diff At.
destruct(ProofBatch0063.Qavk.YdjD _ _ _ _ YoY en caller target Diff At)as(pc & ls & rt & val & z & Enter & Body & Step & Tail).
set(args:=[Const(n2w 20);Const(n2w 64)]:list(exp 64)).
destruct(Ydi en _ args pc ls rt _ _ _ 0%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)
as(size & -> & Sz & K);change(Some(ValWord(n2w 20:word 64))=Some(ValWord size))in Sz;injection Sz as <-.
destruct(Ydi en _ args _ ls rt _ _ _ 1%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)
as(cap & _ & Cp & C);change(Some(ValWord(n2w 64:word 64))=Some(ValWord cap))in Cp;injection Cp as <-.
pose proof(proj1 Cache)as(Base & Width & Wide & Content).
assert(Top:w2n(Yv cache)+88<=w2n hp).
{ pose proof(Ycu en hp _ _ _ _ Content Base Wide(Yv cache)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit);exact Fit. }
set(entry:=set_locals ls(dec_clock en))in *.
destruct(Y4k entry z hp 20 24 32 val M H ltac:(lia)L Al ltac:(vm_compute;reflexivity)K C Body)
as(-> & stop & Ptr & Az & Ext & Empty).
destruct(YaNF z hp stop YaC ltac:(lia)ltac:(apply YbbP;apply in_or_app;right;left;reflexivity)Empty)
as(row & Addr & Bytes & Stride & BaseR & WidthR & WideR & ContentsR).
assert(New:YaM z stop row).
{ split;[exact(conj BaseR(conj WidthR(conj WideR(YJM _ _ _ _ _ _ ContentsR))))|].
left;rewrite Addr;destruct Empty as(ks & ns & ord & half & _ & _ & E & _);exact E. }
destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 M)in Lookup.
destruct(Yb9p en z(strlit "htab_new")vs _ ls rt hp(ValWord hp)eq_refl M H L Lookup Body)as(_ & Old).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Updated:YaM z stop cache)by exact(YeZU en z hp cache stop Cache ltac:(lia)D Byte Old).
set(u:=set_var(strlit "new_roots")(ValWord hp)(set_locals(locals en)z))in *.
exists u,stop,row;split;[exact Addr|split;[exact Bytes|split]].
- unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact(YP _ _ _ _ Body M)|split;[exact Ptr|split;[exact Az|split;[exact Ext|split;[exact(Yhs z u stop cache eq_refl eq_refl eq_refl Updated)|split;[exact(Yhs z u stop row eq_refl eq_refl eq_refl New)|split;[|exact(conj Step Tail)]]]]]]].
intros b len d n Seg Target;pose proof(Ycu en hp _ _ _ _ Content Base Wide b len Seg)as(_ & _ & Bound).
destruct(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;rewrite <-Addr in Bound;lia.
Qed.
End QaBz.

Module QaCE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import QaBz Qavk QaBi QaDI Qcd QaG Qar Qaq QwO Qa3 QdP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YEI(fence a:word 64):Prop:=exists b n,88<=w2n b /\24<=n /\w2n b+n<=w2n fence /\YA b n a.
Lemma YbOQ {F}(en caller:state 64 F)roots target:
Ya en(strlit "new_roots")roots ->lreach YoY en target caller ->Ya caller(strlit "new_roots")roots.
Proof.
intros R S;unfold Ya;rewrite(YiQ(strlit "new_roots")YoY en target caller ltac:(vm_compute;reflexivity)S);exact R.
Qed.
Theorem YeAV {F}(en caller:state 64 F)hp row bs target:
mapped en ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaM en hp row ->Yas row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yaj en bs 72(Yv row) ->
target<>replay ->target<>YDN ->lreach replay en target caller ->
exists copied u roots,lreach replay en YDN copied /\lreach YDN copied YoY u /\
Ya copied(strlit "cache")hp /\Ya u(strlit "new_roots")roots /\w2n hp+88<=w2n roots /\
mapped u /\YyT hp roots(YEI hp)u /\lreach YoY u target caller.
Proof.
intros M H Al L Row Size Bs Slot Diff D2 Visit.
destruct(YkrY true en caller hp row bs target(proj2 Row)M H Al L(proj1 Row)Bs Slot Diff Visit)
as(copied & c & next & Addr & Bytes & Cache & Mc & Hc & Ac & Lc & Rc & Jc & Old & Step & Rest).
pose proof Rc as(_ & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & ((Tn & No & Eo) & _) & _).
assert(Edge:w2n hp+88<=w2n next)by(rewrite <-Addr;lia).
destruct(YkHT copied caller next c target Mc Hc Ac Lc(conj Rc Jc)D2 Rest)
as(u & stop & roots & RootAddr & RootSize & Root & Mu & Hu & Au & Cap & C & R & Apart & Route & Tail).
exists copied,u,next;split;[exact Step|split;[exact Route|split;[exact Cache|split;[exact Root|split;[exact Edge|split;[exact Mu|split;[|exact Tail]]]]]]].
exists stop,c,roots;split;[exact Hu|split;[exact(proj2 Cap)|split;[exact Addr|split;[exact RootAddr|split;[congruence|split;[exact RootSize|split;[exact C|split;[exact R|split;[apply YCx;exact Apart|]]]]]]]]].
intros a(b & n & Low & Sz & Top & Own);split.
- eapply(YfSm u stop c b n a(proj1 C)Low Sz);[now rewrite Addr|exact Own].
- eapply(YfSm u stop roots b n a(proj1 R)Low Sz);[rewrite RootAddr;lia|exact Own].
Qed.
End QaCE.

Module Qaq8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition cache_site:=ProofBatch0064.Qavu.Ybb8.


Definition YbN7 {F}(en:state 64 F)cache:Prop:=
forall p s,(p=YapQ \/p=YaEt) ->lreach replay en p s ->
exists row,Ya s(strlit "sw")(Yv row) /\Ybb s cache row /\Yas row=20.


Local Lemma YKI {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End Qaq8.

Module QbNy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaz2 QaIk Qdy Qa3 Qcw QT QN QJ Qaf QaS.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition YaQ7(p:prog 64):=
invokes_name(strlit "u256_to_be_min")p || invokes_name(strlit "rlp_encode_bytes")p.

Definition Yb8V:=invokes_name(strlit "memcpy").

Definition YbN4 key(p:prog 64):=
match p with
| DecCall _ _ name[_;_;_;_;Var Local output]_=>
bool_decide(name=strlit "encode_account") && bool_decide(output=key)
| _=>false
end.

Local Lemma YkHD {F}(en:state 64 F)floor key span p s:
code en=Yi ->YaG floor(globals en) ->
lreach replay_body en p s ->
match p with
| DecCall k _ f args _=>k=key ->Ycp1 span f args=true ->
YaG floor(globals s)
| _=>True
end.
Proof.
intros Code Alloc Site;destruct p;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _).
apply bool_decide_spec in Name;subst m0.
refine(YgSN en s floor _ Code Alloc(Yac _ _ _ _ Site)_).
vm_compute;reflexivity.
Qed.

Theorem Yc5t {F}(en s:state 64 F)key span floor p target:
code en=Yi ->YaG floor(globals en) ->
keeps_local key replay_body=true ->
retains_allocated_buffer key span target false replay_body=true ->
lreach replay_body en p s ->target p=true ->
YMy s key span floor.
Proof.
intros Code Alloc Keep Check Site Mark.
exact(Ycrb replay_body en key span floor target p s Code Keep Check
(fun p0 s0 At=>YkHD en floor key span p0 s0 Code Alloc At)Site Mark).
Qed.

Theorem YgTa {F}(en s:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
lreach replay_body en p s ->YaQ7 p=true ->
YMy s(strlit "vbuf")96 floor.
Proof.
intros Code Alloc At Site.
exact(Yc5t en s(strlit "vbuf")96 floor p YaQ7 Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.

Theorem YkHp {F}(en s:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
lreach replay_body en p s ->Yb8V p=true ->
YMy s(strlit "enc")40 floor.
Proof.
intros Code Alloc At Site.
exact(Yc5t en s(strlit "enc")40 floor p Yb8V Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.

Theorem YkHc {F}(en s:state 64 F)floor p key:
code en=Yi ->YaG floor(globals en) ->
lreach replay_body en p s ->(key=strlit "enc" \/key=strlit "enc2") ->
YbN4 key p=true ->
YMy s key 128 floor.
Proof.
intros Code Alloc At[First|Second]Site;subst key.
- exact(Yc5t en s(strlit "enc")128 floor p(YbN4(strlit "enc"))Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
- exact(Yc5t en s(strlit "enc2")128 floor p(YbN4(strlit "enc2"))Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
End QbNy.

Module Qbq9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdP Qlb QlG QT QU Qax Qcw Qcu QbO Qct Qaz2 Qdy QfC Qf1 Qao QJ QaS QbNy QN Qa3 Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation Yjd:=(Yh guestFn_execute_block).
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).



Local Definition YedJ(p:prog 64):=
match p with DecCall k _ f args _=>bool_decide(k=strlit "root") && Ycp1 32 f args|_=>false end.







Local Example replay_output_decl:
FLOOKUP Yi(strlit "compute_state_root")=
Some([(strlit "out",One)],(replay_body,One)).
Proof. vm_compute;reflexivity. Qed.




Local Definition YdZU(p:prog 64):=
match p with
| panLang.Call _ f[Var Local k;Var Local dst]
| DecCall _ _ f[Var Local k;Var Local dst]_=>
bool_decide(f=strlit "mpt_root") && bool_decide(k=strlit "mpt") && bool_decide(dst=strlit "root")
| _=>false
end.

Local Example root_output_routes:
keeps_local(strlit "root")replay_body=true /\
retains_allocated_buffer(strlit "root")32 YdZU false replay_body=true /\
keeps_local(strlit "out")replay_body && nobind(strlit "out")replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YkHR {F}(en caller:state 64 F)floor p args:
code en=Yi ->YaG floor(globals en) ->
YMy en(strlit "out")32 floor ->
lreach replay_body en p caller ->YJ p(strlit "mpt_root")args ->
exists out expr,List.nth_error args 1=Some expr /\eval caller expr=Some(ValWord out) /\
floor<=w2n out /\w2n out+32<=w2n Yy.
Proof.
intros Code Alloc External At Here.
destruct root_output_routes as(Keep & Track & Output).
pose proof(Yfo _ _ _ _ _ _ At Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")];
[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- assert(Mark:YdZU p=true).
{ unfold YdZU;destruct p;cbn[YJ]in Here;try contradiction;
destruct Here as[Name Arguments];subst;reflexivity. }
destruct(Yc5t en caller(strlit "root")32 floor p YdZU
Code Alloc Keep Track At Mark)as(out & Val & Low & High).
exists out,(Var Local(strlit "root"));auto.
- destruct External as(out & Val & Low & High).
assert(OutWord:Ya caller(strlit "out")out).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ Output At);exact Val. }
exists out,(Var Local(strlit "out"));auto.
Qed.
End Qbq9.

Module QeP.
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
Import Qei Qao Qa3.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F -> Prop).
Definition Yadq p := forall s t r,lreach root start p s ->
evaluate(p,s)=(r,t) ->YWf r ->P(Yl s) ->P(Yl t).
Definition YlA(allow:mlstring->bool) := forall site caller f args body ls rt,
lreach root start site caller ->YJ site f args ->allow f=true ->entry_call caller f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->
P(Yl caller) ->P(Yl z).
Hypothesis Code:code start=Yi.
Lemma Yjsx g b:Yadq b -> Yadq(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r R E Good Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(lrs _ _ _ _ _ _ R(l_wbody _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as <- <-;first[exact(D I Initial)|exact(D Good Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good(D I Initial));eapply lrs;[exact R|eapply l_wnext;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma Y0R special allow:YlA allow ->
(forall p,special p=true -> Yadq p) ->
forall p,checked_frame_control special allow p=true -> Yadq p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply Yjsx,IHp,Q].
all:intros st t r R E Good Initial;pose proof(YcV _ _ _ _ Code R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp Q _ _ _(lrs _ _ _ _ _ _ R(l_dec _ _ _ _ _ _ V S))B Good Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(lrs _ _ _ _ _ _ R(l_seql _ _ _))L)as D.
destruct o;[injection E as <- <-;exact(D Good Initial)|];apply(IHp2 B _ _ _(lrs _ _ _ _ _ _ R(l_seqr _ _ _ _ L))E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact Initial].
pose proof(lrs _ _ _ _ _ _ R(l_branch _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Initial)|exact(IHp2 B _ _ _ BR E Good Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof(Env _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Q Entry _ v B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;exact(D Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as <- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof(Env _ _ _ _ _ _ _ R(conj eq_refl eq_refl)A Entry _ v Run)as D.
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(D Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as <- <-.
exact(IHp B _ _ _(lrs _ _ _ _ _ _ R(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good(D Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;exact Initial];destruct(_ && _)%bool;injection E as <- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;exact Initial.
Qed.
End NormalEffects.

Import Qiw.
Lemma YafX {F} root(start:state 64 F)P p:YEH root start P p ->Yadq root start P p.
Proof. intros All s t r Site;exact(All s t r(Yac _ _ _ _ Site)). Qed.
Lemma YaTE {F} root(start:state 64 F)P allow site u f args body ls rt:
code start=Yi ->YwI root start P allow ->
lreach root start site u ->YJ site f args ->allow f=true ->entry_call u f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P(Yl u) ->P(Yl z).
Proof.
intros C All Visit Here A Entry;pose proof(Yac _ _ _ _ Visit)as At.
pose proof(YeP root start site u f args body ls rt At Here Entry)as Body.
destruct Entry as(vs & _ & L & _);rewrite(YcV _ _ _ _ C Visit)in L.
intros z v E;exact(All _ _ _ _ _ A L _ _ _ Body E).
Qed.
Import QNy QaM QaL.
Theorem YeE7 {F} root(start:state 64 F)frame special mark allow q u p s:
code start=Yi ->(forall p,special p=true ->Yadq root start(fun st=>holds frame(memory st))p) ->YlA root start(fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y0R root start _ C special allow Calls Special
a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply lrs;[exact At|eapply l_cont;eassumption].
+ exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.
End QeP.

Module QaKb.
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
Import Qei Qao Qa3.
Import string.
Import Ast.
Import QeP QNy QaM Qtr Ql7 QaD3 Qb2 QQc Qak.
Theorem Yaj4 {F} root(start:state 64 F)(P:state 64 F->Prop)special mark allow q u p s:
code start=Yi ->(forall p,special p=true ->Yadq root start P p) ->YlA root start P allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->P(Yl s) ->P(Yl u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y0R root start _ C special allow Calls Special
a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply lrs;[exact At|eapply l_cont;eassumption].
+ exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.

Definition YbxD f:= List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";"decode_transaction";
"process_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit"]).
Definition YcI7(p:prog 64):=match p with Assign Global key _=>bool_decide(key=strlit "bal_index")|_=>false end.
Definition YaRo:=YuD(strlit "root").


Definition YbN8:=Eval vm_compute in match first_mark_before_call YaRo(strlit "compute_state_root")YaW with Some p=>p|None=>Skip end.
End QaKb.

Module Qa5k.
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
Import Qei Qao Qa3.
Import string.
Import Ast.
Import QeP QNy QaM Qtr Ql7 QaD3 Qb2 QQc Qak.
Import QaKb Qdm QOd Qc0 Qav Qam Qab QQ.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YdjV {F}(en caller:state 64 F)site args:
mapped en ->lreach block en site caller ->YJ site(strlit "compute_state_root")args ->
exists b sys before,
reached block en YaW b /\reached YaW b system sys /\
caller_path YaRo YbN8 before YaW b /\lreach YbN8 before site caller.
Proof.
intros M At Here.
destruct(YBI YLb(strlit "compute_state_root")block YaW en caller site args eq_refl At Here)as(b & Prefix & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Prefix))as Beacon.
destruct(YBI YaRo(strlit "compute_state_root")YaW YbN8 b caller site args eq_refl Rest Here)as(before & Trail & End).
pose proof Trail as Copy;rewrite(proj1 beacon_call_shape)in Copy.
inversion Copy;subst;try discriminate.
match goal with Run:evaluate(Yk3,b)=(None,?mid) |- _=>rewrite(proj2 beacon_call_shape)in Run;
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _)end.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Beacon)Fn Look)as ->.
exists b,(set_locals ls(dec_clock b)),before;split;[exact Beacon|split;[|exact(conj Trail End)]].
rewrite(proj1 beacon_call_shape);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
rewrite(proj2 beacon_call_shape);apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YkY;eassumption]].
Qed.
End Qa5k.

Module Qbc9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbq9 Q93 Qaz2 Qd9 QdP QnU Qcw QaXM QbO QQ QnD QbL.
Import Qdy.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mark:=Qbq9.YedJ.
Local Abbreviation target:=(invokes_name(strlit "compute_state_root")).
Definition Ycuc:=Eval vm_compute in List.hd Skip(List.filter mark(subs block)).
Local Definition following:=match Ycuc with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition YkHk:prog 64:=Call(Some(None,None))(strlit "compute_state_root")[Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark target block=true /\List.filter mark(subs block)=[Ycuc] /\
allcalls(strlit "compute_state_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yc5r {F}(before caller:state 64 F)p args body ls rt:
mapped before ->lreach Ycuc before p caller ->YJ p(strlit "compute_state_root")args ->
QJ.entry_call caller(strlit "compute_state_root")args body ls rt ->
exists upper,Yo before upper /\
let entry:=set_locals ls(dec_clock caller)in
body=replay /\Ya entry(strlit "out")upper /\Yo entry(Yaa upper(n2w 32)) /\
memory entry=memory before /\memaddrs entry=memaddrs before /\be entry=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yaa upper(n2w 32))) /\w2n(Yaa upper(n2w 32))<=w2n Yy.
Proof.
intros M Path Here Enter.
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq YkHk following))before p caller)in Path.
destruct(Ynb _ _ _ _ _ _ _ _ Path)as[(-> & _)|(pc & al & ar & value & last & Allocation & Run & _ & Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Direct|(mid & _ & After)]];[contradiction Here| |].
2:{ pose proof(Yfo _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q & u & E & _)];[|inversion E].
destruct Here as[_ <-].
pose proof(proj1 M)as Code.
destruct(Ydi before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.QaXM.alloc_decl eq_refl eq_refl)
as(bytes & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as <-.
destruct(YdK(set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper & Hp & Grow & Lim & -> & Mem & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
match type of Enter with QJ.entry_call ?st _ _ _ _ _=>set(callstate:=st)in * end.
assert(C:code callstate=Yi)by(exact(proj1(YP _ _ _ _ Run M))).
destruct(Ydi callstate _ _ body ls rt _ _ _ 0%nat _ _ C Enter Qbq9.replay_output_decl eq_refl eq_refl)
as(ptr & -> & Local & Out).
change(FLOOKUP(locals callstate)(strlit "root")=Some(ValWord ptr))in Local;unfold callstate in Local;cbn[set_var set_locals locals]in Local;try rewrite FLOOKUP_UPDATE in Local;injection Local as <-.
exists upper;split;[exact Hp|split;[reflexivity|split;[exact Out|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]].
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yaa upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
End Qbc9.

Module Qblh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbc9 Qbq9 QbFY QaYD Qch QNm QdP Qc5.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition shape(p:prog 64):bool:=match p with
DecCall _ _ f _(DecCall _ _ g _ _)=>bool_decide(f=strlit "htab_copy") &&bool_decide(g=strlit "htab_new")|_=>false end.
Local Definition named(f:funname):=bool_decide(f=strlit "compute_state_root").
Local Example origin_checked:
forallb(YqF shape named)(functions guestAst)=true /\
forallb(YaE(YhI shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
YaBu(strlit "compute_state_root")=[strlit "execute_block"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YdPa {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start replay entry ->
exists en site caller args ls rt,reached QG.entry_call start block en /\lreach block en site caller /\
YJ site(strlit "compute_state_root")args /\QJ.entry_call caller(strlit "compute_state_root")args replay ls rt /\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D & Parents & Names).
destruct(Ygb shape(fun _=>false)named D Parents QG.entry_call start entry replay C eq_refl eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YNI _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _(Yfo _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
pose proof(YbQ _ _ _ _ _ _ _ _ _ Earlier Call Act)as Visited.
pose proof(Yfo _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YbVq(functions guestAst)name params pc r(strlit "compute_state_root")args DF A)as Owner.
change(List.In name(YaBu(strlit "compute_state_root")))in Owner;rewrite Names in Owner;destruct Owner as[<-|[]].
rewrite(proj2 ProofBatch0059.QNm.declarations)in Decl;injection Decl as _ <- _.
exists(set_locals bindings(dec_clock s)),q,u,args,ls,sh;auto.
Qed.
End Qblh.

Module QcEk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbq9 Q93 Qaz2 Qd9 QdP QnU Qcw QaXM QbO QQ QnD QbL.
Import Qdy.
Import Qtr QaKb Qa5k Qb2 QQc Qblh QNy QaM QeP Ql7 Qbc9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ykts {F}(start entry:state 64 F)(P:state 64 F->Prop):
mapped start ->reached QG.entry_call start replay entry ->
(forall b sys,reached QG.entry_call start YaW b ->reached YaW b system sys ->P(Yl b)) ->
(forall b,reached QG.entry_call start YaW b ->forall p,YcI7 p=true ->
Yadq YaW b P p) ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b P YbxD) ->
exists before upper,P(Yl before) /\Yo before upper /\Ya entry(strlit "out")upper /\
Yo entry(Yaa upper(n2w 32)) /\memory entry=memory before /\memaddrs entry=memaddrs before /\be entry=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yaa upper(n2w 32))) /\w2n(Yaa upper(n2w 32))<=w2n Yy.
Proof.
intros M Visit Seed Index Calls.
destruct(YdPa start entry(proj1 M)Visit)as(en & p & caller & args & ls & rt & Block & At & Here & Enter & ->).
destruct(YdjV en caller p args(path_mapped _ _ _ _ M Block)At Here)as(b & sys & before & Beacon & First & Prefix & End).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Global.
pose proof(YEt _ _ _ _ _ Prefix)as Path.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Path)))as Before.
assert(Checked:contextual_prefix_check YcI7 YaRo YbxD YaW=true)by(vm_compute;reflexivity).
pose proof(Yaj4 YaW b P YcI7 YaRo YbxD _ _ _ _
(YN _ _(proj1 M)_ _ Global)(Index b Global)(Calls b Global)Prefix Checked(lr0 _ _)(Seed b sys Global First))as Held.
destruct(Yc5r before caller p args replay ls rt Before End Here Enter)as(upper & Hp & _ & Facts).
exists before,upper;exact(conj Held(conj Hp Facts)).
Qed.
End QcEk.

Module QaD6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Definition Y0J {F}(start before:state 64 F)upper ws lo hi bs storage:Prop:=
w2n upper<=w2n Yy /\w2n YF<=lo /\w2n YF+16<=hi /\hi<=w2n ws /\w2n ws+8<=w2n upper /\
FLOOKUP(globals before)(strlit "ws")=Some(ValWord ws) /\Yp1 start before ws lo hi /\
FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=w2n upper /\YcB before bs /\
Yaj before bs 32(Yv storage) /\Ybb before upper storage /\Yas storage=20 /\hi<=w2n(Yv storage).
End QaD6.

Module Qbra.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar Qblh Qbc9 QT QJ Qaf QU QG QQ Qcd Qbo6 Qavk QY Qad Qaz2.
Import QaD6.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YgFO {F}(start s entry:state 64 F)upper:
Yo s upper ->Ya entry(strlit "out")upper ->Yo entry(Yaa upper(n2w 32)) ->
memory entry=memory s ->memaddrs entry=memaddrs s ->be entry=be s ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals s)k) ->
(w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yaa upper(n2w 32))) ->w2n(Yaa upper(n2w 32))<=w2n Yy ->
(exists ws lo hi bs storage,Y0J start s upper ws lo hi bs storage) ->
exists ws lo hi bs storage upper cache,Yo entry cache /\aligned 3 cache /\w2n cache<=w2n Yy /\
Ya entry(strlit "out")upper /\YMy entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\Y0J start entry upper ws lo hi bs storage.
Proof.
intros H Out Hp Mem D Byte Globals Grow Cap(ws & lo & hi & bs & storage & Lim & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Low).
specialize(Grow Lim);set(cache:=Yaa upper(n2w 32))in *.
exists ws,lo,hi,bs,storage,upper,cache;split;[exact Hp|split;[apply aligned_align|split;[exact Cap|split;[exact Out|split;[exists upper;split;[exact Out|lia]|split;[exact Grow|]]]]]].
unfold Y0J;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite Globals by discriminate;exact Ws|split;[exact(YSs start s entry ws lo hi Layout D Byte ltac:(now rewrite Mem)ltac:(intros;now rewrite Mem))|]].
split;[rewrite Globals by discriminate;exact Bs|split;[exact BsFit|]].
assert(Slots:forall off tab,Yaj s bs off tab ->Yaj entry bs off tab).
{ intros off tab(Dom & V);split;[now rewrite D|unfold Yj in *;now rewrite Mem]. }
split.
- destruct Index as(old & row & Old & Field & Row & Size);unfold Yo in H,Old;rewrite H in Old;injection Old as <-.
exists cache,row;split;[exact Hp|split;[exact(Slots _ _ Field)|split;[|exact Size]]].
exact(Ya2H entry upper cache row(Yhs s entry upper row Mem D Byte Row)ltac:(lia)).
- exact(conj(Slots _ _ Slot)(conj(Ya7Y s entry upper storage Ready D Byte Mem)(conj Width Low))).
Qed.
End Qbra.

Module QaGu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd Qad QY QU.
Definition YaCf {F}(start s:state 64 F):Prop:=exists hp ws lo hi bs storage,
Yo s hp /\Y0J start s hp ws lo hi bs storage.
Lemma YcWt {F}(start s t:state 64 F):
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
(forall key,key<>strlit "bal_index" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
YaCf start s ->YaCf start t.
Proof.
intros M D B G(hp & ws & lo & hi & bs & storage & H & Limit & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Bound).
assert(Heap:forall top,Yo s top ->Yo t top)by(intros top;unfold Yo;rewrite G by discriminate;auto).
assert(Slots:forall off tab,Yaj s bs off tab ->Yaj t bs off tab).
{ intros off tab(Dom & V);split;[now rewrite D|unfold Yj in *;now rewrite M]. }
exists hp,ws,lo,hi,bs,storage;split;[exact(Heap _ H)|].
unfold Y0J;split;[exact Limit|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite G by discriminate;exact Ws|split;[exact(YSs start s t ws lo hi Layout D B ltac:(now rewrite M)ltac:(intros;now rewrite M))|]].
assert(NewReady:Ybb t hp storage).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ylh s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D B);intros;now rewrite M. }
split;[rewrite G by discriminate;exact Bs|split;[exact BsFit|split;[|exact(conj(Slots _ _ Slot)(conj NewReady(conj Width Bound)))]]].
destruct Index as(top & row & Old & Field & Rep & Size);exists top,row;exact(conj(Heap _ Old)(conj(Slots _ _ Field)(conj(Yhs s t top row M D B Rep)Size))).
Qed.
Lemma YhFQ {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->YaCf start s ->YaCf start t.
Proof.
intros E Own;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;try exact Own.
lazymatch goal with |- YaCf _ ?fin=>apply(YcWt start s fin eq_refl eq_refl eq_refl);[|exact Own]end.
intros key Ne;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yjvt {F}(start s t:state 64 F):
Yl t=Yl s ->YaCf start s ->YaCf start t.
Proof.
intros E;apply(YcWt start s t(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
intros key _;change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals(Yl s))key);now rewrite E.
Qed.
End QaGu.

Module QbF6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd Qad QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Lemma YgSR {F}(s t:state 64 F)hp row:
Ybb s hp row ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
forall b n a,YV row b n ->YA b n a ->memory t a=memory s a.
Proof.
intros(Base & Width & Wide & Content)Old b n a Seg Cell.
destruct(Ycu s hp _ _ _ _ Content Base Wide b n Seg)as(_ & _ & Top).
apply Old;unfold YA in Cell;lia.
Qed.
Theorem YcWs {F}(start s t:state 64 F)old next:
Yo s old ->Yo t next ->w2n old<=w2n next ->w2n next<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n old ->memory t a=memory s a) ->
YaCf start s ->YaCf start t.
Proof.
intros H N Grow Max D Byte W B Old(hp & ws & lo & hi & bs & storage & Ptr & Lim & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Low).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall off tab,off+8<=80 ->Yaj s bs off tab ->Yaj t bs off tab).
{ intros off tab Bound(Dom & V);split;[now rewrite D|unfold Yj in *;rewrite Old;[exact V|rewrite Yq by(pose proof(w2n_lt old);lia);lia]]. }
assert(Rows:forall row,YaM s old row ->YaM t next row).
{ intros row R;apply(YpT t old next row Grow);apply(Yed s t old row R D Byte);exact(YgSR s t old row(proj1 R)Old). }
exists next,ws,lo,hi,bs,storage;split;[exact N|]. unfold Y0J.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[exact(YSs start s t ws lo hi Layout D Byte(Old ws Fit)ltac:(intros a L U;apply Old;lia))|]].
split;[now rewrite B|split;[lia|split]].
- destruct Index as(top & row & Hp & Field & Rep & Size);unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
exists next,row;exact(conj N(conj(Slots 72 _ ltac:(lia)Field)(conj(Rows row Rep)Size))).
- split;[exact(Slots 32 _ ltac:(lia)Slot)|split;[|exact(conj Width Low)]].
pose proof(YgSR s t old storage Ready Old)as Equal.
destruct Ready as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
exact(Ylh s t old next _ _ _(table_lanes storage)_ Content Grow Wd eq_refl D Byte Equal).
Qed.
End QbF6.

Module Qche.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Qlb QiB Qdg Qf1 QfC QfQ Qk0 QcA QbO QbfL QcDN Qmb Qcu.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Lemma Yh0q {F}(p:prog 64)(s t:state 64 F)low ret:
code s=Yi ->YjK[]p=true ->YhO p=true ->excludes_site YlV Yl9 p=true ->
YaG low(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaG low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:Yao0 p s low 0).
{ apply(YaMc p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YadY p s lower(Ykk low)C(Y1P p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YaX7 p s 0(Ykk low)C(Y1P p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Theorem YinL {F}(start s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->
YaCf start s ->YaCf start t.
Proof.
intros M(hp & fp & sp & Ptr & Ord)Run Own.
assert(Cap:w2n hp<=w2n Yy)by exact(proj1(proj2 Ord)).
destruct(Yh0q decode s t(w2n hp)ret(proj1 M)eq_refl eq_refl eq_refl
ltac:(exists hp;exact(conj(proj1 Ptr)(conj(N.le_refl _)Cap)))Run)as(next & Pn & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exact(YcWs start s t hp next(proj1 Ptr)Pn Grow Max D Byte
(Yao(strlit "ws")Ynx(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(Yao(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(fun a Low=>YfeR s t hp fp sp a ret M Ptr Ord Low Run)Own).
Qed.
End Qche.

Module Qb86.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Lemma YiSo {F}(start s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->
YaCf start s ->YaCf start t.
Proof.
intros M(hp & fp & sp & Ptr & Ord)Run Own.
pose proof(YbHh s t ret(n2w 0)M Run hp fp sp Ptr Ord ltac:(pose proof(proj1 Ord);change(w2n(n2w 0:word 64))with 0;assert(8<=sourceBase)by(vm_compute;discriminate);lia))as(next & Pn & On & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YcWs start s t hp next(proj1 Ptr)(proj1 Pn)Grow ltac:(change(w2n Yy)with 2952790016;exact(proj1(proj2 On)))D Byte);[| | |exact Own].
- exact(Yao(strlit "ws")Ynx(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbHh s t ret a M Run hp fp sp Ptr Ord Low)as(q & _ & _ & _ & Equal);exact Equal.
Qed.
End Qb86.

Module Qbda.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei Qfo Qac Q9l Qkp QN QJ QaKb QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint returning_frame_reader(depth:nat)f:bool:=
if bool_decide(f=strlit "trap_with")then true else match depth with
| O=>false | S d=>match FLOOKUP Yi f with
|Some(_, (p,_))=>checked_frame_control YM1(returning_frame_reader d)p | None=>false end end.
Lemma Yczv {F} root(start:state 64 F)P depth:
code start=Yi ->YwI root start P(returning_frame_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_frame_reader]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YLJ in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YNE _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(YKw root start P C YM1(returning_frame_reader d)IH(Yaoq root start P)b Safe s t _ R Run Logic.I).
Qed.
Definition YdRC f:=YbxD f && negb(returning_frame_reader 8 f).
Example validation_preserves_block_state:returning_frame_reader 8(strlit "validate_block_access_list_gas_limit")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkHi {F} root(start:state 64 F)P:
code start=Yi ->YlA root start P YdRC ->YlA root start P YbxD.
Proof.
intros C Other site caller f args body ls rt At Here Mark Enter.
destruct(returning_frame_reader 8 f)eqn:Pure.
- exact(YaTE root start P _ site caller f args body ls rt C(Yczv root start P 8 C)At Here Pure Enter).
- exact(Other site caller f args body ls rt At Here ltac:(unfold YdRC;now rewrite Mark,Pure)Enter).
Qed.
End Qbda.

Module Qbli.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Qc5 Qb86 Qbda QeP QaKb QEE.


Definition YeZT f:=YdRC f && negb(bool_decide(f=strlit "state_fresh_tx")).
End Qbli.

Module Qbjz.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qche Qbli QbfL Qc5 Qb86 Qbda QeP QaKb QEE.


Definition YeZI f:=YeZT f && negb(bool_decide(f=strlit "decode_transaction")).
End Qbjz.

Module Qagh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Definition Ybvg {F}(s:state 64 F)(ws bs:word 64)storage:Prop:=
w2n ws+8<=w2n bs /\w2n bs+80<=w2n(Yv storage) /\
forall tab,Yaj s bs 72 tab ->w2n bs+80<=w2n tab.
End Qagh.

Module Qchf.
Import QiB Qf9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YbN9 {F} primary secondary protect(s t:state 64 F):
Yl t=Yl s ->YyT primary secondary protect s ->YyT primary secondary protect t.
Proof.
intros Frame(hp & a & b & H & L & A & B & X & Y & R & Q & Apart & P).
exists hp,a,b;split;[unfold Yo;rewrite(f_equal(@globals 64 F)Frame : globals t=globals s);exact H|].
exact(conj L(conj A(conj B(conj X(conj Y(conj(YhL s t hp a Frame R)(conj(YhL s t hp b Frame Q)(conj Apart P)))))))).
Qed.
Lemma YgSU {F}(s t:state 64 F)primary secondary protect f args pc ls rt ret:
mapped s ->YaY7 f=true ->YyT primary secondary protect s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YyT primary secondary protect t.
Proof.
intros M A(hp & a & b & H & L & X & Y & Sa & Sb & R & Q & Apart & P)(vs & _ & Lookup & _)Run;rewrite(proj1 M)in Lookup.
destruct(Yb9p s t f vs pc ls rt hp ret A M H L Lookup Run)as((top & Ptr & Grow & Limit) & Old).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact X|split;[exact Y|split;[exact Sa|split;[exact Sb|split;[exact(YeZU s t hp a top R Grow D Byte Old)|split;[exact(YeZU s t hp b top Q Grow D Byte Old)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply Yc82;eassumption.
Qed.
Definition YgYM(p:prog 64):=match p with Call _ f(Var Local m::_)=>
bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "new_roots")|_=>false end.
Local Example roots_heap_checked:forallb(YaE YgYM writer_family)(functions guestAst)=true /\
forallb(YaE YgYM Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yfdv name k v:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;k;v].
Lemma YcyR {F}(start caller t:state 64 F)primary secondary protect name k v pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yfdv name k v)caller ->
(name=strlit "cache" \/name=strlit "new_roots") ->Ya caller name primary ->YyT primary secondary protect caller ->
(forall key,eval caller k=Some(ValWord key) ->w2n key+20+7<=w2n primary) ->
QJ.entry_call caller(strlit "htab_set")[Var Local name;k;v]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
YyT primary secondary protect t /\forall a,protect a ->memory t a=memory caller a.
Proof.
intros M B At Names Table Pair Fit Enter Run.
pose proof(path_mapped _ _ _ _ M At)as Mc.
assert(Al:forall hp,Yo caller hp ->aligned 3 hp).
{ intros hp H;destruct Names as[->| ->].
- destruct ProofBatch0064.Qavu.cache_heap_checked as(W & I).
destruct(YAX _ W I eq_refl eq_refl eq_refl start caller(Yfdv(strlit "cache")k v)M B eq_refl At)as(old & Ptr & _ & _ & A).
unfold Yo in H;rewrite H in Ptr;now injection Ptr as <-.
- destruct roots_heap_checked as(W & I).
destruct(YAX _ W I eq_refl eq_refl eq_refl start caller(Yfdv(strlit "new_roots")k v)M B eq_refl At)as(old & Ptr & _ & _ & A).
unfold Yo in H;rewrite H in Ptr;now injection Ptr as <-. }
set(args:=[Var Local name;k;v]:list(exp 64))in *.
destruct(Ydi caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)
as(tab & -> & Eq & T);change(Ya caller name tab)in Eq;unfold Ya in Eq,Table;rewrite Table in Eq;injection Eq as <-.
destruct(Ydi caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Mc)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(Ydi caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(value & _ & _ & V).
set(en:=set_locals ls(dec_clock caller))in *.
exact(YgSX en t primary secondary protect key value ret(YbN9 _ _ _ caller en eq_refl Pair)Al(Fit key Ev)Mc T K V Run).
Qed.
End Qchf.

Module QcEl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QanS QaC Qag Qaf QJ Qasv Qaa QN QbaI Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation YauN:=(Yh guestFn_cache_get_root).

Local Definition read_cached_root:prog 64:=
DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=
Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.

Local Example storage_root_frame_shape:
Yaez=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]YcbY.
Proof. reflexivity. Qed.

Local Example cache_root_frame_shape:
YauN=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.

Local Example storage_frame_decls:
FLOOKUP Yi(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(YJZ,One)) /\
FLOOKUP Yi(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(Yaez,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma YdGd {F}(s t:state 64 F)p r:
Ylk(fun _=>false)p=true ->code s=Yi ->
evaluate(p,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Checked Code Run.
exact(Yf6(fun _=>false)ltac:(intros f No;discriminate No)p Checked s t r Code Run).
Qed.

Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=
forall en fin ret,reached root start YJZ en ->
evaluate(YJZ,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.

Theorem YgXc {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=Yi ->
(forall a b,Yx b=Yx a ->P a ->P b) ->
optional_account_frame Yaez s P ->
P s ->evaluate(Yaez,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(YPO _ _ _ _ _ Yaez s s t ret
ltac:(rewrite <-storage_root_frame_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body(Frame s(set_locals ls(dec_clock s))eq_refl Own))as Keep.
pose proof(YN _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in * end.
pose proof(YdGd z last YcbY _ eq_refl C Tail)as Pure.
exact(Frame mid(YcP s last(strlit "a"))Pure Keep).
Qed.

Theorem YkPv {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=Yi ->
(forall a b,Yx b=Yx a ->P a ->P b) ->
optional_account_frame YauN s P ->
P s ->evaluate(YauN,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(YPO _ _ _ _ _ YauN s s t ret
ltac:(rewrite <-cache_root_frame_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in *.
pose proof(YkHK s mid(strlit "htab_has")vs body ls rt(Some(panSem.Return value))
Code eq_refl Lookup Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=Yi)by exact(YN _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>
set(q:=If guard left right)in * end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z(YcP s u(strlit "has"))
(YdGd z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached YauN s read_cached_root u).
{ change(reached YauN s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later(seq_right_run _ _ _ _ Guard)). }
pose proof(YdGd z u q _ eq_refl CodeZ Guard)as G.
pose proof(YN _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(YPO _ _ _ _ _ YauN s u last ret Next Tail)
as(vs' & callee & ls' & rt' & result & post & fin & _ & L & At & Body' & Later' & Tail' & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in *.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame Yaez inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v(Yn _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(YgXc inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in * end.
pose proof(YN _ _ Code _ _ Later')as CodeNext.
exact(Frame post(YcP s(YcP u fin(strlit "r"))(strlit "has"))
(YdGd next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End QcEl.

Module Qb2o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qc5 QaV QeV Qd7 Qaf Qao QJ Qis QcEl QapX Qaa QN Qa3 QbaI Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition YcyT f:bool:=
bool_decide(f=strlit "ws_get_account_optional") ||
bool_decide(f=strlit "ws_storage_root_of") ||
bool_decide(f=strlit "cache_get_root").

Local Example replay_optional_decl:
FLOOKUP Yi(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(YJZ,One)) /\
Yeu(strlit "ws_get_account_optional")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_storage_root_decl:
FLOOKUP Yi(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(Yaez,One)) /\
Yeu(strlit "ws_storage_root_of")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_cache_root_decl:
FLOOKUP Yi(strlit "cache_get_root")=
Some([(strlit "cache",One);(strlit "addr",One)],(Yh guestFn_cache_get_root,One)) /\
Yeu(strlit "cache_get_root")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YkH9 {F}(en:state 64 F)ws hi p f args:
code en=Yi ->YcyT f=true ->YJ p f args ->
optional_account_frame replay_body en(Ypl en ws hi) ->
Yha replay_body en(Ypl en ws hi)p f args.
Proof.
intros Code Reader Here Optional s body ls rt r t At Own Enter Run Flow.
pose proof(YcV _ _ _ _ Code At)as C.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here Enter)as Visit.
destruct Enter as(vs & Args & Lookup & Time).
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
set(ready:=set_locals ls(dec_clock s))in *.
set(P:=Ypl en ws hi)in *.
assert(In:P ready)by exact Own.
assert(Frame:forall a b,Qag.Yx b=Qag.Yx a ->P a ->P b)
by(intros a b Change Preserve;exact(YcyS en a b ws hi Change Preserve)).
unfold YcyT in Reader;repeat rewrite orb_true_iff in Reader.
destruct Reader as[[Op|Storage]|Cache];apply bool_decide_spec in Op || apply bool_decide_spec in Storage || apply bool_decide_spec in Cache.
- subst f.
destruct(YcG s t _ _ _ _ _ r C(proj2 replay_optional_decl)Enter Run Flow)as(ret & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret Visit Run In).
- subst f.
destruct(YcG s t _ _ _ _ _ r C(proj2 replay_storage_root_decl)Enter Run Flow)as(ret & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 replay_storage_root_decl)Lookup)as ->.
refine(YgXc ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(Yn _ _ _ _ _ _ Visit Reached)).
- subst f.
destruct(YcG s t _ _ _ _ _ r C(proj2 replay_cache_root_decl)Enter Run Flow)as(ret & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 replay_cache_root_decl)Lookup)as ->.
refine(YkPv ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(Yn _ _ _ _ _ _ Visit Reached)).
Qed.
End Qb2o.

Module QaQp.
Import Qa4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qchf Qb2n Qblg QtX QbaI Qs1 QbK QbG Qai Qan Qdj Qdw.
Lemma YaoK {F}(s:state 64 F)hp row b n a:
Ybb s hp row ->YV row b n ->YA b n a ->
w2n(Yv row)<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _)Seg Cell.
unfold YA in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcT in *;lia.
Qed.
Lemma YdRD {F}(s t:state 64 F)cache roots protect:
w2n cache<=w2n roots ->YyT cache roots protect s ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->w2n hp<=w2n Yy ->w2n cache<=w2n hp ->
Ypl s hp(w2n cache)t) ->YyT cache roots protect t.
Proof.
intros Order(hp & a & b & H & L & A & B & X & Y & R & Q & Apart & P)D Byte Preserve.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A;lia. }
destruct(Preserve hp H L End)as((top & Ptr & Grow & Limit) & Words).
assert(Keep:forall row,YaM s hp row ->w2n cache<=w2n(Yv row) ->YaM t top row).
{ intros row Row Lo;apply(YbN6 s t hp row top Row Grow D Byte).
intros base bytes addr Seg Cell;destruct(YaoK s hp row base bytes addr(proj1 Row)Seg Cell);apply Words;lia. }
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[apply Keep;[exact R|rewrite A;lia]|split;[apply Keep;[exact Q|now rewrite B]|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply Yc82;eassumption.
Qed.
Theorem YjSk {F}(start s t:state 64 F)cache roots protect ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YJZ s ->w2n YF<=w2n cache ->
(forall p,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
w2n cache<=w2n roots ->YyT cache roots protect s ->
evaluate(YJZ,s)=(Some(panSem.Return ret),t) ->YyT cache roots protect t.
Proof.
intros M B Constants P S At Floor Scratch Order Own Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YdRD s t cache roots protect Order Own D Byte).
intros hp H Lim End.
assert(Alloc:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|split;lia]).
exact(YcAG true start s t hp(w2n cache)0(Some(panSem.Return ret))
M B Constants P S At Run(N.le_0_l _)Floor Scratch End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl))).
Qed.
Import Qb2o Qc5 Qam.
Theorem YkHF {F}(start s t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
w2n YF<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
w2n cache<=w2n roots ->YcyT f=true ->reached QG.entry_call start p s ->
YJ p f args ->YyT cache roots protect s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YyT cache roots protect t.
Proof.
intros M B Constants P S Floor Nib Order Read At Here Own Enter Run.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Enter as(vs & _ & Lookup & _).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
set(ready:=set_locals ls(dec_clock s))in *.
pose proof(YbN9 cache roots protect s ready eq_refl Own)as Initial.
assert(Optional:optional_account_frame pc ready(YyT cache roots protect)).
{ intros a b v V E OwnA;exact(YjSk start a b cache roots protect v M B Constants P S
(Yn _ _ _ _ _ _ Visit V)Floor Nib Order OwnA E). }
unfold YcyT in Read;repeat rewrite orb_true_iff in Read.
destruct Read as[[N|N]|N];apply bool_decide_spec in N;subst f.
- pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 Qb2o.replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret(reached_root _ _)Run Initial).
- pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 Qb2o.replay_storage_root_decl)Lookup)as ->.
exact(Yhcz ready t ret _ Code(YbN9 _ _ _)Optional Initial Run).
- pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 Qb2o.replay_cache_root_decl)Lookup)as ->.
exact(Yefo ready t ret _ Code(YbN9 _ _ _)Optional Initial Run).
Qed.
End QaQp.

Module QtO.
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
Import QT QN QZ QaF QaJ QaY QaB Qp5 QU QaaL QjW Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import QPr.
Definition YbCb(p:prog 64):=forall F(s t:state 64 F)bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma YeaF off e:56<=off<=64 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
YbCb(panLang.Store(Ybnw off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Limit Room Run.
assert(A:eval s(Ybnw off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ybnw eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(Ybi _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by lia;lia.
Qed.
Lemma Yfqg g p q:YbCb p ->YbCb q ->YbCb(If g p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YhCi p q:YbCb p ->YbCb q ->YbCb(Seq p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;destruct(Ya3 _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Limit Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Limit Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.
Lemma YhCa:YbCb YcfA.
Proof.
apply Yfqg;[apply YhCi|apply Yfqg].
- apply(YeaF 56);[lia|intros;eexists;reflexivity].
- apply(YeaF 64);[lia|intros;eexists;eassumption].
- apply(YeaF 64);[lia|intros;eexists;eassumption].
- intros F s t bs offset a B O Limit Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma YW7 {F}(s t:state 64 F)bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Limit Room Run.
destruct(YaB YcfA(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u & Stores & Tail).
destruct(YhCa _ s u bs off a B O Limit Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.
End QtO.

Module QcEm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd Qad QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaQp QtO QT.
Import Qagh.
Theorem YhCc {F}(start s t:state 64 F)hp ws lo hi bs storage off ret:
Yo s hp ->Y0J start s hp ws lo hi bs storage ->Ybvg s ws bs storage ->
Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->
Yo t hp /\Y0J start t hp ws lo hi bs storage /\Ybvg t ws bs storage.
Proof.
intros Hp(Lim & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Low)(Earlier & Storage & Idx)Offset Run.
assert(Extent:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
set(away:=fun a:word 64=>w2n a<w2n bs+56 \/w2n bs+72<=w2n a).
assert(Word:forall a,away a ->memory t a=memory s a)by(intros a Good;exact(proj2(YW7 s t bs off a ret Bs Offset Extent Good Run))).
assert(G:globals t=globals s)by(exact(proj1(YW7 s t bs off bs ret Bs Offset Extent ltac:(left;lia)Run))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Slots:forall i,i=32 \/i=72 ->forall tab,Yaj t bs i tab <->Yaj s bs i tab).
{ intros i Is tab;unfold Yaj,Yj;rewrite D,Word;[reflexivity|unfold away;rewrite Yq by(destruct Is as[->| ->];lia);destruct Is as[->| ->];lia]. }
assert(Rows:forall row,Ybb s hp row ->w2n bs+80<=w2n(Yv row) ->
forall b n a,YV row b n ->YA b n a ->memory t a=memory s a).
{ intros row R Bg b n a Seg Cell;apply Word;right;destruct(YaoK s hp row b n a R Seg Cell);lia. }
assert(Heap:Yo t hp)by(unfold Yo;now rewrite G).
split;[exact Heap|split].
- unfold Y0J;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[now rewrite G|split;[apply(YSs start s t ws lo hi Layout D Byte);[apply Word;left;lia|intros a _ End;apply Word;left;lia]|]].
split;[now rewrite G|split;[exact BsFit|split]].
+ destruct Index as(top & row & Old & Field & Rep & Size);unfold Yo in Hp,Old;rewrite Hp in Old;injection Old as <-.
exists hp,row;split;[exact Heap|split;[now apply(Slots 72(or_intror eq_refl)_)|split;[|exact Size]]].
exact(Yed s t hp row Rep D Byte(Rows row(proj1 Rep)(Idx _ Field))).
+ split;[now apply(Slots 32(or_introl eq_refl)_)|split;[|exact(conj Width Low)]].
pose proof(Rows storage Ready Storage)as Equal;destruct Ready as(Base & W & Wide & Content).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D Byte Equal).
- split;[exact Earlier|split;[exact Storage|intros tab Ts;apply Idx;now apply(Slots 72(or_intror eq_refl)tab)]].
Qed.
End QcEm.

Module QkF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd Qad QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import Qagh QcEm QT.
Definition Yboa {F}(s:state 64 F):Prop:=forall ws bs storage,
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Yaj s bs 32(Yv storage) ->Ybvg s ws bs storage.
Definition YiJ {F}(start s:state 64 F):=YaCf start s /\Yboa s.
Lemma YleS {F}(s:state 64 F)ws bs storage:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Yaj s bs 32(Yv storage) ->Ybvg s ws bs storage ->Yboa s.
Proof.
intros W B(_ & S)(Early & St & Index)ws' bs' r W' B' (_ & S').
rewrite W in W';injection W' as <-;rewrite B in B';injection B' as <-.
rewrite S in S';injection S' as Eq;unfold Ybvg;now rewrite <-Eq.
Qed.
Lemma YeM4 {F}(start s:state 64 F)hp ws lo hi bs storage:
Yo s hp ->Y0J start s hp ws lo hi bs storage ->Ybvg s ws bs storage ->YiJ start s.
Proof.
intros H Layout O;split;[exists hp,ws,lo,hi,bs,storage;exact(conj H Layout)|].
destruct Layout as(_ & _ & _ & _ & _ & Ws & _ & Bs & _ & _ & Slot & _).
exact(YleS s ws bs storage Ws Bs Slot O).
Qed.
Theorem YhB8 {F}(start s t:state 64 F)off ret:
YiJ start s ->Ya s(strlit "offset")off ->
evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->YiJ start t.
Proof.
intros((hp & ws & lo & hi & bs & r & H & Layout) & O)Arg E.
pose proof Layout as(_ & _ & _ & _ & _ & Ws & _ & Bs & _ & _ & Slot & _).
destruct(YhCc start s t hp ws lo hi bs r off ret H Layout(O _ _ _ Ws Bs Slot)Arg E)as(Ht & L & Order).
exact(YeM4 start t hp ws lo hi bs r Ht L Order).
Qed.
End QkF.

Module QaEZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd Qad QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import Qagh QcEm QT.
Import QkF QbF6.
Lemma YcBO {F}(s t:state 64 F):
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall bs off tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->(off=32 \/off=72) ->
Yaj t bs off tab ->Yaj s bs off tab) ->Yboa s ->Yboa t.
Proof.
intros W B Slots O ws bs storage Ws Bs S;rewrite W in Ws;rewrite B in Bs.
destruct(O ws bs storage Ws Bs(Slots _ _ _ Bs(or_introl eq_refl)S))as(Early & St & Idx).
split;[exact Early|split;[exact St|intros tab T;exact(Idx tab(Slots _ _ _ Bs(or_intror eq_refl)T))]].
Qed.
Lemma YcZW {F}(start s t:state 64 F)hp:
Yo s hp ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YiJ start s ->YaCf start t ->YiJ start t.
Proof.
intros H D W B Old((p & ws & lo & hi & bs & r & Ptr & L) & O)Final;split;[exact Final|].
destruct L as(_ & _ & _ & _ & _ & _ & _ & Bs & Fit & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
apply(YcBO s t W B);[|exact O].
intros base off tab K Off(Dom & V);rewrite Bs in K;injection K as <-.
split;[now rewrite <-D|unfold Yj in *;rewrite Old in V;[exact V|rewrite Yq by(destruct Off as[->| ->];pose proof(w2n_lt hp);lia);destruct Off as[->| ->];lia]].
Qed.
Lemma YsW {F}(start s t:state 64 F):
Yl t=Yl s ->YiJ start s ->YiJ start t.
Proof.
intros E(L & O);split;[exact(Yjvt start s t E L)|].
apply(YcBO s t);[rewrite(f_equal(@globals 64 F)E : globals t=globals s);reflexivity|
rewrite(f_equal(@globals 64 F)E : globals t=globals s);reflexivity| |exact O].
intros bs off tab _ _ T;change(Yaj(Yl s)bs off tab);rewrite <-E;exact T.
Qed.

Lemma YhFP {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->YiJ start s ->YiJ start t.
Proof.
intros E(L & O);split;[exact(YhFQ start s t e r E L)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;try exact O.
Qed.
End QaEZ.

Module Qcrv.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Qlb QiB Qdg Qf1 QfC QfQ Qk0 QcA QbO QbfL QcDN Qmb Qcu.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QkF QaEZ Qche Qb86.
Theorem Yint {F}(start s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->
YiJ start s ->YiJ start t.
Proof.
intros M A Run Own;pose proof(YinL start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp & fp & sp & Ptr & Ord).
apply(YcZW start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yao(strlit "ws")Ynx(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(fun a Low=>YfeR s t hp fp sp a ret M Ptr Ord Low Run).
Qed.
Theorem Yf1H {F}(start s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->
YiJ start s ->YiJ start t.
Proof.
intros M A Run Own;pose proof(YiSo start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp & fp & sp & Ptr & Ord).
apply(YcZW start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yao(strlit "ws")Ynx(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbHh s t ret a M Run hp fp sp Ptr Ord Low)as(q & _ & _ & _ & Equal);exact Equal.
Qed.
End Qcrv.

Module QtE.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qche Qbli QbfL Qc5 Qb86 Qbda QeP QaKb QEE.
Import Qbjz Qcrv QkF QaEZ QbL.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Definition YagU f:=Qbjz.YeZI f && negb(bool_decide(f=strlit "track_ancestor_access")).
Lemma YjTG {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start YaW b ->
YlA YaW b(YiJ start)YagU ->
YlA YaW b(YiJ start)YbxD.
Proof.
intros M Base Prior Saved Outer Other;pose proof(YN _ _(proj1 M)_ _ Outer)as C.
apply(YkHi _ _ _ C).
intros p caller f args body ls rt At Here Mark Enter t ret Run Own.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Site Here Enter)as Act.
pose proof(YN _ _(proj1 M)_ _ Site)as Code.
assert(Pre:YiJ start(set_locals ls(dec_clock caller)))by exact(YsW start(Yl caller)(set_locals ls(dec_clock caller))eq_refl Own).
destruct(bool_decide(f=strlit "state_fresh_tx"))eqn:freshTest.
{ apply bool_decide_spec in freshTest;subst f;destruct Enter as(vs & _ & Found & _).
assert(Decl:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(fresh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(YsW start t(Yl t)eq_refl).
apply(Yf1H start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0060.QbFZ.fresh_tx_exclusions as(A & I & W).
refine(YkX ProofBatch0060.QbFZ.YcnG start _ fresh 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:decodeTest.
{ apply bool_decide_spec in decodeTest;subst f;destruct Enter as(vs & _ & Found & _).
assert(Decl:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decode,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(YsW start t(Yl t)eq_refl).
apply(Yint start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0061.QbfL.tx_decode_exclusions as(A & I & W).
refine(YkX ProofBatch0061.QbfL.YcEp start _ decode 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "track_ancestor_access"))eqn:Anc.
{ apply bool_decide_spec in Anc;subst f;destruct Enter as(vs & _ & Found & _).
assert(Decl:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(ancestor,One)))by(vm_compute;reflexivity).
rewrite Code in Found.
destruct(YdY _ _ _ _ _ _ _ _ Decl Found)as(off & _ & Arg & ->).
apply(YsW start t(Yl t)eq_refl).
exact(YhB8 start _ t off ret Pre Arg Run). }
exact(Other p caller f args body ls rt At Here ltac:(unfold YagU,YeZI,YeZT;now rewrite Mark,freshTest,decodeTest,Anc)Enter t ret Run Own).
Qed.
End QtE.

Module Qben.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcX Qef QaMJ QBC Qmd QbhC Qci Qbu QaM Qe7 Qlm QaB QbP Qaw Qae Qad QbY QaS Qcf9 QbFm Qe4 Qgt QaI QJ Qac QQ QN QT Qah QZ Qar Qa4 Qab Qbg Qag QaJ Qaa QY Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation root:=(Yh guestFn_state_init).

Definition Ydfr :=
match root with Seq _ tail=>tail|_=>Skip end.

Lemma YlRN :
root=Seq(Yk2(strlit "ws")40)Ydfr /\
prefix_target YcwA[]Ydfr=Some root_binding.
Proof. split;reflexivity. Qed.

Local Lemma YhLo {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(YMT,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord hp).
Proof.
intros M H Limit Run.
destruct(YaB(Yk2(strlit "bs")80)YAa
s t ret eq_refl Run)as(mid & Alloc & Fields).
destruct(Yr6 s mid(strlit "bs")80 hp(proj1 M)H Limit eq_refl Alloc)
as(_ & _ & _ & Globals).
pose proof(YP _ _ _ _ Alloc M)as Mm.
rewrite(Yao _ _ block_state_unchanged_by_tables(YAa,mid)(proj1 Mm)
ltac:(vm_compute;reflexivity)_ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord hp)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YdaF {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
exists hp ws bs item,Yo t hp /\w2n hp<=w2n Yy /\
sourceBase<=w2n ws /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yo s ws /\YbR t hp ws item.
Proof.
intros M A Run;pose proof A as(ws & fp & sp & Ptr & Geo).
pose proof Geo as(Low & Limit & _).
destruct(YaB(Yk2(strlit "ws")40)Ydfr
s t ret eq_refl Run)as(mid & Alloc & Tail).
destruct(Yr6 s mid(strlit "ws")40 ws(proj1 M)(proj1 Ptr)Limit eq_refl Alloc)
as(Room & Top & Al & Globals).
set(next:=Yaa ws(n2w 40))in *.
assert(H:Yo mid next)by(unfold Yo;rewrite Globals,!FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws))by(rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(YP _ _ _ _ Alloc M)as Mm.
pose proof(QbFm.Yeae s mid M A Alloc)as Am.
destruct(YgP _ _ _ _(proj2 YlRN)_ mid mid t ret
(reached_root _ _)Tail)as(pre & last & Path & At & _ & Decode).
destruct(YfW _ _ _ _ _ Path)as(cut & Cut & Data).
set(prefix:=before_mark YcwA Ydfr)in Cut.
pose proof(f_equal snd Data)as G;change(globals cut=globals pre)in G.
assert(Ar:Y7 pre).
{ destruct(YvL _ YbUN prefix ltac:(vm_compute;reflexivity)
mid cut _ Mm Am Cut Logic.I)as(h & f & p & Ps & O).
exists h,f,p;split;[unfold YaL in *;now rewrite <-G|exact O]. }
assert(Funded:YaG(w2n ws+40)(globals pre)).
{ rewrite <-G.
exact(YabM mid cut prefix _ _ ltac:(vm_compute;reflexivity)Mm
(ex_intro _ next(conj H(conj Room Top)))Cut(or_introl eq_refl)). }
assert(Placed:FLOOKUP(globals pre)(strlit "ws")=Some(ValWord ws)).
{ rewrite <-G, (Yao _ _ world_state_unchanged_by_tables
(before_mark YcwA Ydfr,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Cut).
exact Ws. }
pose proof(path_mapped _ _ _ _ Mm At)as Mp.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Decode)
as(vs & body & ls & rt & rv & fin & end_ & Args & Lookup & Enter & Get & Post & Initialise & End & _).
rewrite(proj1 Mp)in Lookup.
pose proof(YbUN(strlit "decode_witness_to_mpt")eq_refl
vs body ls rt Lookup(dec_clock pre)fin rv Mp Ar Get)as Af.
assert(Decl:FLOOKUP Yi(strlit "decode_witness_to_mpt")=
Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct Ar as(h & f & p & Arenas & Order).
destruct Funded as(h' & P & Bound & Max).
rewrite(proj1 Arenas)in P;injection P as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YaYr entry fin h f p rv Mp Arenas Order Get)as(upper & U & Ug & Um).
destruct Af as(tab & f' & p' & AP & O).
unfold Yo in U;rewrite(proj1 AP)in U;injection U as <-.
destruct O as(TabLow & TabMax & _ & _ & _ & TabAl & _).
lazymatch type of Initialise with evaluate(_,?st)=_=>set(fields:=st)in * end.
change(evaluate(YbmR,fields)=(Some(panSem.Return ret),end_))in Initialise.
rewrite witness_cache_initializer_shape in Initialise.
set(install_root:=Store(YUA(strlit "ws")(n2w 24))(Var Local(strlit "root")))in Initialise.
destruct(YaB install_root YcdW fields end_ ret eq_refl Initialise)
as(cache & Store & RunCache).
destruct(Ybi _ _ _ _ Store)as(_ & StoreG).
assert(CacheWs:FLOOKUP(globals cache)(strlit "ws")=Some(ValWord ws)).
{ destruct decoder_keeps_ws as(C & Checked).
rewrite StoreG;change(FLOOKUP(globals fin)(strlit "ws")=Some(ValWord ws)).
rewrite(Yao _ _ C(Yh guestFn_decode_witness_to_mpt,entry)(proj1 Mp)Checked _ _ Get).
exact Placed. }
assert(Mcache:mapped cache).
{ exact(YP _ _ _ _ Store(YP _ _ _ _ Get Mp)). }
destruct(YlO4 cache end_ ws tab ret Mcache
ltac:(unfold Yo;rewrite StoreG;exact(proj1 AP))TabAl TabLow TabMax CacheWs ltac:(lia)RunCache)
as(z & heap & item & Where & (final & Block & Efinal) & HZ & AZ & Span & Zws & Slot & Address & Size & Ready).
pose proof(path_mapped _ _ _ _ Mcache Where)as Mz.
assert(Witness:YbR z heap ws item).
{ unfold YbR;rewrite Address.
split;[exact Zws|split;[exact Slot|split;[exact Size|split;[|exact Ready]]]].
eapply N.le_trans;[exact Bound|exact Ug]. }
destruct(YhLm z final heap ws item ret Mz HZ(proj2 Span)Witness Block)
as(hp & Hf & Hg & Cache).
destruct(YrI _ _ _ _ _ Path _ _ Decode)as(done & Whole & Last).
rewrite Tail in Whole;injection Whole as <-.
assert(Transfer:Yx t=Yx final).
{ transitivity(Yx last);[exact Last|].
change(Yx(Yl last)=Yx(Yl final)).
rewrite End,Efinal;reflexivity. }
assert(Dom:memaddrs t=memaddrs final).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as At0.
pose proof(proj1(evaluate_invariants _ _ _ _ Block))as At1.
rewrite At0,At1,(proj2 Mz),(proj2 M);reflexivity. }
assert(Byte:be t=be final).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as WholeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Alloc))))as AllocByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Get))))as DecodeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Store))))as StoreByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Block))))as BlockByte.
change(be cache=be fin)in StoreByte;change(be fin=be pre)in DecodeByte.
rewrite WholeByte,BlockByte,(reached_byte_order _ _ _ _ Where),StoreByte,DecodeByte,
(reached_byte_order _ _ _ _ At),AllocByte;reflexivity. }
pose proof(f_equal fst Transfer)as Mem;change(memory t=memory final)in Mem.
pose proof(f_equal snd Transfer)as Gl;change(globals t=globals final)in Gl.
pose proof(YhLo z final heap ret Mz HZ(proj2 Span)Block)as Bs.
destruct Cache as(Fws & (D & W) & Width & Older & Base & Key & Wide & Layout).
exists hp,ws,heap,item;split;[unfold Yo;now rewrite Gl|split;[exact(proj2 Hg)|]].
split;[exact Low|split;[now rewrite Gl|split;[|]]].
{ intros b len Seg;exact(proj2(Yc1 z heap item b len Ready Seg)). }
split;[exact(proj1 Ptr)|].
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(Yfr final t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qben.

Module Qvn.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdq QiM Qdj Qf1 Qlb QcA Qax Qbi QG QJ Qaf QN QT Qa0 QcS Qjr QQ Ql9 Qaw Qae Qad QaS Qam Qjv QiO QiB Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ydr5(f:funname):=
YFF f || bool_decide(f=strlit "u256_ws_init").

Definition Ydr6:=
[Yf2;Ymg;YmB;mpt_ssz_start;YBP;Yab2].

Fixpoint digit_startup_prefix_checked observer prefix:=
match prefix with
| []=>true
| p::tail=>negb(observer(List.fold_right Seq after_workspace prefix)) &&
excludes_site observer Ydr5 p && digit_startup_prefix_checked observer tail
end.

Definition Yave observer:=
negb(observer QG.entry_call) &&
List.forallb(YaE observer Ydr5)(functions guestAst) &&
digit_startup_prefix_checked observer Ydr6 &&
List.forallb(YaE observer writer_family)(functions guestAst).

Local Lemma YcB1 {F} mark a b(s u:state 64 F)p:
List.forallb(YaE mark Ydr5)(functions guestAst)=true ->
code s=Yi ->mark(Seq a b)=false ->
excludes_site mark Ydr5 a=true ->mark p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\ reached b t p u.
Proof.
intros Closed C Off Excluded At Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed _ _ _ _ C Excluded Rest);congruence.
- eauto.
Qed.

Theorem YaxG {F}(start u:state 64 F)observer p:
mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
Yave observer=true ->observer p=true ->
reached QG.entry_call start p u ->
exists digits,Yo(YcA start)digits /\
FLOOKUP(globals u)Yg3=Some(ValWord digits) /\
YaG(w2n digits+640)(globals u).
Proof.
intros M Base Zero Checked Mark Visit.
unfold Yave in Checked.
repeat rewrite andb_true_iff in Checked.
destruct Checked as(((Entry & Early) & Prefix) & Writers).
apply negb_true_iff in Entry.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(List.fold_right Seq after_workspace Ydr6)entry p u)in Tail.
cbn[List.fold_right Ydr6]in Tail.
cbn[digit_startup_prefix_checked Ydr6 List.fold_right]in Prefix.
repeat rewrite andb_true_iff in Prefix.
destruct Prefix as((O1 & X1) & (O2 & X2) & (O3 & X3) & (O4 & X4) & (O5 & X5) & (O6 & X6) & _).
apply negb_true_iff in O1,O2,O3,O4,O5,O6.
assert(Me:mapped entry)by exact M.
destruct(YcB1 observer Yf2 _ entry u p Early(proj1 Me)O1 X1 Mark Tail)
as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem Me)as Ma.
destruct(YcB1 observer Ymg _ a u p Early(proj1 Ma)O2 X2 Mark T1)
as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YcB1 observer YmB _ b u p Early(proj1 Mb)O3 X3 Mark T2)
as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YcB1 observer mpt_ssz_start _ c u p Early(proj1 Mc)O4 X4 Mark T3)
as(d & Ssz & T4).
pose proof(YP _ _ _ _ Ssz Mc)as Md.
destruct(YcB1 observer YBP _ d u p Early(proj1 Md)O5 X5 Mark T4)
as(e & Mpt & T5).
pose proof(YP _ _ _ _ Mpt Md)as Mm.
destruct(YcB1 observer Yab2 _ e u p Early(proj1 Mm)O6 X6 Mark T5)
as(f & Init & Rest).
assert(Before:evaluate(YW8,a)=(None,e)).
{ unfold YW8;eapply normal_sequence;[exact Sha|].
eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption. }
destruct(YbnZ _ _ None Ma(Yyi entry a Me Base Mem)Before Logic.I)
as(digits & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),
(Yapk Yf2 entry a(proj1 Me)eq_refl Mem);exact Zero. }
destruct(Ybta e f digits(proj1 Mm)H Hi Ze Init)as(Room & Max & Ptr & Stable).
exists digits;split.
- unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u Rest)|].
pose proof(YP _ _ _ _ Init Mm)as Mf.
refine(Ym0 after_workspace f(w2n digits+640)(proj1 Mf)_ observer Writers
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(exists(Yaa digits(n2w 640));auto)p u Rest Mark).
intros q y args Path Call.
pose proof(YaT _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)
ltac:(vm_compute;reflexivity)Path)as Bad.
destruct q;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];discriminate Bad.
Qed.

Example state_init_digit_observer : Yave YYO=true.
Proof. vm_compute;reflexivity. Qed.
End Qvn.

Module Qcn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qben QcX Qfj QfK QFQ QQ Qaw Qad Qae Qar QJ QN QT Qbs QaC Qbjq Qa0 Qav Qba Qc0 QcS QbG QbB QG Qaf Qab Qaj Qam QaVV QgL QaZ Qd5 Qci Qfl Qcv Qag Qac Qbg Qa4 QaI QY Q5D Qdj Qan Qau Qvn QiM Qax Qcs Qa1N QaU5 QatJ QaAf QtX.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.





Definition Yba {F}(start:state 64 F)(ws:word 64):=
w2n YF<=w2n ws /\
(forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists digits,Yo(YcA start)digits /\w2n digits+640<=w2n ws) /\
(exists nib,FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) /\w2n nib+64<=w2n ws).

Theorem Y3A input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->
exists hp ws bs item,Yo st hp /\w2n hp<=w2n Yy /\sourceBase<=w2n ws /\
FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\YbR st hp ws item /\
(forall nib digits,FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) ->
Yo(YcA start)digits ->w2n nib+64<=w2n digits).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:Yec<>discard "state_init" YH4)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
pose proof(YN _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yi(strlit "state_init")=
Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkY _ _ _ _ Returned). }
destruct(YdaF(set_locals ls(dec_clock pre))last v
(path_mapped _ _ _ _ M At) (YaOQ input ctxt s0 k D _ At)Run)
as(hp & ws & bs & item & Ptr & Bound & Low & Named & Older & Incoming & Own).
destruct(YhaI start(set_locals ls(dec_clock pre))M
(Yad _ _ _ D)At)as(base & Frame & Sponge & Key & (nib & StartupNib & _ & NibRoom & NibBeforeDigits)).
unfold Yo in Frame,Incoming;rewrite Incoming in Frame;injection Frame as <-.
destruct(YaxG start(set_locals ls(dec_clock pre))YYO
(Yh guestFn_state_init)M(Yad _ _ _ D)
(YGk _ _ D)state_init_digit_observer state_init_signature At)
as(digits & Origin & _ & (ptr & Here & Room & _)).
rewrite Incoming in Here;injection Here as <-.
assert(Workspace:Yba start ws).
{ split;[exact Sponge|split;[exact Key|split]].
- exists digits;exact(conj Origin Room).
- exists nib;exact(conj StartupNib NibRoom). }
exists hp,ws,bs,item;split;[exact Ptr|split;[exact Bound|split;[exact Low|split;[exact Named|split;[exact Older|]]]]].
split;[exact Workspace|split;[exact Own|]].
intros buf first Binding First;rewrite StartupNib in Binding;injection Binding as <-.
exact(NibBeforeDigits first First).
Qed.


Lemma Yde5 {F}(s t:state 64 F)hp ws item:
memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->globals t=globals s ->
YbR s hp ws item ->YbR t hp ws item.
Proof.
intros Dom Byte Mem Globals(Ws & (Domain & Pointer) & Width & Older & Base & Key & Wide & Layout).
split;[now rewrite Globals|split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(Yfr s t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qcn.

Module QcEn.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcX Qbv2 Qcm QdB QcF QeF Qf6 Qdj QbaK Qan Qai QJ Qaf Qab Qac QN QT QU Qad Qae QaI QY Qar Qa4 Qaq Qbx Qah Qmd Qax QG Qaj QatJ QaS QZ Qc8.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example payload_header_keeps_witness_pointer :
keeps_key(strlit "ws")Ynx YfU=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ye1Z input ctxt s0 k en fin hdr si pl arr n ret lower floor ws(bs:word 64)item lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->
Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->YbR en hdr ws item ->
Yul en ws bs lo hi ->
w2n YF<=floor ->floor<=w2n ws ->
(forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=floor) ->
(forall b len,YV item b len ->w2n b+len<=w2n bs) ->w2n bs+8<=w2n hdr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists hp,Yo fin hp /\w2n hdr<=w2n hp<=w2n Yy /\YbR fin hp ws item /\
Yul fin ws bs lo hi /\
(forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
Proof.
intros D start Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed
(Ws & (Domain & Pointer) & Size & Older & Ready)Forest Floor WsFloor KeyFloor SegBelow Below Prior Saved Run Time.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ Code _ _ Site)as C.
assert(Header:YV item(Yv item)88)by(left;auto).
pose proof(SegBelow _ _ Header)as End.
assert(Pair:forall a first second,floor<=w2n a ->w2n a+16<=w2n hdr ->
YIM en a first second ->YIM fin a first second).
{ intros a first second Lo Hi Values.
assert(Placement:Yw9 start hdr a)
by(right;intros key H;specialize(KeyFloor key H);lia).
exact(YaKo input ctxt s0 k en fin hdr si pl arr n ret lower a first second
D Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed
Values ltac:(lia)Hi Placement Prior Saved Run Time). }
assert(Keep:forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
{ intros a Lo Hi;destruct(N.leb_spec(w2n a+16)(w2n hdr))as[Fits|Last].
- destruct(memory en a)as[first]eqn:A;destruct(memory en(a+n2w 8)%w)as[second]eqn:B.
exact(proj1(Pair a first second Lo Fits(conj A B))).
- set(prev:=(a-n2w 8)%w).
assert(Offset:w2n prev=w2n a-8).
{ unfold prev;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(8<=w2n a);lia]. }
assert(Next:(prev+n2w 8)%w=a).
{ apply w2n_11;rewrite Yq by(pose proof(w2n_lt hdr);lia);lia. }
destruct(memory en prev)as[first]eqn:A;destruct(memory en a)as[second]eqn:B.
assert(Values:YIM en prev first second).
{ split;[exact A|rewrite Next;exact B]. }
pose proof(proj2(Pair prev first second ltac:(lia)ltac:(lia)Values))as LastWord.
change(memory fin(prev+n2w 8)%w=Word second)in LastWord.
rewrite Next in LastWord;exact LastWord. }
destruct(Ybx3 en fin(w2n hdr)ret C
(ex_intro _ hdr(conj Hp(conj(N.le_refl _)Limit)))Run)as(hp & Ptr & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YfU,en)C
payload_header_keeps_witness_pointer _ _ Run)as Key.
exists hp;split;[exact Ptr|split;[exact(conj Grow Max)|split;[|]]].
2:{ split;[|exact Keep].
pose proof(Yao _ _(proj1 block_pointer_after_init) (YfU,en)C
eq_refl _ _ Run)as KeepBlock.
exact(Yaqi en fin ws bs hdr lo hi Forest Hp
(ex_intro _ hp(conj Ptr(conj Grow Max)))KeepBlock Key(fun a Lower Upper=>Keep a ltac:(lia)Upper)). }
split;[now rewrite Key|].
split.
- split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Pointer| |]].
+ rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
+ rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr en fin hdr hp _ _ _(table_lanes item)_
Contents Grow Width eq_refl Dom Byte _).
intros b len a Part Cell.
pose proof(proj1(Yc1 en hdr item b len Ready Part))as L.
pose proof(SegBelow b len Part)as R.
unfold YA in Cell;apply Keep;lia.
Qed.
End QcEn.

Module QcEo.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ QbI6 QbCj QiM.
Theorem Yg5G input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
exists si pl fin key b,reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Y7B b pl fin /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,Yo(YcA start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,w2n YF+16<=lo /\YbSa b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(Ybs4 start d Ygc M Base(YGk _ _ D)eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold Yo in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(YdBl input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold Yo in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists(w2n base),arr,count;split.
{ lia. }
split;[|lia].
apply(YbAJ c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End QcEo.

Module QcWk.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import QbNg Qbv0 QbtC QbyO QboU Qbv1 Qfj Qba Qa6A QbI6 Qb8B QaML QboW Qay1 Qnk QaDh QatJ.
Import QcEo.
Theorem Yjet input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl fin key,Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\YaG(w2n fin)(globals u) /\Y7B u pl fin /\
(exists lo ws bs,w2n YF+16<=lo /\Yul u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab /\YvW u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws /\sourceBase<=w2n tab /\(0<count ->sourceBase<=w2n arr) /\
Ya7u u ws tab arr(w2n si)count lo(w2n si) /\
(forall digits,Yo(YcA start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(Yg5G input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
pose proof(YbAJ b db si arr fin count lo ltac:(lia)Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(Ye60 db u si arr Yc3 Yc2 out
count m lo(w2n si) (w2n fin)Yec
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(Yaln finish u Code Route)as Equal;subst finish.
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(Yay5 b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros YEy Binding.
change(FLOOKUP(globals(YcA(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord YEy))in Binding.
rewrite OutStart in Binding;injection Binding as <-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
End QcWk.

Module QcEp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qben QcX Qfj QfK QFQ QQ Qaw Qad Qae Qar QJ QN QT Qbs QaC Qbjq Qa0 Qav Qba Qc0 QcS QbG QbB QG Qaf Qab Qaj Qam QaVV QgL QaZ Qd5 Qci Qfl Qcv Qag Qac Qbg Qa4 QaI QY Q5D Qdj Qan Qau Qvn QiM Qax Qcs Qa1N QaU5 QatJ QaAf QtX.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Import Qcn QcWk.
Theorem reached_header_witness_workspace input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
exists hp ws bs item,Yo h hp /\w2n hp<=w2n Yy /\sourceBase<=w2n ws /\
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\YbR h hp ws item /\
(exists lo hi,w2n YF+16<=lo /\w2n YF+16<=hi /\Yul h ws bs lo hi /\Yp1 start h ws lo hi).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct header_scan_checked as(U & Check & Read).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(Y3A input ctxt s0 k st D Origin)as(hp & ws & bs & item & Ptr & Bound & Low & Bs & Older & Workspaces & Own & NibOrder).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t & Run & Mg).
pose proof(Yf6 _(@YgZ _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
assert(Dom:memaddrs h=memaddrs st)by(rewrite(proj2(path_mapped _ _ _ _ M Site)),(proj2 Ms);reflexivity).
assert(Byte:be h=be st)by(rewrite(reached_byte_order _ _ _ _ Site),(reached_byte_order _ _ _ _ Origin);reflexivity).
exists hp,ws,bs,item;split;[unfold Yo;now rewrite Gl|split;[exact Bound|split;[exact Low|]]].
split;[now rewrite Gl|split;[exact Older|split;[exact Workspaces|]]].
split;[exact(Yde5 st h hp ws item Dom Byte Mem Gl Own)|].
destruct(Yjet input ctxt s0 k st D Origin)
as(si & pl & fin & key & _ & _ & _ & _ & StartKey & Sponge & KeyEnd & _ & _ & lo & world & block & Lo & Forest &
tab & arr & count & Db & _ & Extent & _ & _ & Registry & DigitFit & HashFit).
assert(Where:FLOOKUP(globals st)(strlit "ws")=Some(ValWord world)).
{ destruct(YcgH st world block lo(w2n si)Forest)
as(bound & kinds & live & root & W & _);exact W. }
rewrite(proj1 Own)in Where;injection Where as <-.
assert(Block:FLOOKUP(globals st)(strlit "bs")=Some(ValWord block))by exact(proj1 Forest).
rewrite Bs in Block;injection Block as <-.
exists lo,(w2n si);split;[exact Lo|split;[lia|split]].
- unfold Yul,YFu in *;rewrite Mem,Gl;exact Forest.
- assert(Layout:Yp1 start st ws lo(w2n si)).
{ split;[lia|split].
- intros ptr Named.
change(FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key))in StartKey.
change(FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord ptr))in Named.
rewrite StartKey in Named;injection Named as <-;exact KeyEnd.
- split;[exact DigitFit|split].
+ intros nib Binding;destruct(proj1(proj2(proj2 Workspaces)))as(digits & StartupDigits & _).
pose proof(NibOrder nib digits Binding StartupDigits);pose proof(DigitFit digits StartupDigits);lia.
+ split;[exact HashFit|exists tab,arr,count;exact(conj Db(conj Extent Registry))]. }
exact(YSs start st h ws lo(w2n si)Layout Dom Byte
ltac:(now rewrite Mem) (fun a _ _=>ltac:(now rewrite Mem))).
Qed.
End QcEp.

Module QaKc.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcn QcEn QcX QgX Qey Qfl QdB QfH QcF Qc8 Qah Qg5 Qai QaN Qax Qbi Qaf QJ QN QT QU Qad Qae Qar Qam QG QatJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Import QtX Qar QcEp Qan.

Definition Y5G(lo hi:N):Prop:=
w2n YF+16<=lo /\w2n YF+16<=hi.




Theorem Yjc7 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start constructor_tail out /\
reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo out hp /\w2n hp<=w2n Yy /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\YbR out hp ws item /\Ycw out hp /\
(exists lo hi,Y5G lo hi /\Yul out ws bs lo hi /\Yp1 start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(YdAI input ctxt s0 k sys D Sys)
as(h & hdr & si & pl & arr & n & Site & Route & H & Max & Table & Si & Obj &
PlLo & PlHi & Arr & Count & Bound & Order & Room & Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)
as(heap & ws & bs & item & Ptr & _ & _ & Bs & Older & Workspaces & Cache & lo & hi & Low & High & Forest & Registry).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Table as(bs' & read & Block & _ & _ & Below & Fit & _).
rewrite Bs in Block;injection Block as <-.
assert(C:code h=Yi)by exact(YN _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)
h(Yh guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya5 _ _ _ _ Route)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=
Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as -> end.
pose proof(YaT _ _(proj1 header_excludes_system)YfU
(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)
sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;
destruct E as(vs & Args & Lookup & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_ && _)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(YfU,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>
set(en:=entry)in *;set(ret:=rv)in *;set(last:=fin)in *;rename Run into Main
end.
assert(At:reached QG.entry_call start YfU en)
by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(YaH _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(Ye1Z input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest
(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))
as(hp & Hp & Span & New & Graph & Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+ change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 block_pointer_after_init)(YfU,en)C eq_refl _ _ Main);exact Bs.
+ split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(Yb9t input ctxt s0 k en last hdr si pl arr n ret lower
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
* change(Ycw last hp).
exact(Yqm last last hdr hp BlockTable(proj1 Span)
eq_refl eq_refl(fun _ _ _=>eq_refl)).
* exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_ & _ & _ & Record & _).
pose proof(Older(Yv item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain & _ & Endian & _).
change(Yp1 start last ws lo hi).
exact(YSs start en last ws lo hi Registry Domain Endian
(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End QaKc.

Module QN9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaKc Qcn QcX Qha Qhb QaB QaKw Qgz QfH QcF Qai QaS QQ QG QJ Qaf Qbi Qab Qaa Qad Qae Qar Qa4 Qaq Qbx QZ QaI QY Qbg Qaj Qau Qah Qc8 Qax Qmd Qan QN QT Qaw QfP Q6N Qba QatJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Lemma YDK {F}(s t:state 64 F)hp stop ws item:
YbR s hp ws item ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YbR t stop ws item.
Proof.
intros(Ws & (D & W) & Size & Older & Ready)Grow Dom Byte Same Keep.
assert(Header:YV item(Yv item)88)by(left;auto).
pose proof(proj2(Yc1 s hp item _ _ Ready Header))as End.
split;[now rewrite Same|split].
- split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact W| |]].
+ rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(B & K & S & R).
split;[exact B|split;[exact K|split;[exact S|]]].
refine(Yfr s t hp stop _ _ _(table_lanes item)_ R Grow K eq_refl Dom Byte _).
intros b len a Part Cell;pose proof(Yc1 s hp item b len Ready Part)as Span.
unfold YA in Cell;apply Keep;lia.
Qed.

Local Example constructor_hash_shape :
QfH.constructor_tail=Seq Skip Yqq.
Proof. vm_compute;reflexivity. Qed.

Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):
reached QfH.constructor_tail s(Yh guestFn_process_unchecked_system_transaction)sys ->
reached Yqq s(Yh guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya5 _ _ _ _ Visit)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(p & u & SkipStep & _)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_ =>
rewrite evaluate_eqn in Run;injection Run as <-;exact Tail
end.
Qed.

Local Example hash_prefix_retains_witness_pointer:
keeps_key(strlit "ws")Ynx Yqq=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:
keeps_key(strlit "bs")Ydm Yqq=true.
Proof. vm_compute;reflexivity. Qed.

Import QtX.

Theorem Yjes input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start YtF t /\
reached YtF t(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 t /\Yo t hp /\w2n hp<=w2n Yy /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\YbR t hp ws item /\Ycw t hp /\
(exists lo hi,Y5G lo hi /\Yul t ws bs lo hi /\Yp1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(Yjc7 input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(out & hp & ws & bs & item & Ctor & Desc & H & Max & Bs & Older & Workspace & Cache & Read & lo & hi & SourceLow & Forest & Registry).
assert(At:reached QG.entry_call start Yqq out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(Yd1h start out sys hp lower M(Yad _ _ _ D)
At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)
as(t & Vvh & Prefix & End & Arenas & (stop & Ptr & Grow & Limit) & _ & Keep & Table).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _ C
hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C
hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YDK out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+ exact(Yqm t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+ exists lo,hi;split;[exact SourceLow|split].
* refine(Yaqi out t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(YaeS _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YSs start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.


Local Example versioned_prefix_retains_witness_pointer:
keeps_key(strlit "ws")Ynx YtF=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:
keeps_key(strlit "bs")Ydm YtF=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yjer input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start YnQ t /\
reached YnQ t(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 t /\Yo t hp /\w2n hp<=w2n Yy /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\YbR t hp ws item /\Ycw t hp /\
(exists lo hi,Y5G lo hi /\Yul t ws bs lo hi /\Yp1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(Yjes input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b & hp & ws & bs & item & Vvh & End & Ab & H & Max & Bs & Older & Workspace & Cache & Read & lo & hi & SourceLow & Forest & Registry).
destruct(Yd1f start b sys hp M Vvh End Ab
(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)
as(t & At & Prefix & Rest & Arenas & (stop & Ptr & Grow & Limit) & _ & Keep & Table).
pose proof(YN _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _ C
versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C
versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YDK b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+ exact(Yqm t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+ exists lo,hi;split;[exact SourceLow|split].
* refine(Yaqi b t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(YaeS _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YSs start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End QN9.

Module QcEq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN9 Qg8 QcX Qmd QaB QcU3 QcF Qc8 Qah Qax Qef QQ Qaw Qad Qae QaS QbY Qan QN QT QU Qar Qaq QatJ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Example validation_keeps_witness_pointer:
keeps_key(strlit "ws")Ynx Yxo=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ye19 {F}(en out:state 64 F)hp fp sp digits ws bs item lo hi rv:
mapped en ->YaL en hp fp sp ->YbK hp fp sp ->
YbY en Yc3 Yc2 YF ->
w2n YF<=w2n ws ->w2n digits+640<=w2n ws ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
(forall b len,YV item b len ->w2n b+len<=w2n bs) ->
YbR en hp ws item ->Ycw en hp ->Yul en ws bs lo hi ->
YbHP en digits ->evaluate(Yxo,en)=(Some(panSem.Return rv),out) ->
exists stop,Yo out stop /\ w2n hp<=w2n stop /\ w2n stop<=w2n Yy /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
YbR out stop ws item /\ Ycw out stop /\Yul out ws bs lo hi /\
(forall a,w2n digits+640<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory out a=memory en a).
Proof.
intros M Ptr Ord Scratch Sponge Digit Bs Older Cache Tab Forest Writes Run.
destruct(Ybke en out hp digits hp fp sp rv M Ptr Ord
(N.le_refl _)Scratch Writes Run)as((stop & Stop & Grow & Max) & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(W:w2n ws<=w2n bs).
{ pose proof Cache as(_ & _ & _ & Low & _).
pose proof(Older(Yv item)88(or_introl(conj eq_refl eq_refl)))as End.
lia. }
pose proof(Yao _ _(proj1 decoder_keeps_ws) (Yxo,en)
(proj1 M)validation_keeps_witness_pointer _ _ Run)as RetWs.
pose proof(Yao _ _(proj1 block_pointer_after_init) (Yxo,en)
(proj1 M)eq_refl _ _ Run)as RetBs.
exists stop;split;[exact Stop|split;[exact Grow|split;[exact Max|split;[now rewrite RetBs|]]]].
split.
- refine(YDK en out hp stop ws item Cache Grow Dom Byte RetWs _).
intros a A B;apply Keep;lia.
- split.
+ refine(Yg9m en out bs hp stop Tab Bs Grow RetBs Dom _).
intros a A B;apply Keep;lia.
+ split;[|exact Keep].
refine(Yaqi en out ws bs hp lo hi Forest(proj1 Ptr)
(ex_intro _ stop(conj Stop(conj Grow Max)))RetBs RetWs _).
intros a Low High;apply Keep;lia.
Qed.
End QcEq.

Module Qdnm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcEq QN9 Qcn Qvn Qdq QiM Qg8 QbCo QgN QcX QaB Qfl QcF QfH Qba Qax QaKw QQ QG QJ Qaf QN QT Qbi Qab Qaa Qaj Qau Qad Qaw Qae QaS Qai QaN Qg5 Qar Qav Qam Qey Qc0 QatJ.
Import QaKc.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example validation_digit_observer:
Yave(Ylj "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:Ylj "validate_header" YnQ=true.
Proof. vm_compute;reflexivity. Qed.

Import QtX.

Theorem YjcR input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start Yo0 out /\
reached Yo0 out(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo out hp /\ w2n hp<=w2n Yy /\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\ YbR out hp ws item /\ Ycw out hp /\
(exists lo hi,Y5G lo hi /\Yul out ws bs lo hi /\Yp1 start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yad _ _ _ D)as Base.
destruct(Yjer input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & (h & fp & sp & P & O) & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
unfold Yo in H;rewrite(proj1 P)in H;injection H as <-.
destruct(YaxG start s(Ylj "validate_header")YnQ M Base
(YGk _ _ D)validation_digit_observer validation_digit_mark Visit)
as(digits & DigitOrigin & W & _).
pose proof Workspace as(Sponge & _ & (d & Orig & Below) & _).
unfold Yo in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as <-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YaVZ start s M Base Visit)as Scratch.
change(reached(Seq YK1 Yo0)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YK1 _ _ sys
(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YK1,s)=(None,_) |- _=>pose proof E as Normal;
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Run & _ & ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=
Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start Yxo en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkY _ _ _ _ Normal). }
pose proof(YaSw start en digits M At W)as Writes.
destruct(Ye19 en mid _ fp sp digits ws bs item lo hi rv
Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)
as(stop & Ptr & Grow & Limit & Record & Own & Read & Graph & Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
pose proof(YaeS _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
change(Yp1 start mid ws lo hi).
refine(YSs start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qdnm.

Module Qdnn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdnm QN9 Qcn QcX Qmd QaB Qgq Qg9 Qgs Qbu Qd5 Qci QaZ Qbz QbH Qb0 Qey Qc8 Qah Qax Qfl QQ QG QJ Qaf QN QT Qbi Qab Qaa Qaj Qau Qad Qaw Qae QaS Qai QaN Qg5 Qar Qav Qam Qbg QcF QdK Qhp QmZ QatJ.
Import QaKc.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")Ynx(before_mark(Ylj "execute_block")Yo0)=true.
Proof. vm_compute;reflexivity. Qed.

Import QtX.

Theorem YjcV input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start Yzu t /\
reached Yzu t(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo t hp /\ w2n hp<=w2n Yy /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\ YbR t hp ws item /\ Ycw t hp /\
(exists lo hi,Y5G lo hi /\Yul t ws bs lo hi /\Yp1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yad _ _ _ D)as Base.
destruct(YjcR input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YaG2 start s lower M Base Prior Saved Visit
ltac:(pose proof(YaH _ _ _ _ Next);lia))as(h & fp & sp & P & O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as <-.
destruct(YbYw _ s sys(proj1 Ms)Next)as(t & Path & Rest).
pose proof(Yd3 _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Check & _).
destruct(YfW _ _ _ _ _
(YxG _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last & Run & Mg).
pose proof(f_equal snd Mg : globals last=globals t)as G.
pose proof(f_equal fst Mg : memory last=memory t)as Data.
assert(Credit:YaG(w2n h)(globals t)).
{ rewrite <-G;refine(Yp8 _(Ytr _)_(YaHI _)
(before_mark(Ylj "execute_block")Yo0)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop & Ptr & Grow & Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite <-G;exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)
environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-G;exact(Yao _ _(proj1 block_pointer_after_init) (before_mark(Ylj "execute_block")Yo0,s)(proj1 Ms)
eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite <-Data;exact(YaMq s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YDK s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+ exact(Yqm s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+ exists lo,hi;split;[exact SourceLow|split].
* exact(Yaqi s t ws bs h lo hi Forest(proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
* pose proof(YaeS _ _ _ _ Cache)as Fit.
exact(YSs start s t ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.

Theorem YjcS input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists en hp ws bs item,reached QG.entry_call start Yjd en /\
reached Yjd en(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo en hp /\ w2n hp<=w2n Yy /\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YV item b len ->w2n b+len<=w2n bs) /\
Yba start ws /\ YbR en hp ws item /\ Ycw en hp /\
(exists lo hi,Y5G lo hi /\Yul en ws bs lo hi /\Yp1 start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(YjcV input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & Facts).
assert(Cs:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YoP YamO)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(p & en & Call & Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaT _ _(proj1 header_excludes_system)YamO _ _ sys
(Ye5 _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qdnn.

Module Qdno.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdnn QN9 Qcn QcX Qmd Qb0 QbR QbJb Qf5 Qbef Qg3 Qhm Qg9 QcL Qai QaN QaS Qey Qah Qax Qfl Qbz QQ QG QJ Qaf QN QT Qbi Qab Qaa Qaj Qau Qad Qaw Qae Qar Qam Qbg QcF QatJ.
Import QaKc.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")Ynx Yjd=true.
Proof. vm_compute;reflexivity. Qed.

Import QtX.

Theorem Yjcq input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start Yw4 b /\
reached Yw4 b(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo b hp /\ w2n hp<=w2n Yy /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YV item p len ->w2n p+len<=w2n bs) /\
Yba start ws /\ YbR b hp ws item /\ YL0 b bo bo /\
(exists lo hi,Y5G lo hi /\Yul b ws bs lo hi /\Yp1 start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yad _ _ _ D)as Base.
destruct(YjcS input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(en & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad & _)|(q & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yo s hp)in H.
change(YbR s hp ws item)in Cache.
change(Ycw s hp)in Tab.
change(Yp1 start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached Yjd en Yaq s)
by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(Yn _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as <-.
change(reached(Seq YtI(Seq YpV YrY))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad & _)|(q & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YtI _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad & _)|(q & out & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpV _ _ sys(Ye5 _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(YtI,s)=(None,?mid),
Clear:evaluate(YpV,?mid)=(None,?out) |- _=>
set(output:=out)in *;
destruct(Ya5c s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)
as(Out & Room & Pa & Oa & KeepTable);
destruct(Ya5g s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)
as(_ & BsClear & KeepClear)
end.
assert(Ready:YL0 output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yaa bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached Yjd en YrY output)
by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(Yb6L _ output sys bo bo Mo Ready R4)
as(b & Path & Tail & Layout & (_ & BsFactory & KeepFactory)).
pose proof(Yn _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_ & _ & (stop & Ptr & Grow & Limit) & _).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)
by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YDK s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
exists lo,hi;split;[exact SourceLow|split].
+ assert(Frontier:YaG(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(now rewrite BsFactory,BsClear).
exact(Yaqi s b ws bs bo lo hi Forest(proj1 P)
Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+ pose proof(YaeS _ _ _ _ Cache)as Fit.
exact(YSs start s b ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qdno.

Module QcEr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdno QN9 Qcn QcX Qmd Qdm Qdh Qb2 Qg3 Qf5 Qe9 QeB Qhm Qai QaN QaS Qey Qah Qax Qfl Qbz QQ QG QJ Qaf QN QT Qbi Qab Qaa Qaj Qau Qad Qaw Qae Qar Qam Qbg QatJ QaAf.
Import QaKc.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:
initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop & _ & Room & _ & Rest);specialize(IH stop Rest);lia.
Qed.

Local Example builder_prefix_keeps_witness_pointer:
keeps_key(strlit "ws")Ynx Yw4=true.
Proof. vm_compute;reflexivity. Qed.

Import QtX.

Theorem YeAx input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo b hp /\ w2n hp<=w2n Yy /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YV item p len ->w2n p+len<=w2n bs) /\
Yba start ws /\ YbR b hp ws item /\ YL0 b bo bo /\
YTn b(w2n bo+88) /\
(exists lo hi,Y5G lo hi /\Yul b ws bs lo hi /\Yp1 start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(Yjcq input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & bo & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Layout & fLo & fHi & WitnessLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Yap4 start s lower M(Yad _ _ _ D)Prior Saved Visit
ltac:(pose proof(YaH _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & ret & E & Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & out & Sk & Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _
(Ye5 _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as <- end.
match goal with Run:evaluate(YP3,s)=(None,?st)|-_=>
set(b:=st)in *;pose proof(YbOA s b bo bo Ms A Layout Run)as Out;
destruct(YaZp s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)
as(Regions & lo & Low & _ & BsKeep & Keep);
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte
end.
pose proof Regions as(origin & buf & stop & Front & Ptr & Align & (Room & Limit) & Key & Tables).
pose proof(builder_rows_before_buffer b Yvp origin buf Tables)as Grow.
assert(At:reached Yw4 s YaW b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)
builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_ & _ & (cursor & Current & End & _) & _).
unfold Yo in H;rewrite H in Current;injection Current as <-.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YDK s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+ exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+ exists fLo,fHi;split;[exact WitnessLow|split].
* assert(Frontier:YaG(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Yaqi s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
* pose proof(YaeS _ _ _ _ Cache)as Fit.
exact(YSs start s b ws fLo fHi Registry Dom Byte
(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QcEr.

Module QazF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import QbW Qmy Ql2 QPs QxW QeE.
Import QZy.
Import Qjc.
Import Qbb Qb5 Qa9 QdD QdR QKh Qg6 Qfd Qe0.
Lemma YctW {F}(s:state 64 F)owner lo hi hp rows row:
sourceBase<=w2n lo ->w2n hi<=w2n hp ->YMH row ->List.In row rows ->
records_in_order s owner lo hi rows ->exists item,Yaj s owner(record_offset row)(Yv item) /\
YaM s hp item /\Yas item=record_key_size row /\w2n lo<=w2n(Yv item).
Proof.
intros Base Top Compat In Rs.
destruct(YaCE s owner lo hi rows row In Rs)as(tab & stop & Low & (Slot & Span & Empty) & Bound).
destruct(YaNF s tab stop row ltac:(lia)Compat Empty)as(item & Addr & Size & Str & B & W & Wide & Contents).
exists item;rewrite Addr;split;[exact Slot|split;[|auto]].
apply(YpT s stop hp item ltac:(lia)).
split;[split;[exact B|split;[exact W|split;[exact Wide|now apply YJM]]]|].
left;rewrite Addr;destruct Empty as(ks & ns & ord & half & _ & _ & Root & _);exact Root.
Qed.


Theorem YdwN {F}(s:state 64 F)bs hp:
sourceBase<=w2n(Yaa bs(n2w 80)) ->w2n(YE bs)<=w2n hp ->Yo s hp ->
YrC s bs ->YcB s bs.
Proof.
intros Base Top Ptr(_ & _ & Rs).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YctW s bs _ _ hp _ _ Base Top(YbbP _ In)In Rs)as(a & Slot & R & Width & Low).
exists hp,a;exact(conj Ptr(conj Slot(conj R Width))).
Qed.
End QazF.

Module Qaqn.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qad QN Qaf QJ QG QT Qae Qat Qan QtX Qg6 QbG Qai Qbb Qa9 QaI Qb2 QaB Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QaD6 QcEr Qhi QaKc QatJ Qlz QazF Qaz Qfd QaO QbI Qs1 Qf5 QcX Qaw QgL Qam Qau QeC.
Import Qagh QY.
Theorem YcUf input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b hp ws lo hi bs storage,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo b hp /\Y0J start b hp ws lo hi bs storage /\Ybvg b ws bs storage.
Proof.
intros D start Sys Cut U P.
destruct(YeAx input ctxt s0 k sys lower D Sys Cut U P)
as(b & hp & ws & bs & bo & item & At & Path & H & Limit & Bs & Older & Work & Cache & Layout & Builder & lo & hi & (Floor & High) & Forest & Reg).
destruct(YeAw input ctxt s0 k sys lower D Sys Cut U P)
as(b' & hdr & bo' & arr & pl & rows & n & bs' & At' & _ & (_ & Head & (top & Ptr & Amt) & _) & _ & _ & (_ & Bs' & _ & _ & Low & End & _) & Key & Initial & _).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YfZ start b b' C At At')as ->.
rewrite Bs in Bs';injection Bs' as <-. unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
pose proof Initial as(Base & KeyLow & Rs).
assert(Member:List.In(Build_record_table 32 20 24 32)(block_rows++[YaC]))by(cbn[block_rows List.app List.In];tauto).
destruct(YctW b' bs(Yaa bs(n2w 80))(YE bs)hp(block_rows++[YaC])(Build_record_table 32 20 24 32)ltac:(pose proof Base;lia)ltac:(lia) (YbbP _ Member)Member Rs)
as(storage & Slot & Row & Width & Bound).
pose proof(proj2(proj2(proj2 Forest)))as Hi.
pose proof Cache as(Ws & _ & _ & Gap & _).
assert(WsBs:w2n ws+40<=w2n bs)by(specialize(Older _ _(or_introl(conj eq_refl eq_refl)));lia).
assert(StorageLow:hi<=w2n(Yv storage))by lia.
exists b',hp,ws,lo,hi,bs,storage;split;[exact At'|split;[exact Path|split;[exact H|]]].
split.
2:{ split;[lia|split;[lia|]].
assert(Ix:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YctW b' bs(Yaa bs(n2w 80))(YE bs)hp _ _ ltac:(lia)ltac:(lia)(YbbP _ Ix)Ix Rs)as(index & Index & _ & _ & Order).
intros tab(_ & Word);destruct Index as(_ & Val);change(Yj b' bs 72=panSem.Word(Yv index))in Val;rewrite Word in Val;injection Val as ->;lia. }
unfold Y0J;split;[exact Limit|split;[lia|split;[exact High|split;[exact Hi|split;[lia|split;[exact Ws|split;[exact Reg|split;[exact Bs|split;[lia|split;[|exact(conj Slot(conj(proj1 Row)(conj Width StorageLow)))]]]]]]]]]].
exact(YdwN b' bs hp ltac:(lia)ltac:(lia)H Initial).
Qed.
End Qaqn.

Module Qb2p.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qd9 QT QJ Qa3 Qavk QaBz.
Local Opaque evaluate.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Lemma YdvH {F} k sh f args tail(en u caller:state 64 F)target:
lchild(DecCall k sh f args tail)en tail u ->
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)en target caller ->
lreach tail u target caller.
Proof.
intros Edge Ne At;destruct(lreach_first _ _ _ _ At)as[(Eq & _)|(q & v & Step & Rest)];[contradiction|].
inversion Edge;subst;inversion Step;subst.
repeat match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(? & ? & ? & ?)end.
match goal with R:lreach ?p ?x ?t ?c |- lreach ?p ?y ?t ?c =>replace y with x by congruence;exact R end.
Qed.
Theorem YeZY {F}(en copied gate site:state 64 F)p:
lchild replay en YDN copied ->lchild YDN copied YoY gate ->
p<>replay ->p<>YDN ->lreach replay en p site ->lreach YoY gate p site.
Proof.
intros Copy New D1 D2 At.
apply(YdvH _ _ _ _ _ copied gate site p New D2).
exact(YdvH _ _ _ _ _ en copied site p Copy D1 At).
Qed.
Import Qcr.
Local Lemma child_length {F} p(s:state 64 F)q u:lchild p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof.
destruct 1;cbn[subs List.length];try rewrite List.length_app;try lia.
destruct(negb _);lia.
Qed.
Local Lemma Ykrj {F} p(s:state 64 F)q u:lreach p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof. induction 1;[lia|eapply Nat.le_trans;[eapply child_length;eassumption|assumption]]. Qed.
Local Lemma YgS0 {F} p(s t:state 64 F):
(p=YDN \/p=YoY) ->lreach p s p t ->s=t.
Proof.
intros Is At;destruct(lreach_first _ _ _ _ At)as[(_ & Eq)|(q & u & Edge & Tail)];[congruence|].
pose proof(Ykrj _ _ _ _ Tail)as Le.
assert(Lt:(List.length(subs q)<List.length(subs p))%nat)by(destruct Is as[->| ->];inversion Edge;subst;apply Nat.lt_succ_diag_r);lia.
Qed.
Theorem YgSZ {F}(en copied gate:state 64 F):
lreach replay en YDN copied ->lreach YDN copied YoY gate ->
lchild replay en YDN copied /\lchild YDN copied YoY gate.
Proof.
intros First Second;split.
- destruct(lreach_first _ _ _ _ First)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(E:q=YDN)by(inversion Edge;reflexivity);subst q.
rewrite <-(YgS0 _ u copied(or_introl eq_refl)Tail);exact Edge.
- destruct(lreach_first _ _ _ _ Second)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(E:q=YoY)by(inversion Edge;reflexivity);subst q.
rewrite <-(YgS0 _ u gate(or_intror eq_refl)Tail);exact Edge.
Qed.
End Qb2p.

Module QcWl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import extra.
Import Qnf QZ QaQp Qam QcD8 Qk2 Qa4 QnD QbL Qak Qd9 QY QaBy QaBz Qa2 ProtectedGlobal Qah Qcw QdP QyN QcJ Qgt QnU QNI.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition sw_tail:=match YoY with Dec _ _ _ p=>p|_=>Skip end.
Local Example read_checks:call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yh guestFn_htab_copy)=true /\
call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yh guestFn_htab_new)=true /\
keeps_local(strlit "sw")sw_tail &&nobind(strlit "sw")sw_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YkHy {F}(en caller:state 64 F)cache row bs tab p:
mapped en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybb en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yaj en bs 72(Yv row) ->
w2n bs+40<=w2n cache ->Yaj en bs 32 tab ->
(p=YapQ \/p=YaEt) ->lreach replay en p caller ->Ya caller(strlit "sw")tab.
Proof.
intros M H Al L Row Bs[Dom Slot]Fit[D32 V32]Item Visit.
assert(Diff:p<>replay /\p<>YDN /\p<>YoY)by(destruct Item as[->| ->];repeat split;discriminate).
destruct Diff as(D1 & D2 & D3).
assert(Arg:eval en(Ya7(strlit "bs")72)=Some(ValWord(Yv row))).
{ unfold Ya7;cbn[eval];rewrite(Ydy _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold Yj in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(ProofBatch0063.Qavk.YdjD _ _ _ _ YDN en caller p D1 Visit)as(body & ls & rt & val & z & (vs & Args & Lookup & _) & Run & Step & Tail).
change(OPT_MMAP(eval en)[Ya7(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(proj1 M)in Lookup;destruct(YdY _ _ _ _ _ _ _ _ ProofBatch0063.Qavk.copy_decl Lookup)as(q & [= <-] & T & ->).
set(entry:=set_locals ls(dec_clock en))in *.
destruct(Ye1r false entry z cache row val M(Ya7Y en entry cache row Row eq_refl eq_refl eq_refl)H Al L T Run Logic.I)
as(keys & nodes & ord & stop & -> & Hz & Az & Limit & Rc & J & Old).
set(copied:=set_var(strlit "cache")(ValWord cache)(set_locals(locals en)z))in *.
assert(Mc:mapped copied)by exact(YP _ _ _ _ Run M).
pose proof(YbD(strlit "bs")_(Ybw _ 6)_(proj1 read_checks)entry z _(proj1 M)Run)as Bs1.
destruct(ProofBatch0063.Qavk.YdjD _ _ _ _ YoY copied caller p D2 Tail)as(body & ls2 & rt2 & v & last & Enter & Body & Step2 & Rest).
pose proof Enter as(vs & _ & Lookup2 & _);rewrite(proj1 Mc)in Lookup2.
destruct(Yb9p copied last(strlit "htab_new")vs body ls2 rt2 _ v eq_refl Mc Hz Limit Lookup2 Body)as(_ & Older).
pose proof(Yai copied _ vs _ _ _ body ls2 rt2(proj1 Mc)QaBz.new_decl ltac:(rewrite(proj1 Mc);exact Lookup2))as ->.
set(gate:=set_var(strlit "new_roots")v(set_locals(locals copied)last))in *.
pose proof(YbD(strlit "bs")_(Ybw _ 6)_(proj1(proj2 read_checks)) (set_locals ls2(dec_clock copied))last _(proj1 Mc)Body)as Bs2.
assert(Global:FLOOKUP(globals gate)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs));rewrite Bs2;change(FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs));rewrite Bs1;exact Bs).
assert(Top:w2n cache<=w2n stop).
{ pose proof(YaoK z stop(Ycjf row cache keys nodes ord)cache 88 cache Rc
(or_introl(conj eq_refl eq_refl))ltac:(unfold YA;lia))as(_ & Bound);lia. }
assert(Adr:w2n(bs+n2w 32)%w=w2n bs+32)by(rewrite Yq by(pose proof(w2n_lt cache);lia);reflexivity).
assert(Cell:memory gate(bs+n2w 32)%w=panSem.Word tab).
{ change(memory last(bs+n2w 32)%w=panSem.Word tab);rewrite Older by lia;change(memory z(bs+n2w 32)%w=panSem.Word tab);rewrite Old by lia;exact V32. }
change(lreach(Dec(strlit "sw")One(Ya7(strlit "bs")32)sw_tail)gate p caller)in Rest.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq & _)|(value & Read & Path)];[contradiction D3|].
destruct(YWb _ _ _ _(Ydy _ _ _ _ Global)Read)as(w & -> & Word).
rewrite Cell in Word;injection Word as <-.
unfold Ya;rewrite(YiQ _ _ _ _ _(proj2(proj2 read_checks))Path);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcWl.

Module Qchg.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcWl QNI Qk2 Qa4 Qbl QaQp.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Yc5s {F}(en site:state 64 F)cache upper bs row storage hi p:
mapped en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->
Ybb en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
Yaj en bs 72(Yv row) ->w2n bs+40<=w2n cache ->
Yaj en bs 32(Yv storage) ->w2n upper<=w2n cache ->Ybb en upper storage ->hi<=w2n(Yv storage) ->
(p=YapQ \/p=YaEt) ->lreach replay en p site ->Ypl en upper hi site ->
Ya site(strlit "sw")(Yv storage) /\Ybb site cache storage.
Proof.
intros M H Al L Row Bs Slot Fit Sw Upper Ready Floor It At(_ & Frame).
split;[exact(YkHy en site cache row bs _ p M H Al L Row Bs Slot Fit Sw It At)|].
pose proof Ready as(Base & Key & Wide & Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
pose proof(Yac _ _ _ _ At)as Reach.
apply(Ylh en site upper cache _ _ _(table_lanes storage)_ Content Upper Key eq_refl
(YbN _ _ _ _ Reach)(QNI.reached_byte_order _ _ _ _ Reach)).
intros b n w Seg C;destruct(YaoK en upper storage b n w Ready Seg C)as(Lo & Top).
exact(Frame w ltac:(lia)Top).
Qed.
End Qchg.

Module Qdnp.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa3 QJ Qdf Qf2 Qac QaC QaY.
Open Scope N_scope.
Local Opaque evaluate.

Import Q0o.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis monotone:forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t.
Local Abbreviation YPw := (Q0o.YPw root en P).

Hypothesis atomic:forall p,leaf p=true ->YPw p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma YhOC g b:ordinary_with_bytes b=true ->YPw b ->YPw(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfQ b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(monotone s(dec_clock s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcP];lia)Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in *;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem YfwV p:normal_region_check leaf bound p=true ->YPw p.
Proof.
induction p;cbn[normal_region_check];match goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(monotone u(YcP st u _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcP];lia)(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(monotone st(set_var _ v st)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcP];lia)Own)Body)).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;destruct(Ya3 _ _ _ _ Run)as(u & Left & Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O & B);apply YhOC;auto.
- rewrite andb_true_iff;intros(C & B)st t At Own Run.
destruct(Ya6F _ _ _ _ _ _ _ Run)as(u & v & Edge & Body & ->).
exact(monotone v(YcP st v _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcP];lia)(IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem YhOB q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true /\P t) \/
exists mark s,leaf mark=true /\lreach root en mark s /\P s /\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe & Own)|(m & u & Hit & Start & Entry & Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(monotone s(set_var x val s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcP];lia)Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(YfwV p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+ exact(YfwV p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)H2).
+ pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qdnp.

Module Qb2q.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad QaB Qac Qat.
Import Q0o Qao QJ Qaf Qa3 Qfe QgM QOW QbN Qd9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaDJ Qdnp QaN.
Lemma Ygqe {F} root(en:state 64 F)(P:state 64 F->Prop)family:
normal_region_check(YaPH family)family root=true ->
(forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t) ->
(forall p f args,family f=true ->YJ p f args ->Yb9q root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YaPH family p=true ->YPw root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YaPH]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
- destruct v;try discriminate;destruct(YcU _ _ _ _ Run)as(x & _ & ->);eapply(Same u);[reflexivity|apply N.le_refl|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+ destruct(YqM _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
eapply(Same z);[reflexivity|apply N.le_refl|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YE6 _ _ _ _ _ Run)))|exact Body].
+ destruct(call_none _ _ _ _ Run)as(body & ls & rt & val & z & Enter & Body & ->).
eapply(Same z);[reflexivity|apply N.le_refl|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|apply N.le_refl|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(YhOB root en P(YaPH family)family Same Atom Bind q s Check Initial Site)as[(_ & Done)|(p & u & Leaf & At & Own & Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(? & ? & Edge & _)];[exact Own|].
inversion Edge;subst;cbn[YaPH]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.

 
Theorem YgWw {F} root(en:state 64 F)(P:state 64 F->Prop)family:
normal_region_check(YaPH family)family root=true ->
(forall s t,Yl t=Yl s ->P s ->P t) ->
(forall p f args,family f=true ->YJ p f args ->forall s pc ls rt ret t,
lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Frame Calls Init.
assert(Sweep:forall used q s,lreach root en q s ->clock en-clock s<=used ->P s).
{ induction used as[used IH]using(well_founded_induction N.lt_wf_0).
intros q s Route Bound.
set(Cut:=fun t:state 64 F=>clock en-clock t<=used ->P t).
enough(C:Cut s)by(exact(C Bound)).
eapply(Ygqe root en Cut family Check).
- intros x y Same Decl Own Limit;apply(Frame x y Same);apply Own;lia.
- intros p f args Family Here x pc ls rt ret t At Own Enter Run Limit.
pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le.
apply(Calls p f args Family Here x pc ls rt ret t At ltac:(apply Own;lia)Enter Run).
intros target prior Visit Strict;pose proof(YaH _ _ _ _(Yac _ _ _ _ Visit))as Top.
eapply(IH(clock en-clock prior));[lia|exact Visit|lia].
- exact(fun _=>Init).
- exact Route. }
intros q s At;exact(Sweep _ q s At(N.le_refl _)).
Qed.
End Qb2q.

Module Qby2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qchf.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition replay_setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Local Example pair_sites_checked:
normal_region_check(YaPH YaY8)YaY8 YoY=true /\
List.filter replay_setter_site(subs YoY)=[YdZv;YdZV;YVr].
Proof. vm_compute;split;reflexivity. Qed.
Definition YbN1 f:=YaY8 f &&negb(Yad7 f||YaY7 f||bool_decide(f=strlit "htab_set")).
Import Qb2q.
Definition Yb0T {F} root(en:state 64 F)(P:state 64 F->Prop)p f args:=
forall s pc ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t.
Theorem YkHE {F}(start en copied u:state 64 F)cache roots protect:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en YDN copied ->lreach YDN copied YoY u ->
Ya copied(strlit "cache")cache ->Ya u(strlit "new_roots")roots ->w2n cache<=w2n roots ->
YyT cache roots protect u ->YbN7 en cache ->
(forall p f args,YbN1 f=true ->YJ p f args ->
Yb0T YoY u(YyT cache roots protect)p f args) ->
forall q caller,lreach YoY u q caller ->YyT cache roots protect caller.
Proof.
intros M B Outer Copy Root Cache Roots Order Init Items Writers.
apply(YgWw YoY u _ YaY8(proj1 pair_sites_checked));[exact(YbN9 _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Body History.
pose proof(Qaq8.YKI _ _ _ _ _ _ Root At)as Tail.
pose proof(Qaq8.YKI _ _ _ _ _ _ Copy Tail)as Route.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Route))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
pose proof(path_mapped _ _ _ _ M Outer)as Me.
destruct(Yad7 f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
apply(YbN9 _ _ _ s t);[exact(ProofBatch0063.Qasv.Yate f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Body)|exact Own]. }
destruct(YaY7 f)eqn:Alloc;[exact(YgSU s t cache roots protect f args pc ls rt ret Ms Alloc Own Enter Body)|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Test.
2:{ assert(W:YbN1 f=true)by(unfold YbN1;rewrite Family,Read,Alloc,Test;reflexivity).
exact(Writers p f args W Here s pc ls rt ret t At Own Enter Body History). }
apply bool_decide_spec in Test;subst f.
assert(In:List.In p(List.filter replay_setter_site(subs YoY))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[E _];subst;reflexivity. }
rewrite(proj2 pair_sites_checked)in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_ <-].
- eapply proj1;eapply(YcyR start s t cache roots protect(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(YcyN copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(Yhcw false en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site)).
- apply YdRE;eapply proj1;eapply(YcyR start s t roots cache protect(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret M B Actual
(or_intror eq_refl)(YbOQ u s roots _ Roots At)(YdRE _ _ _ _ Own));[|exact Enter|exact Body].
intros key V;pose proof(Yhcw true en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia.
- eapply proj1;eapply(YcyR start s t cache roots protect(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(YcyN copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(YflJ en s cache key Me Route V(fun x Site=>Items _ x(or_introl eq_refl)Site)).
Qed.
End Qby2.

Module Qcrw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qby2 Qchf QaQp Qis QeV Qd7.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Example YeZX:List.filter replay_setter_site(subs replay)=[YdZv;YdZV;YVr].
Proof. vm_compute;reflexivity. Qed.
Definition YgSV {F}(en:state 64 F)cache:Prop:=
forall p caller args,lreach replay en p caller ->YJ p(strlit "htab_set")args ->
exists roots,Ya caller(strlit "cache")cache /\Ya caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\YyT cache roots(YEI cache)caller.
Local Lemma YeZe {F}(en caller last:state 64 F)ws hi cache roots:
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->Ypl en ws hi caller ->
YyT cache roots(YEI cache)last ->
(forall a,YEI cache a ->memory last a=memory caller a) ->
Ypl en ws hi last.
Proof.
intros Low Enough Old(_ & Saved)(hp & r & b & Ptr & Lim & A & _ & _ & _ & R & _)Writes.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A;lia. }
split;[exists hp;split;[exact Ptr|split;lia]|].
intros a L U;rewrite Writes;[exact(Saved a L U)|].
exists(n2w 88),(w2n cache-88);change(w2n(n2w 88:word 64))with 88;unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Import QaV.
Theorem YgS6 {F}(start en caller t:state 64 F)cache ws hi roots p args pc ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
(forall q x,(q=YapQ \/ q=YaEt) ->lreach replay en q x ->clock caller<=clock x ->
exists row,Ya x(strlit "sw")(Yv row) /\Ybb x cache row /\Yas row=20) ->
Ya caller(strlit "cache")cache ->Ya caller(strlit "new_roots")roots ->
w2n cache+88<=w2n roots ->YyT cache roots(YEI cache)caller ->
YJ p(strlit "htab_set")args ->lreach replay en p caller ->Ypl en ws hi caller ->
QJ.entry_call caller(strlit "htab_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(r,t) ->Yaf r ->YyT cache roots(YEI cache)t /\Ypl en ws hi t.
Proof.
intros M B Scope Low Enough Older Items Cache Roots Order Pair Here At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Scope)as Me.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ At))as Actual.
destruct(YcG caller t(strlit "htab_set")args pc ls rt r(YN _ _(proj1 M)_ _ Actual)
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(In:List.In p(List.filter replay_setter_site(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
rewrite YeZX in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_ <-].
- destruct(YcyR start caller t cache roots(YEI cache)(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret
M B Actual(or_introl eq_refl)Cache Pair
(fun key V=>Yfbh false en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site))Enter Run)as(New & Words).
exact(conj New(YeZe en caller t ws hi cache roots Low Enough Older Prior New Words)).
- destruct(YcyR start caller t roots cache(YEI cache)(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret
M B Actual(or_intror eq_refl)Roots(YdRE _ _ _ _ Pair)
ltac:(intros key V;pose proof(Yfbh true en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia)Enter Run)as(New & Words).
pose proof(YdRE _ _ _ _ New)as PairT;exact(conj PairT(YeZe en caller t ws hi cache roots Low Enough Older Prior PairT Words)).
- destruct(YcyR start caller t cache roots(YEI cache)(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret
M B Actual(or_introl eq_refl)Cache Pair
(fun key V=>Yd7c en caller cache key Me At V(fun x Site=>Items _ x(or_introl eq_refl)Site))Enter Run)as(New & Words).
exact(conj New(YeZe en caller t ws hi cache roots Low Enough Older Prior New Words)).
Qed.

Theorem YkHV {F}(start en:state 64 F)cache ws hi:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
YbN7 en cache ->YgSV en cache ->
forall p args,YJ p(strlit "htab_set")args ->
Yha replay en(Ypl en ws hi)p(strlit "htab_set")args.
Proof.
intros M B Scope Low Enough Older Items Tables p args Here caller pc ls rt r t At Prior Enter Run Flow.
destruct(Tables p caller args At Here)as(roots & Cache & Roots & Order & Pair).
exact(proj2(YgS6 start en caller t cache ws hi roots p args pc ls rt r M B Scope Low Enough Older
(fun q x It Reach _=>Items q x It Reach)Cache Roots Order Pair Here At Prior Enter Run Flow)).
Qed.
End Qcrw.

Module Qbm5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb2p Qchg Qcrw Qby2 Qb2q Qd9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YbxF {F}(en:state 64 F)cache roots upper hi(s:state 64 F):=
YyT cache roots(YEI cache)s /\Ypl en upper hi s.
Theorem YkH6 {F}(start en copied gate:state 64 F)cache roots upper bs row storage hi p args:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybb en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yaj en bs 72(Yv row) ->w2n bs+40<=w2n cache ->
Yaj en bs 32(Yv storage) ->w2n upper<=w2n cache ->Ybb en upper storage ->Yas storage=20 ->
88<=hi ->112<=w2n cache ->hi<=w2n(Yv storage) ->
lchild replay en YDN copied ->lchild YDN copied YoY gate ->
Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->
YJ p(strlit "htab_set")args ->
Yb0T YoY gate(YbxF en cache roots upper hi)p(strlit "htab_set")args.
Proof.
intros M B Scope H Al Lim Row Bs Slot Fit Sw Upper Ready Width Hi Enough Floor Copy New Cache Roots Order Here
s pc ls rt ret t At(Pair & Interval)Enter Run History.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(Qaq8.YKI _ _ _ _ _ _ Second At)as Tail.
pose proof(Qaq8.YKI _ _ _ _ _ _ First Tail)as All.
assert(Decl:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Lt;destruct Enter as(vs & _ & _ & Tick);cbn[set_locals dec_clock clock set_clock]in Lt;lia. }
refine(YgS6 start en s t cache upper hi roots p args pc ls rt(Some(panSem.Return ret))M B Scope Hi Enough Upper
_(YcyN copied s cache p Cache Tail)(YbOQ gate s roots p Roots At)Order Pair Here All Interval Enter Run Logic.I).
intros q x Item Reach Old.
assert(Suffix:lreach YoY gate q x).
{ apply(YeZY en copied gate x q Copy New);[destruct Item as[->| ->];discriminate|destruct Item as[->| ->];discriminate|exact Reach]. }
pose proof(proj2(History q x Suffix ltac:(lia)))as Words.
destruct(Yc5s en x cache upper bs row storage hi q(path_mapped _ _ _ _ M Scope)H Al Lim Row Bs Slot Fit Sw Upper Ready Floor Item Reach Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)).
Qed.
End Qbm5.

Module Qb87.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcg7 QlG QT QU Qcr Qdj QaV Qaz2 QQ Qdy QeV Qab Qd7 Qaf Qao QJ QaS QtX Qchd QbNy QapX Qaa QN Qa3 QG Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Local Definition Yfmg p:=
if invokes_name(strlit "encode_account")p
then YbN4(strlit "enc")p || YbN4(strlit "enc2")p
else true.

Local Example replay_account_calls_checked:
forallb Yfmg(Qcr.subs replay_body)=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YhuZ p key args:
YbN4 key p=true ->YJ p(strlit "encode_account")args ->
List.nth_error args 4=Some(Var Local key).
Proof.
destruct p;cbn[YbN4];try discriminate.
lazymatch goal with |-context[match ?ops with _=>_ end] =>
destruct ops as[|a[|b[|c[|d[|out[|extra more]]]]]]end;try discriminate.
destruct out;try discriminate;destruct v;try discriminate.
intros Check Here;cbn[YJ]in Here;destruct Here as(_ & <-).
apply andb_true_iff in Check as(_ & Name);apply bool_decide_spec in Name;subst;reflexivity.
all:destruct out;intro Impossible;cbn in Impossible;try discriminate Impossible.
all:match goal with kind:varkind |- _=>destruct kind;discriminate Impossible end.
Qed.

Local Example account_encoder_decl:
FLOOKUP Yi(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],
(Yh guestFn_encode_account,One)) /\Yeu(strlit "encode_account")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YkHe {F}(start en s t:state 64 F)ws lo hi upper p args body ls rt r:
mapped start ->reached QG.entry_call start replay_body en ->
Yp1 start en ws lo hi ->hi<=w2n upper ->
YaG(w2n upper)(globals en) ->
lreach replay_body en p s ->YJ p(strlit "encode_account")args ->
QJ.entry_call s(strlit "encode_account")args body ls rt ->
Ypl en upper hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
Ypl en upper hi t.
Proof.
intros Map Scope Layout Hi Alloc At Here Enter(Heap & Keep)Run Flow.
pose proof(YN _ _(proj1 Map)_ _ Scope)as EntryCode.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(Yn _ _ _ _ _ _ Scope Reach)as Actual.
pose proof(YN _ _(proj1 Map)_ _ Actual)as Code.
pose proof(YflU start s p args Map Actual Here)as HashBinding.
destruct(YcG s t(strlit "encode_account")args body ls rt r
Code(proj2 account_encoder_decl)Enter Run Flow)as(ret & ->).
assert(Mark:invokes_name(strlit "encode_account")p=true).
{ unfold invokes_name;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(proj1(forallb_forall _ _)replay_account_calls_checked p(Qcr.lreach_sub _ _ _ _ At))as SiteCheck.
unfold Yfmg in SiteCheck;rewrite Mark in SiteCheck.
assert(Site:exists key,(key=strlit "enc" \/ key=strlit "enc2") /\YbN4 key p=true).
{ apply orb_true_iff in SiteCheck as[First|Second];[exists(strlit "enc")|exists(strlit "enc2")];auto. }
destruct Site as(key & Key & Match).
destruct(YkHc en s(w2n upper)p key EntryCode Alloc At Key Match)as(out & Out & Low & Extent).
destruct(Ydi s(strlit "encode_account")args body ls rt _ _ _
4%nat(strlit "out")(Var Local key)Code Enter(proj1 account_encoder_decl)eq_refl
(YhuZ p key args Match Here))as(destination & -> & Eval & Bound).
change(eval s(Var Local key)=Some(ValWord out))in Out.
rewrite Out in Eval;injection Eval as <-.
destruct Layout as(_ & _ & _ & _ & HashRoom & _).
assert(Scratch:forall scratch,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch) ->
w2n scratch+32<=hi).
{ intros scratch Pointer;rewrite HashBinding in Pointer;pose proof(HashRoom scratch Pointer);lia. }
assert(Width:w2n Yy+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ye1I(set_locals ls(dec_clock s))t out ret Code Bound ltac:(lia)
(fun scratch Pointer=>ltac:(pose proof(Scratch scratch Pointer);lia))Run)
as(scratch & Pointer & Globals & Words).
pose proof(Scratch scratch Pointer)as Below.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Words by(first[left;lia|right;lia]);exact(Keep a L U).
Qed.
End Qb87.

Module QcEs.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQp Qa9o Qbjy Qb87 Qcg7 QtX Qdj Qan QiO Qchd.
Local Example parents:forallb YdtB(subs YoY)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YhA5 {F}(en caller:state 64 F)site xs:
lreach YoY en site caller ->YJ site(strlit "encode_account")xs ->
exists s key a ls rt val t,
lreach YoY en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s /\
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:YclY site=Some xs)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:YclY YoY=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _)parents p(lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[YdtB]in Check;unfold YcLt in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply Yfpt in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply YfSc.
Qed.

Theorem Yj41 {F}(start en u caller t:state 64 F)cache roots protect ws lo hi p args pc ls rt ret:
mapped start ->reached QG.entry_call start(Yh guestFn_compute_state_root)en ->
Yp1 start en ws lo hi ->hi<=w2n cache ->w2n cache<=w2n roots ->
lreach(Yh guestFn_compute_state_root)en YoY u ->
lreach YoY u p caller ->YJ p(strlit "encode_account")args ->
QJ.entry_call caller(strlit "encode_account")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YoY u q prior ->clock t<clock prior ->YyT cache roots protect prior) ->
YyT cache roots protect t.
Proof.
intros M Scope Layout Early Order Begin At Here Enter Run History.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _(Qaq8.YKI _ _ _ _ _ _ Begin At)))as Actual.
pose proof(YflU start caller p args M Actual Here)as Hash.
pose proof(YN _ _(proj1 M)_ _ Actual)as C.
destruct(YhA5 u caller p args At Here)
as(s & key & a & als & art & val & mid & Parent & Alloc & Returns & -> & Operand).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _(Qaq8.YKI _ _ _ _ _ _ Begin Parent))))as Cs.
pose proof Alloc as(_ & _ & _ & Time).
assert(Lt:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydi s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qbjy.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(YdK(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
set(bound:=set_var key(ValWord hp)(set_locals(locals s)mid))in *.
destruct(Ydi bound _ args pc ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qbjy.account_decl eq_refl Operand)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (key,ValWord hp))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[injection Ev as <-|contradiction].
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & Byte2 & _).
apply(YdRD s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yo in H;change(Yo s hp)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Layout as(_ & _ & _ & _ & HashRoom & _).
assert(Small:forall ptr,FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr) ->w2n ptr+32<=w2n cache).
{ intros ptr V;rewrite Hash in V;pose proof(HashRoom ptr V);lia. }
assert(Width:w2n Yy+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ye1I(set_locals ls(dec_clock bound))t top ret C Dst ltac:(lia)
ltac:(intros ptr V;pose proof(Small ptr V);pose proof(w2n_lt cache);lia)Run)as(buf & Buf & Globals & Words).
split.
- exists(Yaa top(n2w 128));split.
+ unfold Yo;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yaa top(n2w 128))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+ split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(first[left;lia|right;pose proof(Small buf Buf);lia]).
exact(f_equal(fun m=>m w)Mem).
Qed.
End QcEs.

Module Qcrx.
Import Base Classical.
Import words.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QdP QT QU Qdy QaV QlG Qatr QnG Qcr Qdl Qaz2 QQ QeV Qbc Qab Qd7 Qao QJ QaS QbNy QapX QN Qa3 QpD Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Local Lemma YkHr args:
In args(allcalls(strlit "memcpy")replay_body) ->
exists src len,args=[Var Local(strlit "enc");src;len].
Proof.
assert(Calls:allcalls(strlit "memcpy")replay_body=
[[Var Local(strlit "enc");Op asm.Add[Var Local(strlit "vbuf");Const(n2w 40)];Var Local(strlit "w")]])
by(vm_compute;reflexivity).
rewrite Calls;intros[<-|[]];do 2 eexists;reflexivity.
Qed.

Theorem YkHq {F}(en s t:state 64 F)ws hi p args body ls rt r:
mapped en ->YaG(w2n ws)(globals en) ->
lreach replay_body en p s ->YJ p(strlit "memcpy")args ->
entry_call s(strlit "memcpy")args body ls rt ->
Ypl en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
Ypl en ws hi t.
Proof.
intros Map Alloc At Here Enter(Heap & Keep)Run Flow.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as SiteMap.
destruct(YcG s t(strlit "memcpy")args body ls rt r
(proj1 SiteMap)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
destruct(YkHr args(Yfo _ _ _ _ _ _ At Here))as(src & len & ->).
assert(Mark:Yb8V p=true).
{ unfold Yb8V,invokes_name;destruct p;cbn[YJ]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(YkHp en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
destruct(Ydi s(strlit "memcpy")[Var Local(strlit "enc");src;len]
body ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "enc"))(proj1 SiteMap)Enter YaCq eq_refl eq_refl)
as(dst & -> & Addr & Destination).
change(eval s(Var Local(strlit "enc"))=Some(ValWord base))in Buffer.
rewrite Buffer in Addr;injection Addr as <-.
destruct(Ydi s(strlit "memcpy")[Var Local(strlit "enc");src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len(proj1 SiteMap)Enter YaCq eq_refl eq_refl)
as(count & _ & _ & Length).
set(z:=set_locals ls(dec_clock s))in *.
change(mapped z)in SiteMap.
assert(Frontier:YUm base+32<dimword 64).
{ unfold YUm;pose proof(w2n_lt Yy).
assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Limit:w2n Yy+32<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(Ybpv z t base count ret SiteMap Destination Length ltac:(lia)Run)as Fits.
assert(Length':Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Length).
pose proof(YVH z t base(w2n count)ret Destination Length' ltac:(lia)ltac:(lia)Run)as Outside.
pose proof(YMn z t _(proj1 SiteMap)Run)as Globals.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qcrx.

Module QcWm.
Import QpD Qdl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQp QaLH QcEs Q93 Qd9 Qbjy Qatr QnG Qcrx Qdy Qbc QaV.
Local Definition invoke(f:funname)(p:prog 64):=match p with Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Local Definition allocate(p:prog 64):=match p with DecCall _ _ _[Const n]_=>bool_decide(n=n2w 40)|_=>false end.
Local Example copy_shape:
inside_mark allocate(invoke(strlit "memcpy"))YoY=true /\
List.filter allocate(subs YoY)=[ProofBatch0064.QaLH.alloc_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Ykg3 {F}(en caller:state 64 F)site xs:
lreach YoY en site caller ->YJ site(strlit "memcpy")xs ->
exists s a als art val mid,lreach YoY en ProofBatch0064.QaLH.alloc_site s /\
QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art /\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),mid) /\
caller=set_var(strlit "enc")val(set_locals(locals s)mid) /\xs=ProofBatch0064.QaLH.copy_args.
Proof.
intros Path Here.
assert(Mark:invoke(strlit "memcpy")site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(YZI _ _ _ en caller site(proj1 copy_shape)Path Mark)as(q & s & M & Parent & Tail).
assert(In:List.In q(List.filter allocate(subs YoY)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Parent)|exact M]).
rewrite(proj2 copy_shape)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Tail)as[(-> & _)|(k & v & Edge & Route)];[discriminate(proj1 Here)|].
inversion Edge;subst;destruct(lreach_seq _ _ _ _ _ Route)as[(-> & _)|[At|(w & _ & At)]];[contradiction| |].
- destruct(YGB _ _ _ _ _ _ At)as(-> & ->);destruct Here as[_ ->];do 6 eexists;repeat split;eassumption.
- pose proof(lreach_plain _ _ _ _ _ _ At)as ->;discriminate(proj1 Here).
Qed.
Theorem Yj48 {F}(u caller t:state 64 F)cache roots protect p args pc ls rt ret:
mapped u ->w2n cache<=w2n roots ->lreach YoY u p caller ->YJ p(strlit "memcpy")args ->
QJ.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YoY u q prior ->clock t<clock prior ->YyT cache roots protect prior) ->
YyT cache roots protect t.
Proof.
intros M Order At Here Enter Run History.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mc.
destruct(Ykg3 u caller p args At Here)as(s & a & als & art & val & mid & Parent & Alloc & Returns & -> & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Parent))as Ms.
pose proof Alloc as(_ & _ & _ & Time).
assert(Lt:clock t<clock s)by(pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in *;lia).
pose proof(History _ s Parent Lt)as Own.
destruct(Ydi s _ _ a als art _ _ _ 0%nat _ _(proj1 Ms)Alloc ProofBatch0064.Qbjy.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 40))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(YdK(set_locals als(dec_clock s))mid _ val(proj1 Ms)Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
set(bound:=set_var(strlit "enc")(ValWord hp)(set_locals(locals s)mid))in *.
destruct(Ydi bound _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YaCq eq_refl eq_refl)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (strlit "enc",ValWord hp))(strlit "enc")=Some(ValWord dst))in Ev;rewrite FLOOKUP_UPDATE in Ev;cbn in Ev;injection Ev as <-.
destruct(Ydi bound _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YaCq eq_refl eq_refl)
as(count & _ & _ & Len).
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & Byte2 & _).
apply(YdRD s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yo in H;change(Yo s hp)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
set(z:=set_locals ls(dec_clock bound))in *.
assert(Frontier:YUm top+32<dimword 64).
{ unfold YUm;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yy+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(Ybpv z t top count ret Mc Dst Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YVH z t top(w2n count)ret Dst Length ltac:(lia)ltac:(lia)Run)as Words.
pose proof(YMn z t _(proj1 Mc)Run)as Globals.
split.
- exists(Yaa top(n2w 40));split.
+ unfold Yo;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yaa top(n2w 40))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+ split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(left;lia);exact(f_equal(fun m=>m w)Mem).
Qed.
End QcWm.

Module QcEt.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQp Qby2 Qb2o QtX Qdj Qs1 QbK QbG Qai Qan.
Import QcEs QcWm Qa9q Qby1 Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YbN5 f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["u256_to_be_min";"rlp_encode_bytes";"mpt_set";"mpt_root"]).
Local Lemma YkGx f:YbN1 f=true ->YcyT f=true \/f=strlit "mpt_from_witness" \/f=strlit "encode_account" \/f=strlit "memcpy" \/YbN5 f=true.
Proof.
intros Check;pose proof Check as Family;unfold YbN1 in Family;apply Bool.andb_true_iff in Family as[Family _].
unfold YaY8 in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f.
cbn[List.map]in In;repeat(destruct In as[<-|In];[vm_compute in Check |- *;intuition discriminate|]);contradiction.
Qed.
Theorem YgST {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yp1 start en ws lo hi ->hi<=w2n cache ->
lreach replay en YoY u ->w2n cache+88<=w2n roots ->
forall p f args,YbN5 f=false ->YbN1 f=true ->YJ p f args ->
Yb0T YoY u(YyT cache roots(YEI cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Begin)))as Mu.
intros p f args Other Family Here;destruct(YkGx f Family)as[Reader|[Constructor|[Encode|[MemCopy|Writer]]]].
5:congruence.
4:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(Yj48 u s t cache roots(YEI cache)p args pc ls rt ret Mu ltac:(lia)Site Here Enter Run History). }
3:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(Yj41 start en u s t cache roots(YEI cache)ws lo hi p args pc ls rt ret M En Layout Early ltac:(lia)Begin Site Here Enter Run History). }
2:{ subst f;intros s pc ls rt ret t Site Own Enter Run _.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _(Qaq8.YKI _ _ _ _ _ _ Begin Site)))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qa9q.Yb7N start s p args 0 M B P S Actual(N.le_0_l _)Here)as(hp & fp & sp & Ptr & Ord).
destruct Enter as(vs & _ & Lookup & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qa9q.witness_constructor_decl)Lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YdRD s t cache roots(YEI cache)ltac:(lia)Own D Byte).
intros top Hp Cap Bound;unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
destruct(Yc6D(set_locals ls(dec_clock s))t hp fp sp ret Ms Ptr Ord Run)as(Ht & Words).
split;[exact Ht|intros a Lo Hi;apply Words;[|exact Hi]].
destruct Layout as(Floor & _);change(w2n YF)with 2701132496 in Floor;lia. }
intros s pc ls rt ret t Site Own Enter Run _.
destruct Layout as(Floor & _ & _ & Nib & _).
apply(YkHF start s t cache roots(YEI cache)p f args pc ls rt ret M B Constants P S ltac:(lia)
ltac:(intros ptr Found;pose proof(Nib ptr Found);lia)ltac:(lia)Reader
(Yn _ _ _ _ _ _ En(Yac _ _ _ _(Qaq8.YKI _ _ _ _ _ _ Begin Site)))Here Own Enter Run).
Qed.

Theorem YkHP {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yp1 start en ws lo hi ->hi<=w2n cache ->
lreach replay en YoY u ->w2n cache+88<=w2n roots ->
(forall p f args,YbN5 f=true ->YJ p f args ->
Yb0T YoY u(YyT cache roots(YEI cache))p f args) ->
forall p f args,YbN1 f=true ->YJ p f args ->
Yb0T YoY u(YyT cache roots(YEI cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order Writers p f args Family Here.
destruct(YbN5 f)eqn:Kind;[exact(Writers p f args Kind Here)|exact(YgST start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order p f args Kind Family Here)].
Qed.

Theorem YjdR {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->
YaM en cache row ->Yas row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
Yaj en bs 72(Yv row) ->Yp1 start en ws lo hi ->hi<=w2n cache ->
YbN7 en cache ->
(forall u roots p f args,lreach replay en YoY u ->Ya u(strlit "new_roots")roots ->
YbN5 f=true ->YJ p f args ->
Yb0T YoY u(YyT cache roots(YEI cache))p f args) ->
q<>replay ->q<>YDN ->lreach replay en q caller ->
exists roots,Ya caller(strlit "cache")cache /\Ya caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\YyT cache roots(YEI cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Writers D1 D2 At.
destruct(YeAV en caller cache row bs q(path_mapped _ _ _ _ M En)H Al Lim Row Size Bs Slot D1 D2 At)
as(copied & u & roots & Copy & Root & C & R & Order & Mu & Init & Tail).
pose proof(Qaq8.YKI _ _ _ _ _ _ Copy Root)as Begin.
exists roots;split;[exact(YcyN copied caller cache _ C(Qaq8.YKI _ _ _ _ _ _ Root Tail))|split;[exact(YbOQ u caller roots _ R Tail)|split;[exact Order|]]].
eapply(YkHE start en copied u cache roots(YEI cache)M B En Copy Root C R ltac:(lia)Init Items);[|exact Tail].
exact(YkHP start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order
(fun p f args Mark Here=>Writers u roots p f args Begin R Mark Here)).
Qed.
End QcEt.

Module Qb88.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QbNy Qaz2 QapX Qa3 QdP QtR Q2I QMr Qbc Qdy Qao QJ Qaf Qab Qad Qae QaS QQ QT QN QU QbD QZ QGY.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Local Definition YcE3 off:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w off)].

Local Lemma Yfhk {F}(s:state 64 F)base off:
Ya s(strlit "vbuf")base ->
eval s(YcE3 off)=Some(ValWord(base+n2w off)%w).
Proof.
intro Buffer;cbn[YcE3 eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Definition Yd34:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w 8);Const(n2w 32)].

Local Lemma YhmM {F}(s:state 64 F)base:
Ya s(strlit "vbuf")base ->
eval s Yd34=Some(ValWord(base+n2w 40)%w).
Proof.
intro Buffer;cbn[Yd34 eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord(base+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.

Local Example replay_value_destinations:
(forall args,In args(allcalls(strlit "u256_to_be_min")replay_body) ->
exists v,args=[v;YcE3 8]) /\
(forall args,In args(allcalls(strlit "rlp_encode_bytes")replay_body) ->
exists n,args=[Yd34;YcE3 8;n]).
Proof.
assert(Scalar:allcalls(strlit "u256_to_be_min")replay_body=[[Var Local(strlit "v");YcE3 8]])by(vm_compute;reflexivity).
assert(String:allcalls(strlit "rlp_encode_bytes")replay_body=[[Yd34;YcE3 8;Var Local(strlit "n")]])by(vm_compute;reflexivity).
split;intros args Present.
- rewrite Scalar in Present;destruct Present as[<-|[]];eexists;reflexivity.
- rewrite String in Present;destruct Present as[<-|[]];eexists;reflexivity.
Qed.

Theorem YkHU {F}(en s t:state 64 F)ws hi p args body ls sh ret:
mapped en ->YaG(w2n ws)(globals en) ->
lreach replay_body en p s ->YJ p(strlit "u256_to_be_min")args ->
entry_call s(strlit "u256_to_be_min")args body ls sh ->
Ypl en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
Ypl en ws hi t.
Proof.
intros Map Alloc At Here(values & Values & Lookup & _) (Heap & Keep)Run.
pose proof(YN _ _(proj1 Map)_ _(Yac _ _ _ _ At))as Code.
destruct(proj1 replay_value_destinations args(Yfo _ _ _ _ _ _ At Here))as(value & ->).
assert(Mark:YaQ7 p=true).
{ unfold YaQ7;destruct p;cbn[YJ]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(YgTa en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
cbn[OPT_MMAP]in Values;rewrite(Yfhk s base 8 Buffer)in Values.
destruct(eval s value)as[val|]in Values;[injection Values as <-|discriminate Values].
assert(Decl:FLOOKUP Yi(strlit "u256_to_be_min")=
Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],
(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
set(dst:=(base+n2w 8)%w)in *.
assert(Destination:Ya(set_locals
(FEMPTY |+ (strlit "a",val) |+ (strlit "out",ValWord dst))(dec_clock s))(strlit "out")dst).
{ unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fit:w2n dst=w2n base+8).
{ unfold dst;apply Yq;pose proof(w2n_lt Yy);lia. }
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in * end.
destruct(YbPi entry t dst ret Code Destination
ltac:(pose proof(w2n_lt Yy);lia)Run)as(length & Word & Bnd & Globals & Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.

Theorem YkHQ {F}(en s t:state 64 F)ws hi p args body ls sh ret:
mapped en ->YaG(w2n ws)(globals en) ->
lreach replay_body en p s ->YJ p(strlit "rlp_encode_bytes")args ->
entry_call s(strlit "rlp_encode_bytes")args body ls sh ->
Ypl en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
Ypl en ws hi t.
Proof.
intros Map Alloc At Here(values & Values & Lookup & _) (Heap & Keep)Run.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as M.
destruct(proj2 replay_value_destinations args(Yfo _ _ _ _ _ _ At Here))as(n & ->).
assert(Mark:YaQ7 p=true).
{ unfold YaQ7;destruct p;cbn[YJ]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(YgTa en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
cbn[OPT_MMAP]in Values;rewrite(YhmM s base Buffer),(Yfhk s base 8 Buffer)in Values.
destruct(eval s n)as[val|]in Values;[injection Values as <-|discriminate Values].
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_bytes")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_ && _)%bool eqn:Shape in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Tests);apply bool_decide_spec in Tests;cbn[List.map]in Tests.
destruct(Ya8d _ _ _ _ Tests)as(a & as0 & Eq & _ & Tail);injection Eq as <- <-.
destruct(Ya8d _ _ _ _ Tail)as(b & bs0 & Eq' & _ & Rest);injection Eq' as <- <-.
destruct(Ya8d _ _ _ _ Rest)as(c & cs0 & Eq'' & LengthShape & _);injection Eq'' as <- <-.
cbn[snd]in LengthShape;destruct(Ye4 val(eq_sym LengthShape))as(length & ->).
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in * end.
set(dst:=(base+n2w 40)%w)in *.
assert(Destination:Ya entry(strlit "dst")dst).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Length:Ya entry(strlit "n")length).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Fit:w2n dst=w2n base+40).
{ unfold dst;apply Yq;pose proof(w2n_lt Yy);lia. }
assert(Room:w2n Yy+128<dimword 64)by(vm_compute;reflexivity).
destruct(YbWu entry t dst length ret M Destination Length ltac:(lia)Run)
as(bytes & Positive & Width & Value & Globals & Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qb88.

Module QbW6.
Import QdP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb88 QbNy QcEe QtR Q2I QZ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ybln f:=bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes").
Local Example Yg05:FLOOKUP Yi(strlit "u256_to_be_min")=Some(
[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example Yd0r:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some(
[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdZt {F}(en s t:state 64 F)base p f args pc ls rt ret:
mapped en ->lreach replay en p s ->Ybln f=true ->YJ p f args ->
Ya s(strlit "vbuf")base ->w2n base+96<=w2n Yy ->
QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M At Writer Here Buf Room Enter Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Ms.
assert(Width:w2n Yy+168<dimword 64)by(vm_compute;reflexivity).
unfold Ybln in Writer;apply orb_true_iff in Writer as[N|N];apply bool_decide_spec in N;subst f.
- destruct(proj1 Qb88.replay_value_destinations args(Yfo _ _ _ _ _ _ At Here))as(value & ->).
destruct(Ydi s _ _ pc ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter Yg05 eq_refl eq_refl)as(dst & -> & E & D).
rewrite(Qb88.Yfhk s base 8 Buf)in E;injection E as <-.
pose proof(Yq base 8 ltac:(lia))as Fit.
destruct(YbPi(set_locals ls(dec_clock s))t _ ret(proj1 Ms)D ltac:(lia)Run)
as(n & Val & Range & Globals & Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
- destruct(proj2 Qb88.replay_value_destinations args(Yfo _ _ _ _ _ _ At Here))as(n & ->).
destruct(Ydi s _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter Yd0r eq_refl eq_refl)as(dst & -> & E & D).
rewrite(Qb88.YhmM s base Buf)in E;injection E as <-.
destruct(Ydi s _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter Yd0r eq_refl eq_refl)as(count & _ & _ & Len).
pose proof(Yq base 40 ltac:(lia))as Fit.
destruct(YbWu(set_locals ls(dec_clock s))t _ count ret Ms D Len ltac:(lia)Run)
as(bytes & Pos & End & Val & Globals & Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
Qed.
End QbW6.

Module Qbrb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQp Qbo6.
 
Definition Ye0G {F} primary secondary(protect:word 64->Prop)fence(s:state 64 F):Prop:=
exists r peer,Yv r=primary /\Yv peer=secondary /\Yas r=20 /\Yas peer=20 /\
YaM s fence r /\YaM s fence peer /\Yat(YV peer)r /\
forall a,protect a ->YaKM fence r a /\YaKM fence peer a.
Definition YE9 {F} primary secondary protect fence(s:state 64 F):=
YaG(w2n fence)(globals s) /\Ye0G primary secondary protect fence s.
Lemma YcgP {F} primary secondary protect fence(s:state 64 F):
Yo s fence ->YyT primary secondary protect s ->YE9 primary secondary protect fence s.
Proof.
intros Hp(hp & a & b & H & L & Rest);unfold Yo in Hp,H;rewrite Hp in H;injection H as <-.
split;[exists fence;exact(conj Hp(conj(N.le_refl _)L))|exists a,b;exact Rest].
Qed.
Lemma YcJG {F} primary secondary protect fence(s:state 64 F):
YE9 primary secondary protect fence s ->YyT primary secondary protect s.
Proof.
intros((top & H & Grow & Limit) & a & b & A & B & X & Y & R & Q & Apart & P).
exists top,a,b;split;[exact H|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[exact(Ya2H _ fence top _ R Grow)|split;[exact(Ya2H _ fence top _ Q Grow)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply Yc82;eassumption.
Qed.
Lemma YgUe {F} primary secondary protect fence(s t:state 64 F):
Ye0G primary secondary protect fence s ->memaddrs t=memaddrs s ->be t=be s ->
(forall r,YaM s fence r ->(Yv r=primary \/Yv r=secondary) ->
forall b n a,YV r b n ->YA b n a ->memory t a=memory s a) ->
Ye0G primary secondary protect fence t.
Proof.
intros(a & b & A & B & X & Y & R & Q & Apart & P)D Byte Frame.
exists a,b;split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(Yed s t fence a R D Byte(Frame a R(or_introl A))).
- exact(Yed s t fence b Q D Byte(Frame b Q(or_intror B))).
Qed.
Lemma Ya2x {F} primary secondary protect fence(s t:state 64 F):
YE9 primary secondary protect fence s ->YaG(w2n fence)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
YE9 primary secondary protect fence t.
Proof.
intros(_ & R)H D B Keep;split;[exact H|apply(YgUe _ _ _ _ s t R D B)].
intros row Rdy Eq base size addr Seg Cell;apply Keep;exact(proj2(YaoK s fence row base size addr(proj1 Rdy)Seg Cell)).
Qed.
Lemma YcJF {F} primary secondary protect fence(s t:state 64 F):
Yl t=Yl s ->YE9 primary secondary protect fence s ->YE9 primary secondary protect fence t.
Proof.
intros E Own;apply(Ya2x _ _ _ _ s t Own).
- rewrite(f_equal(@globals 64 F)E : globals t=globals s);exact(proj1 Own).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qbrb.

Module QcWn.
Import Qa3 Qae QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax Qct Qcu Qlb QbO QfC Qf1 Qao QaS QJ Qaf QN QT Qdy.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Parameters.
Import Qawn QaIk Qcrx Qaz2 QbNy QdP Qcr QpD Qatr Qdl QlG Qab QnG QQ.
Local Abbreviation replay_body:=YsN.

Local Example pass_heap_checks:
YjK[]replay_body=true /\YhO replay_body=true /\
excludes_site YlV Yl9 replay_body=true /\
List.forallb(YaE YaY9 writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YlmX {F}(en s:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
reached replay_body en p s ->YaY9 p=true ->
YaG floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct pass_heap_checks as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached replay_body en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(Ym0 replay_body en floor Code NoReset YaY9
Table Marks Pure Alloc p s Site Observer).
Qed.

Theorem YhbB {F}(en caller t:state 64 F)(fence:word 64)p args pc ls rt ret:
mapped en ->YaG(w2n fence)(globals en) ->lreach YsN en p caller ->
YJ p(strlit "memcpy")args ->QJ.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
globals t=globals caller /\forall a,w2n a+8<=w2n fence ->memory t a=memory caller a.
Proof.
intros M H At Here Enter Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mc.
assert(Mark:Yb8V p=true)by(unfold Yb8V,invokes_name;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Placed:YMy caller(strlit "enc")40(w2n fence)).
{ apply(Ycrb YsN en(strlit "enc")40(w2n fence)Yb8V p caller(proj1 M)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity));[|exact At|exact Mark].
intros q s Site;destruct q;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(YlmX en s(w2n fence)_(proj1 M)H(Yac _ _ _ _ Site)_);vm_compute;reflexivity. }
destruct Placed as(base & Buf & Low & Extent).
assert(Args:List.nth_error args 0=Some(Var Local(strlit "enc"))).
{ pose proof(Yfo _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")YsN)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]];reflexivity. }
destruct(Ydi caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YaCq eq_refl Args)as(dst & -> & E & D).
change(Ya caller(strlit "enc")dst)in E;unfold Ya in E,Buf;rewrite Buf in E;injection E as <-.
pose proof(Yfo _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")YsN)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]].
destruct(Ydi caller _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YaCq eq_refl eq_refl)as(count & _ & _ & Len).
set(z:=set_locals ls(dec_clock caller))in *.
assert(Frontier:YUm base+32<dimword 64).
{ unfold YUm;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yy+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(Ybpv z t base count ret Mc D Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YVH z t base(w2n count)ret D Length ltac:(lia)ltac:(lia)Run)as Words.
split;[exact(YMn z t _(proj1 Mc)Run)|intros a Bound;apply Words;left;lia].
Qed.
End QcWn.

Module Qcry.
Import QdP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbW6 Qawn Qbrb QcWn.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YcCF f:=Yad7 f||Ybln f||bool_decide(f=strlit "alloc")||
bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "mpt_set").
Local Example checked_storage_calls:normal_region_check(YaPH YcCF)YcCF YsN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlnH {F}(en u:state 64 F)cache roots protect buf:
mapped en ->lreach replay en YsN u ->Ya u(strlit "vbuf")buf ->w2n buf+96<=w2n Yy ->
YE9 cache roots protect buf u ->
(forall p args,YJ p(strlit "mpt_set")args ->Yb9q YsN u
(YE9 cache roots protect buf)p(strlit "mpt_set")args) ->
forall q caller,lreach YsN u q caller ->YE9 cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Loop))as Mu.
apply(Yh0p YsN u _ YcCF checked_storage_calls);[exact(YcJF _ _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Run.
pose proof(Qaq8.YKI _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
destruct(Yad7 f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup;apply(YcJF _ _ _ _ s t);
[exact(ProofBatch0063.Qasv.Yate f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(Ybln f)eqn:Encoder.
{ assert(HereBuf:Ya s(strlit "vbuf")buf).
{ unfold Ya;rewrite(YiQ(strlit "vbuf")YsN u p s(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))At);exact Buf. }
destruct(YdZt en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G & Old).
apply(Ya2x _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold YcCF in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp & H & Bound & Lim).
destruct(Yb9p s t(strlit "alloc")vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)
as((top & Ptr & Grow & Limit) & Words).
apply(Ya2x _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(YhbB u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G & Old).
apply(Ya2x _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run).
Qed.
End Qcry.

Module QcWo.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbW6 Qawn QaZS Q93 Qd9 QbNy.
Local Definition YdkM(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example YbDg:inside_mark YdkM YaQ7 YoY=true /\
List.filter YdkM(subs YoY)=[YdaV] /\
List.filter YaQ7(subs ProofBatch0064.QaZS.Ycfb)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhbI {F}(en caller:state 64 F)p:
lreach YoY en p caller ->YaQ7 p=true ->
exists s a als art val t,lreach YoY en YdaV s /\QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a als art /\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) /\
let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals s)t))in
lreach YoY en YsN loop_start /\lreach YsN loop_start p caller.
Proof.
intros Site Target.
destruct(YZI YdkM YaQ7 YoY en caller p(proj1 YbDg)Site Target)
as(q & s & Mark & At & Path).
assert(Seen:List.In q(List.filter YdkM(subs YoY)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 YbDg))in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q & v & Edge & From)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Pass;inversion Edge;subst.
do 6 eexists;split;[exact At|split;[eassumption|split;[eassumption|]]].
destruct(lreach_first _ _ _ _ From)as[(-> & _)|(q & st & E & Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass E)as Pair;inversion E;subst.
match goal with Eq:eval _(Const _) = Some _ |- _=>cbn[eval]in Eq;injection Eq as <- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(v & Done & Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter YaQ7(subs ProofBatch0064.QaZS.Ycfb)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 YbDg))in Absent;contradiction.
Qed.
End QcWo.

Module QcEu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbW6 Qbrb Qcry Qawn QaZS QcWo Qbjy QaN QbNy Qdy QdP.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Yj5s {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en YoY u ->lreach YoY u p caller ->
Ybln f=true ->YJ p f args ->QJ.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YoY u q prior ->clock t<clock prior ->YyT cache roots protect prior) ->
(forall fence q args,YJ q(strlit "mpt_set")args ->
Yb9q YoY u(YE9 cache roots protect fence)q(strlit "mpt_set")args) ->
YyT cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(Qaq8.YKI _ _ _ _ _ _ Begin At)as Route.
assert(Mark:YaQ7 p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Encoder. }
destruct(YhbI u caller p At Mark)as(s & a & als & art & val & mid & Parent & Alloc & Returns & Visit & Tail).
pose proof(YN _ _(proj1 M)_ _(Yac _ _ _ _(Qaq8.YKI _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_ & _ & _ & Nz).
assert(Lt:clock t<clock s).
{ pose proof(YaH _ _ _ _(Yac _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydi s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qbjy.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(YdK(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
change(Yo s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in *.
pose proof(YcgP cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old & H & _ & Lim);unfold Yo in Ptr;rewrite Ptr in H;injection H as <-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:YaG(w2n hp)(globals beg)).
{ exists(Yaa hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
assert(Init:YE9 cache roots protect hp beg)
by(exact(Ya2x _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:Ya beg(strlit "vbuf")hp)by(unfold beg,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:YE9 cache roots protect hp caller).
{ eapply(YlnH en beg cache roots protect hp M(Qaq8.YKI _ _ _ _ _ _ Begin Visit)Buf ltac:(lia)Init);[|exact Tail].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec;exact(Trie hp q as0 Call st b ls0 rt0 r z(Qaq8.YKI _ _ _ _ _ _ Visit Path)Current In Exec). }
assert(Local:Ya caller(strlit "vbuf")hp)by(unfold Ya;rewrite(YiQ(strlit "vbuf")YsN beg p caller(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))Tail);exact Buf).
destruct(YdZt en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia)Enter Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & B2 & _).
apply(YcJG _ _ _ hp).
apply(Ya2x _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End QcEu.

Module Qb2r.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQp Qby2 Qb2o QtX Qdj Qs1 QbK QbG Qai Qan.
Import QcEs QcWm Qa9q Qby1 Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcEt QcEu Qbrb QbW6.
Theorem YhP6 {F}(en:state 64 F)cache:
mapped en ->
(forall u roots p f args,lreach replay en YoY u ->Ya u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->YJ p f args ->forall fence,
Yb9q YoY u(YE9 cache roots(YEI cache)fence)p f args) ->
forall u roots p f args,lreach replay en YoY u ->Ya u(strlit "new_roots")roots ->
YbN5 f=true ->YJ p f args ->
Yb0T YoY u(YyT cache roots(YEI cache))p f args.
Proof.
intros M Trie.
intros u roots p f args Begin R Family Here s pc ls rt ret t At Own Enter Run History.
assert(Cases:Ybln f=true \/ f=strlit "mpt_set" \/ f=strlit "mpt_root").
{ unfold YbN5 in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
repeat(destruct In as[<-|In];[vm_compute;tauto|]);contradiction. }
destruct Cases as[Encoder|Writer].
- apply(Yj5s en u s t cache roots(YEI cache)p f args pc ls rt ret M
Begin At Encoder Here Enter Run History).
intros fence site operands Call;exact(Trie u roots site _ operands Begin R(or_introl eq_refl)Call fence).
- pose proof Own as(hp & a & b & Ptr & Rest).
apply(YcJG _ _ _ hp).
exact(Trie u roots p f args Begin R Writer Here hp s pc ls rt ret t At(YcgP _ _ _ hp s Ptr Own)Enter Run).
Qed.

Theorem YgSW {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->
YaM en cache row ->Yas row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
Yaj en bs 72(Yv row) ->Yp1 start en ws lo hi ->hi<=w2n cache ->
YbN7 en cache ->
(forall u roots p f args,lreach replay en YoY u ->Ya u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->YJ p f args ->forall fence,
Yb9q YoY u(YE9 cache roots(YEI cache)fence)p f args) ->
q<>replay ->q<>YDN ->lreach replay en q caller ->
exists roots,Ya caller(strlit "cache")cache /\Ya caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\YyT cache roots(YEI cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Trie.
apply(YjdR start en caller cache row bs ws lo hi q M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items).
exact(YhP6 en cache(path_mapped _ _ _ _ M En)Trie).
Qed.
End Qb2r.

Module Qb2s.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QQ Qab QeV Qai Qd7 Qao QJ QaS Qis QtX Qb87 QaBy Qa9q Qcrx Qasv QapX QcEl Qb88 Qb2o QbG QN Qa3 QG.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition Yc5w(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_set";"mpt_set";"mpt_root"]).

Definition Yc5v {F}(en:state 64 F)ws hi:Prop:=
forall p f args,Yc5w f=true ->YJ p f args ->
Yha replay_body en(Ypl en ws hi)p f args.

Local Lemma YkHN f:
YaY8 f=true ->
Yad7 f=true \/ YaY7 f=true \/
f=strlit "mpt_from_witness" \/ f=strlit "u256_to_be_min" \/
f=strlit "rlp_encode_bytes" \/ f=strlit "memcpy" \/ f=strlit "encode_account" \/ YcyT f=true \/ Yc5w f=true.
Proof.
unfold YaY8;intro Family.
apply existsb_exists in Family as(name & Seen & Equal);apply bool_decide_spec in Equal;subst f.
cbn[List.map]in Seen.
repeat(destruct Seen as[<-|Seen];[vm_compute;tauto|]);contradiction.
Qed.

Local Example replay_registry_encoders_quiet:
Yeu(strlit "u256_to_be_min")=true /\Yeu(strlit "rlp_encode_bytes")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YgSO {F}(start en fin:state 64 F)ws lo hi upper lower outcome p f args:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
Yp1 start en ws lo hi ->hi<=w2n upper ->
YaG(w2n upper)(globals en) ->
optional_account_frame replay_body en(Ypl en upper hi) ->
YaY8 f=true ->YJ p f args ->
(Yc5w f=true ->Yha replay_body en(Ypl en upper hi)p f args) ->
Yha replay_body en(Ypl en upper hi)p f args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Optional Family Here Writers.
pose proof(path_mapped _ _ _ _ Map Scope)as EntryMap.
destruct(YkHN f Family)as[Reader|[Allocator|[Constructor|[Scalar|[Rlp|[Copy|[Account|[WitnessReader|Writer]]]]]]]].
- apply YsG;exact(YkHJ en upper hi p f args(proj1 EntryMap)Reader).
- apply YsG;exact(YgSC en upper hi p f args EntryMap Allocator).
- subst f;apply YsG.
exact(YkHm start en fin upper hi lower outcome p args
Map Base Standalone Saved Scope Whole Low Hi Here).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcG s t(strlit "u256_to_be_min")args body ls rt r
(YcV _ _ _ _(proj1 EntryMap)At)(proj1 replay_registry_encoders_quiet)Enter Run Flow)as(ret & ->).
exact(YkHU en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcG s t(strlit "rlp_encode_bytes")args body ls rt r
(YcV _ _ _ _(proj1 EntryMap)At)(proj2 replay_registry_encoders_quiet)Enter Run Flow)as(ret & ->).
exact(YkHQ en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(YkHq en s t upper hi p args body ls rt r
EntryMap Alloc At Here Enter Own Run Flow).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(YkHe start en s t ws lo hi upper p args body ls rt r
Map Scope Layout Ceiling Alloc At Here Enter Own Run Flow).
- exact(YkH9 en upper hi p f args(proj1 EntryMap)WitnessReader Here Optional).
- exact(Writers Writer).
Qed.
Theorem YkHx {F}(start en fin:state 64 F)ws lo hi upper lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
Yp1 start en ws lo hi ->hi<=w2n upper ->
YaG(w2n upper)(globals en) ->
optional_account_frame replay_body en(Ypl en upper hi) ->
Yc5v en upper hi ->
YbOc en upper hi.
Proof.
intros M B P S At Run Low Hi Layout Ceiling Alloc Opt Writers p f args Family Here.
exact(YgSO start en fin ws lo hi upper lower outcome p f args M B P S At Run Low Hi Layout Ceiling Alloc Opt Family Here
(fun Writer=>Writers p f args Writer Here)).
Qed.

Theorem YkHO {F}(start en fin:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
Yp1 start en ws lo hi ->hi<=w2n ws ->
YaG(w2n ws)(globals en) ->
optional_account_frame replay_body en(Ypl en ws hi) ->
Yc5v en ws hi ->
YbOc en ws hi.
Proof. exact(YkHx start en fin ws lo hi ws lower outcome). Qed.
End Qb2s.

Module Qchh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QvL QJ6 QaB QT QU Qc5 QgM Qan Qs1 QbK Qdj QQ Qcs Qab Qai QaC Qaf Qao QJ Qag QaS QtX Qaff QaBy QcEl QcWj Qb2s QapX QbG Qaa QN Qa3 QG QbaI Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yh guestFn_ws_account_leaf).
Import Qb2n.
Theorem YkHC {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->
Yp1 start en ws lo hi ->hi<=w2n ws ->
YaG(w2n ws)(globals en) ->
optional_account_frame replay_body en(Ypl en ws hi).
Proof.
intros M B Constants P S At Run Low(Sponge & _ & _ & Nibble & _)Hi Alloc.
exact(YcAG false start en final ws hi lower outcome M B Constants P S At Run Low Sponge Nibble Hi Alloc).
Qed.

Theorem YgS2 {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->88<=hi ->
Yp1 start en ws lo hi ->hi<=w2n ws ->
YaG(w2n ws)(globals en) ->
Yc5v en ws hi ->YbOc en ws hi.
Proof.
intros Map Base Constants Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Writers.
exact(YkHO start en final ws lo hi lower outcome
Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc
(YkHC start en final ws lo hi lower outcome
Map Base Constants Standalone Saved Scope Whole Low Layout Ceiling Alloc)Writers).
Qed.
End Qchh.

Module QbNz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QJE QQ Qab Qai Qag Qaf Qao QJ Qd1 Qis QtX Qa9q QcWf QapX QbG QN QYD Qa3 QG Qad Qae QbhN.

Open Scope N_scope.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Opaque evaluate Yi.

Import Qb2m QcWg QbfO QapC Qan.

Import panProps.
Import SourceSemantics.
Import Qbem Qchh Qb2s Qs1 QbK Qaj Qau QdC QcB QaS.

Definition YgSK {F}(start:state 64 F):Prop:=
forall en,reached QG.entry_call start replay_body en ->
exists ws hp lo hi,
w2n YF<=lo /\w2n YF+16<=hi /\
Yo en hp /\w2n hp<=w2n Yy /\w2n ws+8<=w2n hp /\hi<=w2n ws /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\
Yp1 start en ws lo hi /\Yc5v en ws hi.

Theorem YgS4 {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
YgSK start ->YbOb start.
Proof.
intros M B Constants Pr Sv Registry.
intros en At;destruct(Registry en At)as(ws & hp & lo & hi & Floor & Room & Heap & Limit & Fit & Hi & Ws & Layout & Frames).
exists ws,hp,lo,hi;split;[exact Floor|split;[lia|split;[exact Heap|split;[exact Limit|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
destruct(evaluate(replay_body,en))as[res fin]eqn:Run.
assert(Small:88<=hi)by(change(w2n YF)with 2701132496 in Room;lia).
assert(Alloc:YaG(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
exact(YgS2 start en fin ws lo hi 0 res M B
Constants Pr Sv At Run(N.le_0_l _)Small Layout Hi
Alloc Frames).
Qed.
End QbNz.

Module Qb2t.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb2r Qcrw Qbrb QbNz Qb2s QtX QbK Qs1 QbG Qai Qan Qis Qby2.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ycc2 f:=f=strlit "mpt_set" \/ f=strlit "mpt_root".
Definition Yc5y {F}(en:state 64 F)cache:Prop:=
forall u roots p f args,lreach replay en YoY u ->Ya u(strlit "new_roots")roots ->
Ycc2 f ->YJ p f args ->forall fence,
Yb9q YoY u(YE9 cache roots(YEI cache)fence)p f args.
Definition Yc5x {F}(en:state 64 F)cache:Prop:=
exists bs row,YaM en cache row /\Yas row=20 /\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
Yaj en bs 72(Yv row) /\YbN7 en cache.
Theorem YgS3 {F}(start en:state 64 F)ws cache lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->
hi<=w2n ws ->w2n ws<=w2n cache ->Yp1 start en ws lo hi ->Yc5x en cache ->
Yc5y en cache ->
(forall p f args,Ycc2 f ->YJ p f args ->Yha replay en(Ypl en ws hi)p f args) ->
Yc5v en ws hi.
Proof.
intros M B Constants P S En H Al Lim Hi Older Layout(bs & row & Row & Size & Bs & Slot & Items)Tables Trie.
assert(Setters:YgSV en cache).
{ intros p caller args At Here;eapply(YgSW start en caller cache row bs ws lo hi p M B Constants P S En H Al Lim
Row Size Bs Slot Layout ltac:(lia)Items Tables);[| |exact At];intros ->;discriminate(proj1 Here). }
intros p f args Family Here.
unfold Yc5w in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[|apply Trie;[left;reflexivity|exact Here]|apply Trie;[right;reflexivity|exact Here]].
pose proof(proj1 Layout)as Floor;change(w2n YF)with 2701132496 in Floor.
exact(YkHV start en cache ws hi M B En ltac:(lia)ltac:(lia)Older Items Setters p args Here).
Qed.
End Qb2t.

Module Qdnq.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbq9 Q93 Qaz2 Qd9 QdP QnU Qcw QaXM QbO QQ QnD QbL.
Import Qdy.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mark:=Qbq9.YedJ.
Local Definition YdBg(p:prog 64):=match p with
|Call _ f[Var Local k;Var Local arg] |DecCall _ _ f[Var Local k;Var Local arg]_=>
bool_decide(f=strlit "mpt_root") && bool_decide(k=strlit "mpt") && bool_decide(arg=strlit "root")|_=>false end.
Definition Ydbj:=Eval vm_compute in List.hd Skip(List.filter mark(subs replay)).
Local Definition following:=match Ydbj with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition call_root:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark YdBg replay=true /\List.filter mark(subs replay)=[Ydbj] /\allcalls(strlit "mpt_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh0z {F}(origin:prog 64)(en caller:state 64 F)p:
inside_mark mark YdBg origin=true ->List.filter mark(subs origin)=[Ydbj] ->
mapped en ->lreach origin en p caller ->YJ p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach origin en Ydbj before /\clock caller<clock before /\Yo before upper /\
Ya caller(strlit "root")upper /\Yo caller(Yaa upper(n2w 32)) /\
memory caller=memory before /\memaddrs caller=memaddrs before /\be caller=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yaa upper(n2w 32))) /\w2n(Yaa upper(n2w 32))<=w2n Yy.
Proof.
intros Check Marks M At Here.
assert(Mark:YdBg p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(YZI mark YdBg origin en caller p Check At Mark)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter mark(subs origin)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq call_root following))before p caller)in Path.
destruct(Ynb _ _ _ _ _ _ _ _ Path)as[(-> & _)|(pc & al & ar & value & last & Allocation & Run & _ & Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Direct|(mid & _ & After)]];[contradiction Here| |].
2:{ pose proof(Yfo _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q & u & E & _)];[|inversion E].
pose proof(YcV _ _ _ _(proj1 M)Visit)as Code.
destruct(Ydi before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.QaXM.alloc_decl eq_refl eq_refl)
as(bytes & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as <-.
destruct(YdK(set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper & Hp & Grow & Lim & -> & Mem & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Earlier:clock last<clock before).
{ destruct Allocation as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_locals dec_clock set_clock]in *;lia. }
exists before,upper;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[reflexivity|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]]].
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yaa upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.


Theorem YllF {F}(en caller:state 64 F)p:
mapped en ->lreach YoY en p caller ->YJ p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach YoY en Ydbj before /\clock caller<clock before /\Yo before upper /\
Ya caller(strlit "root")upper /\Yo caller(Yaa upper(n2w 32)) /\
memory caller=memory before /\memaddrs caller=memaddrs before /\be caller=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yaa upper(n2w 32))) /\w2n(Yaa upper(n2w 32))<=w2n Yy.
Proof. exact(Yh0z YoY en caller p eq_refl eq_refl). Qed.
End Qdnq.

Module Qcrz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qat Qae Qad Qe0 Qa4 QaG Qc9 Qds QY Qar QaQp Qaq.
Open Scope N_scope.
Lemma Yg0u {F}(s t:state 64 F)hp top r old:
Ybb s hp r ->Ybb t top old ->
(forall off,off=48 \/off=80 ->memory s(Yv r+n2w off)%w=memory t(Yv old+n2w off)%w) ->Yv r=Yv old ->
w2n(array_order(table_arrays_at r))+(YcT(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Bound & p & next & live & slots & Lay & Header & _)
(_ & _ & _ & _ & _ & _ & _ & OldBound & p' & next' & live' & slots' & OldLay & OldHeader & _)Mem Same.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(OldHeader 80 _ ltac:(right;right;left;reflexivity)))as OldCap.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Lay))))))))))as End.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 OldLay))))))))))as OldEnd.
destruct End as(_ & Cur);destruct OldEnd as(_ & Prior).
unfold Yj in Cap,OldCap,Cur,Prior;rewrite(Mem 48(or_introl eq_refl)),Prior in Cur;injection Cur as Ord.
rewrite(Mem 80(or_intror eq_refl)),OldCap in Cap;injection Cap as Eq.
rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);pose proof(w2n_lt top);lia).
rewrite <-Eq;rewrite <-Ord;exact OldBound.
Qed.
Lemma YkX3 {F}(s t:state 64 F)hp top r old:
Ybb s hp r ->Ybb t top old ->
memory s=memory t ->Yv r=Yv old ->
w2n(array_order(table_arrays_at r))+(YcT(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros R Old Mem Addr;apply(Yg0u s t hp top r old R Old);[intros;now rewrite Mem,Addr|exact Addr].
Qed.
Theorem YgnT {F}(s t:state 64 F)hp top r old:
Ybb s hp r ->Ybb t top old ->
(forall off,off=48 \/off=80 ->memory s(Yv r+n2w off)%w=memory t(Yv old+n2w off)%w) ->
Yv r=Yv old ->Ybb s top r.
Proof.
intros R Old Words Same;pose proof(Yg0u s t hp top r old R Old Words Same)as Bound.
destruct R as(Base & Width & Stride & Half & Ak & An & Ao & End & Rows);repeat first[assumption|split].
Qed.
Theorem YgnV {F}(s t:state 64 F)hp top r old b n a:
Ybb s hp r ->Ybb t top old ->memory s=memory t ->
Yv r=Yv old ->YV r b n ->YA b n a ->w2n a+8<=w2n top.
Proof.
intros Row Old Mem Same Seg Cell. pose proof(YkX3 s t hp top r old Row Old Mem Same)as Bound.
destruct Row as(Base & Width & Stride & Half & Ak & An & Ao & End & Rows).
assert(Ready:Ybb s top r)by(repeat first[assumption|split]).
exact(proj2(YaoK s top r b n a Ready Seg Cell)).
Qed.
End Qcrz.

Module Qdnr.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qat Qae Qad Qe0 Qa4 QaG Qc9 Qds QY Qar QaQp Qaq.
Open Scope N_scope.
Import Qcrz QaBi Qcd.
Lemma Yj45 {F}(s t:state 64 F)cache roots protect dst hp row b n a:
YyT cache roots protect s ->Yo s dst ->memory t=memory s ->
Ybb t hp row ->(Yv row=cache \/Yv row=roots) ->
YV row b n ->YA b n a ->w2n a+8<=w2n dst.
Proof.
intros(top & primary & secondary & H & _ & Prim & Sec & _ & _ & P & S & _)Hp Mem Row[Addr|Addr]Seg Cell;
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
- exact(YgnV t s hp dst row primary b n a Row(proj1 P)Mem(eq_trans Addr(eq_sym Prim))Seg Cell).
- exact(YgnV t s hp dst row secondary b n a Row(proj1 S)Mem(eq_trans Addr(eq_sym Sec))Seg Cell).
Qed.

Lemma Yj42 {F}(s:state 64 F)cache roots(dst:word 64)hp row b n a:
w2n dst+32<=w2n cache ->w2n cache<=w2n roots ->Ybb s hp row ->
(Yv row=cache \/Yv row=roots) ->
YV row b n ->YA b n a ->w2n dst+32<=w2n a.
Proof.
intros Out Ord Row Addr Seg Cell;destruct(YaoK s hp row b n a Row Seg Cell)as(Low & _).
destruct Addr as[E|E];rewrite E in Low;lia.
Qed.
End Qdnr.

Module QcEv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbq9 Q93 Qaz2 Qd9 QdP QnU Qcw QaXM QbO QQ QnD QbL.
Import Qdy.
Import Qdnq Qdnr QaBi QaBz Qa4.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Example replay_digest_decl:FLOOKUP Yi(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YkHS {F}(en gate caller:state 64 F)cache roots external protect cut p args body ls rt:
mapped en ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
lreach replay en YoY gate ->lreach YoY gate p caller ->YJ p(strlit "mpt_root")args ->
QJ.entry_call caller(strlit "mpt_root")args body ls rt ->cut<=clock caller ->
(forall q prior,lreach YoY gate q prior ->cut<clock prior ->YyT cache roots protect prior) ->
exists dst,body=Yh guestFn_mpt_root /\Ya(set_locals ls(dec_clock caller))(strlit "out")dst /\
w2n dst+32<=dimword 64 /\
forall fence row b n a,Ybb caller fence row ->(Yv row=cache \/Yv row=roots) ->
YV row b n ->YA b n a ->
w2n a+8<=w2n dst \/w2n dst+32<=w2n a.
Proof.
intros M External ExtGap Order Begin At Here Enter Cut History.
pose proof(Qaq8.YKI _ _ _ _ _ _ Begin At)as Full.
pose proof(YcV _ _ _ _(proj1 M)Full)as Code.
pose proof(Yfo _ _ _ _ _ _ Full Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")];[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- destruct(YllF gate caller p(path_mapped _ _ _ _ M(Yac _ _ _ _ Begin))At Here)
as(before & upper & Path & Time & H & Out & Hp & Mem & D & Byte & Globals & Grow & Limit).
pose proof(History _ _ Path ltac:(lia))as Tables.
pose proof Tables as(top & r & peer & Old & Cap & _);unfold Yo in H,Old;rewrite H in Old;injection Old as <-.
destruct(Ydi caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w & -> & Eval & Word);change(Ya caller(strlit "root")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as <-.
exists upper;split;[reflexivity|split;[exact Word|split;[specialize(Grow Cap);pose proof(w2n_lt(Yaa upper(n2w 32)));lia|]]].
intros fence row b n a Row Addr Seg Cell;left;exact(Yj45 before caller cache roots protect upper fence row b n a Tables H Mem Row Addr Seg Cell).
- assert(Out:Ya caller(strlit "out")external).
{ unfold Ya;rewrite(YiQ(strlit "out")replay en p caller ltac:(vm_compute;reflexivity)Full);exact External. }
destruct(Ydi caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w & -> & Eval & Word);change(Ya caller(strlit "out")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as <-.
exists external;split;[reflexivity|split;[exact Word|split;[pose proof(w2n_lt cache);lia|]]].
intros fence row b n a Row Addr Seg Cell;right;exact(Yj42 caller cache roots external fence row b n a ExtGap Order Row Addr Seg Cell).
Qed.
End QcEv.

Module Qby3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaBi Qcd Qbo6 Qad Qae Qar QaS.
Open Scope N_scope.
Import QcEv QT Qa3 Qao Qby2 QaBz QaCE Qaf QJ QQ QU Qa4 Qaq QaG.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaCE Qaq8 Qavk QdP Qaa QaBz.
Import QaI.
Local Example no_table_constructor:
allcalls(strlit "htab_copy")YoY=[] /\allcalls(strlit "htab_new")YoY=[].
Proof. vm_compute;split;reflexivity. Qed.
Lemma YkH3 {F}(gate prior:state 64 F)q:
lreach YoY gate q prior ->q<>replay /\q<>YDN.
Proof.
intros P;split;intros ->.
- pose proof(Yfo _ _ _ _ _ _ P(conj eq_refl eq_refl:YJ replay(strlit "htab_copy")_))as Bad.
rewrite(proj1 no_table_constructor)in Bad;exact Bad.
- pose proof(Yfo _ _ _ _ _ _ P(conj eq_refl eq_refl:YJ YDN(strlit "htab_new")_))as Bad.
rewrite(proj2 no_table_constructor)in Bad;exact Bad.
Qed.
Import QaCE.
End Qby3.

Module QcWp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb2p.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Lemma Yfp5 {F}(en caller last:state 64 F)upper hi k sh f args tail:
mapped en ->reached replay en(DecCall k sh f args tail)caller ->YaY7 f=true ->
lchild(DecCall k sh f args tail)caller tail last ->
Ypl en upper hi caller ->Ypl en upper hi last.
Proof.
intros M At Name Edge Prior;inversion Edge;subst.
match goal with Run:evaluate(_,_)=(Some(panSem.Return _),?z),Enter:QJ.entry_call _ _ _ _ _ _ |- _ =>
exact(YgSC en upper hi _ f args M Name caller _ _ _ _ z At Prior Enter Run Logic.I)end.
Qed.
Theorem YkH4 {F}(en copied gate:state 64 F)cache hi:
mapped en ->Yo en cache ->w2n cache<=w2n Yy ->
lchild replay en YDN copied ->lchild YDN copied YoY gate ->
Ypl en cache hi gate.
Proof.
intros M H Lim Copy New.
assert(Init:Ypl en cache hi en)by(split;[exists cache;exact(conj H(conj(N.le_refl _)Lim))|intros;reflexivity]).
assert(First:Ypl en cache hi copied).
{ exact(Yfp5 en en copied cache hi _ _ _ _ _ M(reached_root _ _)eq_refl Copy Init). }
exact(Yfp5 en copied gate cache hi _ _ _ _ _ M
(Yac _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Copy))eq_refl New First).
Qed.
End QcWp.

Module Qbwc.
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
Import Qaq.
Definition YdKG(base:word 64)bytes(a:word 64):=exists out:word 64,w2n base<=w2n out+80 /\w2n out+96<=w2n base+bytes /\cells(YWM out(n2w 0)(n2w 0))a.
Lemma Yk89 {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
((Yd5 s tab /\Ydj s tab(n2w 0)next cap stride /\w2n next<=cap /\w2n pos<cap /\
YdP s tab keys nodes ord pos size stride cap) \/
(YkQ size /\YxL s tab keys nodes ord size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->w2n base+bytes<=w2n heap ->Ynz base bytes tab keys nodes ord cap stride ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,YdKG base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Fits(HT & KS & NS & OS)Run a Own.
destruct Own as(out & Low & End & Cell).
refine(Yg4F s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+ intros c Includes;destruct Includes as[->| ->];unfold Yu4;
rewrite Yq by(pose proof(w2n_lt heap);lia);unfold YS in KS,NS,OS;repeat split;lia.
+ destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.

Lemma YlDX(base hp:word 64)a:
88<=w2n base ->w2n base+16<=w2n hp ->(a=base \/a=(base+n2w 8)%w) ->YdKG base 16 a.
Proof.
intros Low Bound Cell;pose proof(w2n_lt hp)as Top.
exists(n2w(w2n base-80));assert(E:w2n(n2w(w2n base-80):word 64)=w2n base-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite E;lia|split;[rewrite E;lia|]].
destruct Cell as[->| ->];[left|right];apply w2n_11;rewrite !Yq,E;lia.
Qed.
End Qbwc.

Module QaQq.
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
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QYV Qbf QR4.
Import Qafc.
Import Qaft QaeI.
Import Qbwc.
Theorem YgXw {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let cap:=YcT a in
Ybb s hp r ->Yo s hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->YdKG base bytes cell ->w2n base+bytes<=w2n hp ->Ynz base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(YbF6 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcT;lia).
assert(Rdy:YxL s tab(array_keys a)(array_nodes a)(array_order a)size(Qar.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(Yk89 s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Top Apart Run cell Len).
+ refine(YeT0 s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.

Definition YCs hp row w:Prop:=
exists base bytes,88<=w2n base /\w2n base+bytes<=w2n(hp:word 64) /\
Ynz base bytes(Yv row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(YcT(table_arrays_at row))(Qar.table_stride row) /\
YA base bytes w /\YdKG base bytes w.
Theorem YdWz {F}(s t:state 64 F)hp row key value ret w:
Ybb s hp row ->Yo s hp ->w2n hp<=w2n Yy ->mapped s ->
Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YCs hp row w ->memory t w=memory s w.
Proof.
intros R H L M T K V Run(b & n & Low & End & Apart & Cell & Packet).
exact(YgXw s t hp row key value ret R H L M T K V Run b n w Low Packet End Apart Cell).
Qed.
Import QwO.
End QaQq.

Module Qdns.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import QbCv Qoi Qcd Qk2 QwO Qaq Qa4 QaG Qar QaS QhU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbo6.
Import Qbwc QaQq.
Lemma YiXd {F}(t:state 64 F)hp stop row nodes ord w:
Ybb t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
YCs hp row w ->YCs stop(relocated_row row hp nodes ord)w.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((_ & NR & _) & _ & KN & _) & _)
Grow(base & bytes & Low & Top & (Header & _) & Own).
exists base,bytes;split;[exact Low|split;[lia|split;[|exact Own]]].
unfold Ynz;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold YS;repeat split;left;lia.
Qed.
Theorem YhS6 {F}(s t:state 64 F)hp row key value ret:
YaM s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
w2n key+Yas row+7<=w2n(Yv row) ->mapped s ->
Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r,Yv r=Yv row /\Yas r=Yas row /\
Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\YaM t stop r /\
forall w,YCs hp row w ->memory t w=memory s w /\YCs stop r w.
Proof.
intros Row H Al Lim Older M T K V Run.
assert(Alloc:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YF6(w2n hp)s t _ M Alloc Run Logic.I)as(top & Ptr & Grow).
destruct(YeT1 s t hp row key(Word value)ret Row H Al Lim Older M T K V Run)as[Same|(ns & ord & stop & P & A & New)].
- exists top,row;split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact(Ya2H t hp top row Same(proj1 Grow))|]]]]].
intros w Sep;split;[exact(YdWz s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
destruct Sep as(b & n & Low & End & Apart & Own);exists b,n;split;[exact Low|split;[lia|exact(conj Apart Own)]].
- unfold Yo in P;rewrite Ptr in P;injection P as <-.
exists top,(relocated_row row hp ns ord);split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact New|]]]]].
intros w Sep;split;[exact(YdWz s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
exact(YiXd t hp top row ns ord w(proj1 New)(proj1 Grow)Sep).
Qed.
End Qdns.

Module Qchi.
Import Base Classical.
Import words.
Import panSem.
Import QaPQ QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qa38 QaOy Qar5 QN QT Qaf.
Import Ast.
Import QwO Qar QaG QhU QiO QU QaS QQ QJ ProtectedGlobal Qah Qa2 Qae.
Import QaQo Qdns QaQq Qcd QbtM.
Theorem YfyV {F}(s t:state 64 F)h hp out root sec live kinds row key value ret region:
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)region live kinds ->
YaM s hp row ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+Yas row+7<=w2n(Yv row) ->
mapped s ->Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall a,YAT s h hp root sec live kinds a ->YCs hp row a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists next newrow,Yo t next /\w2n hp<=w2n next<=w2n Yy /\Yv newrow=Yv row /\
Yas newrow=Yas row /\YaM t next newrow /\YlP t h next out root sec live kinds /\
Ygr t(w2n next)region live kinds /\
forall a,YAT t h next root sec live kinds a ->YCs next newrow a.
Proof.
intros Graph Paths Row Al Lim Fit M T K V Apart Run.
pose proof Graph as(H & _ & _ & _ & _ & _ & Blocks & _).
destruct(YhS6 s t hp row key value ret Row H Al Lim Fit M T K V Run)as(next & r & A & Z & Ptr & Grow & New & Kept).
set(writes:=fun a=>~YAT s h hp root sec live kinds a).
assert(Change:Yva writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YAT s h hp root sec live kinds a))as[In|Off];[exact(proj1(Kept a(Apart a In)))|contradiction]. }
assert(Nodes:Yh8(cells(YLU h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yh8(cells(Y6S h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yh8(Yauk s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch"))
by(exact(Yao _ _(proj1 mpt_scratch_checks)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
pose proof(YbSI s t h hp next out root sec live kinds _ _ writes Graph Ptr(proj1 Grow)Hash Run Change Nodes Head Slices)as End.
exists next,r;split;[exact Ptr|split;[exact Grow|split;[exact A|split;[exact Z|split;[exact New|split;[exact End|split]]]]]].
- exact(YaVy s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;enough(Old:YAT s h hp root sec live kinds a)by(exact(proj2(Kept a(Apart a Old)))).
destruct In as[Node|[Handle|(n & keyp & len & Member & Kind & P & L & Cell)]];[left;exact Node|right;left;exact Handle|right;right].
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;eapply(Nodes _);[|exact Hit];exists n;split;[exact Member|].
pose proof(proj1 Blocks n Member)as Room;destruct Kind as[Kind|Kind];rewrite Kind in Room|-*;cbn[Yde]in Room|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists n,keyp,len;rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto.
Qed.
End Qchi.

Module Qbrc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaG Qar QaQq QaI Qaq Qad Qbwc QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC.
Open Scope N_scope.
Lemma Yfdj {F}(s:state 64 F)fence row b size:
Ybb s fence row ->w2n fence<=w2n b ->
Ynz b size(Yv row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(YcT(table_arrays_at row))(Qar.table_stride row).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _)Bound.
unfold Ynz,YS;repeat split;right;lia.
Qed.
Theorem Yf1S {F}(s t:state 64 F)fence row h hp out root sec live kinds:
Ybb s fence row ->88<=w2n fence ->w2n fence<=w2n h ->aligned 3 hp ->
YlP t h hp out root sec live kinds ->
(forall n,live n ->w2n fence<=w2n n) ->YvC t(w2n fence)live kinds ->
forall a,YAT t h hp root sec live kinds a ->YCs hp row a.
Proof.
intros R Low Handle Al Graph Nodes Paths a Cell.
pose proof Graph as(_ & _ & End & _ & _ & _ & Blocks & _ & _ & _ & _ & Stored & _).
assert(Head:cells(Y6S h root sec)a ->YCs hp row a).
{ intros At;exists h,16;split;[lia|split;[exact End|split;[exact(Yfdj s fence row h 16 R Handle)|split]]].
- destruct At as[->| ->];unfold YA;[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(YlDX h hp a ltac:(lia)End);exact At. }
assert(Interior:forall n,live n ->w2n fence<=w2n a ->w2n a+8<=w2n hp ->YCs hp row a).
{ intros n In B E;pose proof(Nodes n In);pose proof(proj1 Blocks n In);pose proof(Yoo(kinds n)).
exists fence,(w2n hp-w2n fence);assert(C:YA fence(w2n hp-w2n fence)a)by(unfold YA;lia).
split;[exact Low|split;[lia|split;[apply(Yfdj s fence row);[exact R|lia]|split;[exact C|]]]].
eapply(YdVV _ _ _ hp Low);[lia|lia|exact C]. }
destruct Cell as[(n & In & Start & Finish)|[H|Path]];[apply(Interior n In);pose proof(Nodes n In);pose proof(proj1 Blocks n In);lia|exact(Head H)|].
destruct Path as(n & k & l & In & K & Key & Len & C).
apply(Interior n In(Paths n In K k l Key Len a C)).
destruct(Stored n In K)as(key & len & E & Fld & Slice & _).
rewrite Key in E;injection E as <-;rewrite Len in Fld;injection Fld as <-.
destruct Slice as[->|[Fit _]];[destruct C as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(YaPE k l _ a Fit(w2n_lt hp)C)as Bound.
destruct C as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(k+n2w i)%w/8*8+8<=w2n hp);change(w2n(k+n2w i)%w/8*8<w2n hp)in Bound;lia.
Qed.
End Qbrc.

Module Qdnt.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QtX QboW QaML QG QJ Qaf QT QN QU QQ Qdj Qan Qaw Qae Qad QaS Qab.

Open Scope N_scope.

Import Qb2l QbtL Qb2k QapC QyT Qay1 Qnk QOc QO8 Qa8a QaDh QwB.
Import QbhC Qcg8 QzX.
Theorem YinC {F}(start owner en t:state 64 F)ws lo hi hash ret(fence:word 64):
Yo en fence ->mapped en ->w2n YF<=lo ->w2n YF+16<=w2n ws ->Yp1 start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya en(strlit "db")db) ->
Ya en(strlit "root_hash")hash ->Y7 en ->YaG(w2n ws)(globals en) ->
memaddrs en=memaddrs owner ->be en=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->
evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->
exists top kinds live root,ret=ValWord root /\YJa t top live kinds /\Ygq live root /\
YuQ t(w2n top)live kinds /\
w2n fence<=w2n top /\(forall n,live n ->w2n fence<=w2n n) /\YvC t(w2n fence)live kinds.
Proof.
intros Fence M Low Room(Sponge & _ & _ & _ & HashRoom & db & rows & count & Cell & Extent & Registry)Range Db Hash
(hp & fp & sp & Arena & Order)Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top & Top & Fit & Cap);rewrite H in Top;injection Top as <-.
unfold Yo in Fence;rewrite H in Fence;injection Fence as <-.
assert(Credit:YaG(w2n ws)(globals en))by(exists hp;auto).
destruct(YfMN en t hp fp sp db hash rows count lo hi ret M Arena Order(Registry en Credit Dom Byte Keep)
ltac:(lia)ltac:(lia) (Db db Cell)Hash Run)as(bound & kinds & live & root & Result & Final & Forest & Sep & In & Extras & Paths & CA).
destruct Final as(last & Hlast & Bd & Limit).
destruct(YaYr en t hp fp sp ret M Arena Order Run)as(other & Ho & Up & _).
unfold Yo in Ho;rewrite Hlast in Ho;injection Ho as <-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(YdLm t _ _ live kinds Bd Paths)|]]]].
- apply(YfMJ t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia)ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- split;[exact Up|split;[|exact CA]].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[Yde]in Bad;lia|lia].
Qed.
End Qdnt.

Module Qdnu.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QtX QboW QaML QG QJ Qaf QT QN QU QQ Qdj Qan Qaw Qae Qad QaS Qab.

Open Scope N_scope.

Import Qb2l QbtL Qb2k QapC QyT Qay1 Qnk QOc QO8 Qa8a QaDh QwB.
Import QbhC Qcg8 QzX.
Import extra.
Import QcWd QcWe QK5 Qat QaM Qaa Qac Qam.
Local Opaque evaluate Yi.
Import Qdnt Qcrp Qo5.
Theorem YkDD {F}(start owner s t:state 64 F)ws lo hi hash sec ret(fence:word 64):
Yo s fence ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_from_witness)s ->
Ya s(strlit "secured")sec ->w2n YF<=lo ->w2n YF+16<=w2n ws ->
Yp1 start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya s(strlit "db")db) ->Ya s(strlit "root_hash")hash ->
Y7 s ->YaG(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->
evaluate(Yh guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h /\
FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YlP t h(Yaa h(n2w 16))out root sec live kinds /\YuQ t(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\YvC t(w2n fence)live kinds.
Proof.
intros Fence M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Run & Tail & ->).
destruct(YAU _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & last2 & A2 & L2 & First & R2 & Second & _).
rewrite Args in A2;injection A2 as <-;rewrite Look in L2;injection L2 as <- <- <-;rewrite Run in R2;injection R2 as <- <-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Operands:forall db hash,Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->
Ya(set_locals ls(dec_clock s))(strlit "db")db /\
Ya(set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold Ya;cbn[set_locals locals];rewrite <-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_ & _ & _ & _ & _ & db & rows & count & Cell & _).
destruct(Operands db hash(Db db Cell)Hash)as(DbEn & HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->Ya(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as <-;exact DbEn. }
destruct(YinC start owner(set_locals ls(dec_clock s))z ws lo hi hash val fence Fence
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At First))Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)
as(h & kinds & live & root & -> & Pool & Child & Paths & Up & Nodes & Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en)in * end.
pose proof(Yn _ _ _ _ _ _ At Second)as CallerAt.
pose proof(YN _ _(proj1 M)_ _ CallerAt)as Cc.
destruct(ProofBatch0064.Qcrp.Yhg0 _ _ _ _ _ Tail)as(body & pars & shape & end_ & Enter & Make & Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller)))by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us & A & L & _);cbn[OPT_MMAP eval]in A;unfold caller in A;cbn[set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "root_node")root)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:Ya entry(strlit "secured")sec)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YffD start entry(Yh guestFn_mpt_new)M B eq_refl New)as(out & Installed & HashOut & base & Hbase & Work & Limit).
assert(H:Yo entry h)by(exact(proj1 Pool)).
unfold Yo in H;rewrite H in Hbase;injection Hbase as <-.
assert(Small:Ygm out<=w2n fence).
{ destruct Registry as(Sp & _ & _ & _ & HashRoom & _);destruct Alloc as(top & Pt & Floor & _);unfold Yo in Fence;rewrite Fence in Pt;injection Pt as <-;unfold Ygm;pose proof(HashRoom out Installed);lia. }
assert(Above:forall n,live n ->Ygm out<=w2n n)by(intros n N';pose proof(Nodes n N');lia).
pose proof(YfBk z _ _ live kinds Small Keys)as Cells.
destruct(YgHV entry end_ h out root sec ret live kinds(path_mapped _ _ _ _ M New)H Limit HashOut Work
N S Pool Child Above Paths Cells Make)as(Value & Graph & PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
destruct(YaXg entry end_ h root sec ret Cc H Limit N S Make)as((_ & _ & _ & _ & KeepOld) & _).
assert(After:YvC end_(w2n fence)live kinds).
{ exact(YbhH entry end_ h _ live kinds kinds Keys(proj1(proj2 Pool))(fun a Fit=>KeepOld a ltac:(left;lia))(fun _ _=>eq_refl)). }
change(YlP(Yl last)h(Yaa h(n2w 16))out root sec live kinds /\YuQ(Yl last)(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\YvC(Yl last)(w2n fence)live kinds);rewrite Same;exact(conj Graph(conj PathsBelow(conj Up(conj Nodes After)))).
Qed.
End Qdnu.

Module Qbwd.
Import QOc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qiq QT QJE Qax Qan QNI QaV Qdj QcS QQ QeV QaML Qab Qai QcL Qf9 Qd7 QboW QfO Qao QJ Qbv QaS Qby1 QtX QcEf QapX QbG Qaa QN QyT QG Qjv Qad Qam Qaw Qae.

Open Scope N_scope.

Local Abbreviation replay := (Yh guestFn_compute_state_root).
Local Abbreviation make_handle := (Yh guestFn_mpt_from_witness).
Import Qa9q Qcrp QapC.
Import QO8.
Import Qdnu QWH.
Theorem YdPb {F}(start en caller last:state 64 F)
site args body ls rt ret ws hp lo hi lower(fence:word 64):
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->Ypl en ws hi caller ->Yo caller fence ->
reached replay en site caller ->lower<=clock caller ->
YJ site(strlit "mpt_from_witness")args ->
QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
exists h out root live kinds,ret=ValWord h /\FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YlP last h(Yaa h(n2w 16))out root(n2w 1)live kinds /\YuQ last(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\YvC last(w2n fence)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Interval Fence At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp & _ & _ & _ & HashRoom & db & arr & count & Cell & Extent & Protected).
destruct(YhaN en caller site args body ls rt hp ws db
Men Heap Limit Ws Cell Fit At Here Enter)as(-> & Entered & DB & Sec & hash & Hash).
pose proof(Yn _ _ _ _ _ _ Visit At)as Caller.
destruct(ProofBatch0064.Qa9q.Yb7N start caller site args lower Map Base Standalone Saved Caller Low Here)
as(top & fp & sp & Pointers & Arena).
assert(Alloc:YaG(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct Interval as(Live & Keep).
destruct Live as(actual & H & Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as <-.
set(z:=set_locals ls(dec_clock caller))in *.
assert(Live:YaG(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(YkDD start en z last ws lo hi hash(n2w 1)ret fence Fence Map Base
(Yn _ _ _ _ _ _ Visit Entered)Sec Floor Room Layout Hi _ Hash(ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena))))Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as <-;exact DB.
Qed.
End Qbwd.

Module QcEw.
Import QyT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbrc Qbwd Qa9q Qby1 QtX QbNz Qan Qdj QbG Qai QaOy Qar5 QOc QapC QaQo QaQq QaQp Qbo6 Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YfGA {F}(start en s t:state 64 F)(fence:word 64)site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->Ypl en ws hi s ->
Yo s fence ->reached replay en site s ->YJ site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h /\FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YlP t h(Yaa h(n2w 16))out root(n2w 1)live kinds /\
Ygr t(w2n(Yaa h(n2w 16)))(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds /\
(forall n,live n ->w2n fence<=w2n n) /\
forall row,YaM s fence row ->YaM t(Yaa h(n2w 16))row /\
forall a,YAT t h(Yaa h(n2w 16))root(n2w 1)live kinds a ->YCs(Yaa h(n2w 16))row a.
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
Ptr At Here Enter Run.
destruct(YdPb start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & Rise & Nodes & Slice).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Hash|split;[exact Graph|]]].
pose proof(Yn _ _ _ _ _ _ Outer At)as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qa9q.Yb7N start s site args 0 M B P S Actual(N.le_0_l _)Here)as(old & fp & sp & Arena & Ord).
unfold Yo in Ptr;rewrite(proj1 Arena)in Ptr;injection Ptr as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qa9q.witness_constructor_decl)Lookup)as ->.
destruct(Yc6D(set_locals ls(dec_clock s))t old fp sp ret Ms Arena Ord Run)as((top & End & Up & Limit) & Equal).
pose proof Graph as(Gp & _ & Hroom & _ & _ & _ & _ & _ & _ & _ & _ & _ & Above).
unfold Yo in Gp;rewrite Gp in End;injection End as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split.
- exact(Yc2L t(Yaa h(n2w 16))h(Ygm out)(w2n h+16)live kinds ltac:(lia)Paths Above).
- split;[exact Nodes|]. intros row Row.
assert(Old:YaM t old row).
{ apply(Yed s t old row Row D Byte).
intros base bytes addr Seg Cell;destruct(Ycu s old _ _ _ _(proj2(proj2(proj2(proj1 Row))))(proj1(proj1 Row))(proj1(proj2(proj2(proj1 Row))))base bytes Seg)as(Low & Len & Extent).
apply Equal;unfold YA in Cell;lia. }
split;[exact(Ya2H _ old _ _ Old Up)|].
destruct(proj1 Interval)as(bound & Ph & Raised & _);rewrite(proj1 Arena)in Ph;injection Ph as <-.
apply(Yf1S t t old row h(Yaa h(n2w 16))out root(n2w 1)live kinds(proj1 Old)
ltac:(change(w2n YF)with 2701132496 in Space;lia)Rise(aligned_align _ _)Graph Nodes Slice).
Qed.
End QcEw.

Module Qa6J.
Import QyT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbrc Qbwd Qa9q Qby1 QtX QbNz Qan Qdj QbG Qai QaOy Qar5 QOc QapC QaQo QaQq QaQp Qbo6 Qam.
Import QcEw.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YadH {F}(s:state 64 F)cache h out sec region:Prop:=
exists hp row root live kinds,Yv row=cache /\Yas row=20 /\YaM s hp row /\
YlP s h hp out root sec live kinds /\Ygr s(w2n hp)region live kinds /\
forall a,YAT s h hp root sec live kinds a ->YCs hp row a.
Theorem Yh8l {F}(start en s t:state 64 F)cache roots protect site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->Ypl en ws hi s ->
YyT cache roots protect s ->reached replay en site s ->YJ site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out,ret=ValWord h /\FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YadH t cache h out(n2w 1)(OutsideInterval(Ygm out)(w2n h)(w2n h+16)).
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
(fence & row & peer & Ptr & Bound & A & _ & Z & _ & Row & _)At Here Enter Run.
destruct(YfGA start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & _ & Rows).
destruct(Rows row Row)as(New & Away).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(Yaa h(n2w 16)),row,root,live,kinds;exact(conj A(conj Z(conj New(conj Graph(conj Paths Away))))).
Qed.
End Qa6J.

Module QbfQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qchi Qa6J QaQo QaQq QbtM Qbo6 QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QyT.
Import Classical.
Import QwB.
Local Opaque evaluate.
Lemma YdUk {F}(s t:state 64 F)h hp top root sec live kinds:
YjG(w2n hp)live kinds ->
(forall a,cells(YLU h hp kinds live)a ->memory t a=memory s a) ->
forall a,YAT t h top root sec live kinds a ->YAT s h hp root sec live kinds a.
Proof.
intros Blocks Same a[N|[Hdr|(n & key & len & In & K & P & L & C)]];[left;exact N|right;left;exact Hdr|right;right].
assert(Fields:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Same;exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Bound.
destruct K as[E|E];rewrite E in Bound|-*;cbn[Yde]in Bound|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Fields 32(or_introl eq_refl))in P;rewrite(Fields 40(or_intror eq_refl))in L;exists n,key,len;auto.
Qed.
Lemma YcH6 hp next row a:w2n(hp:word 64)<=w2n(next:word 64) ->
YCs hp row a ->YCs next row a.
Proof. intros Rise(b & n & Low & End & Rest);exists b,n;split;[exact Low|split;[lia|exact Rest]]. Qed.
Theorem YjkC {F}(s t:state 64 F)cache h hp next out root sec row live kinds region p res:
Yv row=cache ->Yas row=20 ->YaM s hp row ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)region live kinds ->
(forall a,YAT s h hp root sec live kinds a ->YCs hp row a) ->
Yo t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(res,t) ->
(forall b n a,YV row b n ->YA b n a ->memory t a=memory s a) ->
(forall a,YAT s h hp root sec live kinds a ->memory t a=memory s a) ->
YadH t cache h out sec region.
Proof.
intros A Size Row G Paths Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(writes:=fun a=>~YAT s h hp root sec live kinds a).
assert(Change:Yva writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YAT s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:Yh8(cells(YLU h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yh8(cells(Y6S h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yh8(Yauk s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(YbSI s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists next,row,root,live,kinds;split;[exact A|split;[exact Size|split;[exact(YbN6 s t hp row next Row Grow D Byte Tables)|split;[exact End|split]]]].
- exact(YaVy s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;apply(YcH6 hp next row a Grow),Apart.
exact(YdUk s t h hp next root sec live kinds Blocks(fun a N=>Words a(or_introl N))a In).
Qed.
End QbfQ.

Module QbW7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbfQ Qa6J QaQo QaQq QaQp QcEh Qcru Qb2n Qblg QtX QbaI Qs1 QbK QbG Qai Qan Qdj Qdw QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QyT QcEi QiO Qa2 Qah ProtectedGlobal.
Lemma YdxD {F}(s:state 64 F)h hp out root sec live kinds a:
YlP s h hp out root sec live kinds ->aligned 3 hp ->YAT s h hp root sec live kinds a ->
Ygm out<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(_ & _ & Room & Low & High & _ & Blocks & _ & _ & _ & _ & Stored & Above)Al[(n & In & L & R)|[Hdr|(n & key & len & In & K & P & L & Cell)]].
- specialize(High n In);pose proof(proj1 Blocks n In);lia.
- destruct Hdr as[->| ->];[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[exact(Above n In K key len P L a Cell)|].
destruct(Stored n In K)as(k & l & P' & L' & Sl & _);rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(YaPE key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia.
Qed.
Theorem YjSy {F}(start s t:state 64 F)cache h out sec region ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YJZ s ->w2n YF<=w2n cache ->
(forall p,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
YadH s cache h out sec region ->evaluate(YJZ,s)=(Some(panSem.Return ret),t) ->
YadH t cache h out sec region.
Proof.
intros M B Constants P S At Floor Scratch(hp & row & root & live & kinds & Addr & Size & Row & G & Paths & Apart)Run.
destruct(YeMN start s M B At)as(old & Ptr & _ & Lim & Al).
pose proof(proj1 G)as H;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
assert(Alloc:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(Ygm out)).
assert(Sp:w2n YF<=lo)by(unfold lo,Ygm;lia).
assert(Nib:forall p,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(YeMT start s M B At out(proj1(proj2 G))p Found);pose proof(Scratch p Found);unfold lo,Ygm;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_ & _ & Room & Low & _);unfold lo;lia).
destruct(YcAG true start s t hp lo 0(Some(panSem.Return ret))
M B Constants P S At Run(N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))
as((top & Last & Grow & _) & Words).
eapply(YjkC s t cache h hp top out root sec row live kinds region YJZ _ Addr Size Row G Paths Apart Last Grow);
[exact(Yao _ _(proj1 mpt_scratch_checks)(YJZ,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run)|exact Run| |].
- intros b n a Seg Cell;destruct(YaoK s hp row b n a(proj1 Row)Seg Cell);apply Words;unfold lo;try rewrite <-Addr;lia.
- intros a In;destruct(YdxD s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End QbW7.

Module QbjA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qchi QbfQ QbW7 Qa6J QaQo QaQq QbtM Qbo6 QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QyT Qty QiB Qf9 QdP.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Lemma Ycul {F}(s t:state 64 F)cache h out sec region:
Yl t=Yl s ->YadH s cache h out sec region ->YadH t cache h out sec region.
Proof.
intros Frame(hp & row & root & live & kinds & A & Z & Row & G & Paths & P).
exists hp,row,root,live,kinds;split;[exact A|split;[exact Z|split;[exact(YhL s t hp row Frame Row)|]]].
change(YlP(Yl t)h hp out root sec live kinds /\Ygr(Yl t)(w2n hp)region live kinds /\
forall a,YAT(Yl t)h hp root sec live kinds a ->YCs hp row a).
rewrite Frame;exact(conj G(conj Paths P)).
Qed.
Theorem Yht8 {F}(start en caller t:state 64 F)cache h out sec region pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en YVr caller ->Ya caller(strlit "cache")cache ->YbN7 en cache ->
YadH caller cache h out sec region ->
QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->YadH t cache h out sec region.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0064.Qavu.cache_heap_checked as(W & I).
destruct(YAX _ W I eq_refl eq_refl eq_refl start caller YVr M B eq_refl Site)as(top & Ptr & _ & Lim & Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in *.
destruct(Ydi caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(tab & -> & E & T).
change(Ya caller(strlit "cache")tab)in E;unfold Ya in E,Tab;rewrite Tab in E;injection E as <-.
destruct(Ydi caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(Ydi caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(value & _ & _ & V).
pose proof(YflJ en caller cache key(path_mapped _ _ _ _ M Outer)At Ev(fun x Site=>Items _ x(or_introl eq_refl)Site))as Fit.
set(z:=set_locals ls(dec_clock caller))in *.
destruct(Ycul caller z cache h out sec region eq_refl Prior)as(hp & row & root & live & kinds & A & Sz & R & G & Paths & Apart).
pose proof(proj1 G)as H;change(Yo caller hp)in H;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(YfyV z t h hp out root sec live kinds row key value ret region G Paths R Al Lim ltac:(rewrite Sz,A;exact Fit)
Ms ltac:(rewrite A;exact T)K V Apart Run)as(next & r & Ht & Grow & Addr & Size & New & Graph & Zone & Sep).
exists next,r,root,live,kinds;split;[congruence|split;[congruence|exact(conj New(conj Graph(conj Zone Sep)))]].
Qed.
End QbjA.

Module QbW8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaK9 Qd9 QdP QbN.
Local Definition reset_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition Y4Q:=match account_tail with Seq _(Seq loop _)=>loop|_=>Skip end.
Local Definition Yd9k:=match account_tail with Seq _(Seq _ later)=>later|_=>Skip end.
Local Example tail_shape:account_tail=Seq reset_index(Seq Y4Q Yd9k) /\
List.filter ProofBatch0064.Qavu.Ybb8(subs Yd9k)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yht9 {F}(en caller:state 64 F):
lreach account_tail en YVr caller ->
exists u,Yl u=Yl en /\lreach account_tail en Y4Q u /\lreach Y4Q u YVr caller.
Proof.
intros Path;rewrite(proj1 tail_shape)in Path|-*.
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad & _)|[Bad|(u & Assign & Inside)]];[discriminate Bad| |].
{ pose proof(lreach_first _ _ _ _ Bad)as[(E & _)|(child & st & Edge & Tail)];[discriminate E|inversion Edge]. }
destruct(lreach_seq _ _ _ _ _ Inside)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- exists u;split;[destruct(YcU _ _ _ _ Assign)as(w & _ & ->);reflexivity|split;[|exact Loop]].
eapply lrs;[eapply lrs;[apply lr0|exact(l_seqr _ _ _ _ Assign)]|apply l_seql].
- assert(In:List.In YVr(List.filter ProofBatch0064.Qavu.Ybb8(subs Yd9k)))
by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Tail)|reflexivity]).
rewrite(proj2 tail_shape)in In;contradiction.
Qed.
End QbW8.

Module Qdnv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgM QbjA QbW7 Qa6J QbW8 QaK9 Qa9o QbfN Qavu QdP QbN Qfe Qs1 QbK QbG Qai Qan Qdj QbaI Qblg Qam Qc5 Qd9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>Y2y p||ProofBatch0064.Qavu.Ybb8 p end.
Local Definition bound f:=Yad7 f||bool_decide(f=strlit "ws_get_account_optional").
Local Example loop_check:normal_region_check leaf bound Y4Q=true /\
List.filter ProofBatch0064.Qavu.Ybb8(subs Y4Q)=[YVr] /\
forallb(fun p=>negb(leaf p)||match p with While _ _=>false|_=>forallb(fun x=>negb(ProofBatch0064.Qavu.Ybb8 x))(List.tl(subs p))end)(subs Y4Q)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yjko {F}(start en u caller:state 64 F)cache h out sec region:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en Y4Q u ->Ya u(strlit "cache")cache ->
w2n YF<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
YbN7 en cache ->YadH u cache h out sec region ->
(forall p,Y2y p=true ->YPw Y4Q u(fun s=>YadH s cache h out sec region)p) ->
lreach Y4Q u YVr caller ->YadH caller cache h out sec region.
Proof.
intros M B Constants P S En Loop Cache Floor Nib Items Init Block Site.
set(Own:=fun s:state 64 F=>YadH s cache h out sec region).
assert(Same:forall s t,Yl t=Yl s ->Own s ->Own t)by(intros;apply(Ycul s t);assumption).
assert(Atom:forall p,leaf p=true ->YPw Y4Q u Own p).
{ intros p Mark;destruct(Y2y p)eqn:Alloc;[exact(Block p Alloc)|].
intros s t At Prior Run;destruct(ProofBatch0064.Qavu.Ybb8 p)eqn:Write.
- assert(In:List.In p(List.filter ProofBatch0064.Qavu.Ybb8(subs Y4Q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Write]).
rewrite(proj1(proj2 loop_check))in In;destruct In as[<-|[]].
destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & last & Enter & Body & ->).
assert(C:Ya s(strlit "cache")cache)by(unfold Ya;rewrite(YiQ(strlit "cache")Y4Q u YVr s ltac:(vm_compute;reflexivity)At);exact Cache).
apply(Same last);[reflexivity|exact(Yht8 start en s last cache h out sec region pc ls rt ret M B En
(Qaq8.YKI _ _ _ _ _ _ Loop At)C Items Prior Enter Body)].
- destruct p;cbn[leaf]in Mark;try solve[rewrite Alloc,Write in Mark;discriminate];try discriminate.
+ rewrite evaluate_eqn in Run;injection Run as <-;exact Prior.
+ destruct v;try discriminate;destruct(YcU _ _ _ _ Run)as(x & _ & ->);apply(Same s);[reflexivity|exact Prior]. }
assert(Bind:forall key sh f args tail(s t:state 64 F),bound f=true ->lreach Y4Q u(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail t ->Own s ->Own t).
{ intros key sh f args tail s t Name At Edge Prior;inversion Edge;subst.
pose proof(Qaq8.YKI _ _ _ _ _ _ Loop At)as Route.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Route))as Actual.
pose proof(YN _ _(proj1 M)_ _ Actual)as C.
match goal with E:QJ.entry_call s f args ?pc ?ls ?rt |- _=>pose proof(YbQ _ _ _ _ _ _ _ _ _ Actual(conj eq_refl eq_refl)E)as Visit;destruct E as(vs & _ & Lookup & _)end.
unfold bound in Name;apply orb_true_iff in Name as[Read|Name].
- rewrite C in Lookup;match goal with R:evaluate(?p,set_locals ?ls(dec_clock s))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qasv.Yate f Read vs p ls _ Lookup(set_locals ls(dec_clock s))z _ C R)as Eq end.
apply(Same s);[exact Eq|exact Prior].
- apply bool_decide_spec in Name;subst f;pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qblg.storage_frame_decls)Lookup)as ->.
match goal with R:evaluate(_,?st)=(Some(panSem.Return ?ret),?z) |- _=>apply(Same z);[reflexivity|exact(YjSy start st z cache h out sec region ret M B Constants P S Visit Floor Nib(Same s st eq_refl Prior)R)]end. }
destruct(Yb4A Y4Q u Own leaf bound Same Atom Bind YVr caller(proj1 loop_check)Init Site)
as[(_ & Done)|(p & s & Leaf & Reach & Prior & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & t & Edge & Route)];[exact Prior|].
pose proof(proj1(forallb_forall _ _)(proj2(proj2 loop_check))p(lreach_sub _ _ _ _ Reach))as Clear.
cbn beta in Clear;rewrite Leaf in Clear;cbn[negb orb]in Clear.
pose proof(lreach_sub _ _ _ _ Route)as In;exfalso;destruct Edge;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In YVr xs)end;
try solve[cbn[subs List.tl];exact In|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in In;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear YVr Incl)as Bad;discriminate Bad.
Qed.
End Qdnv.

Module Qb89.
Import Base Classical.
Import words.
Import panSem.
Import QaPQ QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qa38 QaOy Qar5 QN QT Qaf.
Import Ast.
Import QwO Qar QaG QhU QiO QU QaS QQ QJ ProtectedGlobal Qah Qa2 Qae.
Import QaQo QaQq.
Theorem YhS5 {F}(s t:state 64 F)h hp out root sec live kinds row key value ret:
YlP s h hp out root sec live kinds ->
Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds ->
mapped s ->w2n hp<=w2n Yy ->Ybb s hp row ->
Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall a,YAT s h hp root sec live kinds a ->YCs hp row a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YMN t h out sec.
Proof.
intros Graph Paths M Lim Ready T KeyArg V Apart Run.
pose proof(proj1 Graph)as Hp;pose proof Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
assert(Alloc:YaG(w2n hp)(globals s))by(exists hp;split;[exact Hp|lia]).
destruct(YF6(w2n hp)s t _ M Alloc Run Logic.I)as(next & Next & Rise & _).
set(writes:=fun a=>~YAT s h hp root sec live kinds a).
assert(Change:Yva writes(memory s)(memory t)).
{ intros a Off;apply(YdWz s t hp row key value ret a Ready Hp Lim M T KeyArg V Run),Apart.
destruct(classic(YAT s h hp root sec live kinds a));[assumption|contradiction]. }
assert(Nodes:Yh8(cells(YLU h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yh8(cells(Y6S h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yh8(Yauk s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch")).
{ exact(Yao _ _(proj1 mpt_scratch_checks)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run). }
pose proof(YbSI s t h hp next out root sec live kinds(Yh guestFn_htab_set) (Some(panSem.Return ret))writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _);exact E|]].
intros n In K digits len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Yde]in Fit|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K digits len P L a Cell).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbJo QbfN QaK9 Qa38 Qbel Qa9o QbW4 Qad QaZS Qawn Qa8b QbNx QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QcB QgM QqR.
Import Qcrs Qblg Qfe QOW Qam QbaI Qac.
Import QaAN Qcrt Qcru QaQo Qk2 QaG QwO Qar QlG Qs1 QbK Qab Qty QiB Qf9 Qjv Qax.
Open Scope N_scope.
Import Qavu.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YgSB {F}(start:state 64 F):Prop:=forall en s caller h out,
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
lreach account_tail s YVr caller ->YMN caller h out(n2w 1) ->
exists hp root live kinds row,Ya caller(strlit "cache")(Yv row) /\
YlP caller h hp out root(n2w 1)live kinds /\
Ygr caller(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds /\
Ybb caller hp row /\
forall a,YAT caller h hp root(n2w 1)live kinds a ->YCs hp row a.
Theorem YflX {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ygw start ->YgSB start ->Yd7z start.
Proof.
intros M B Constants P S Sites Rows en s h out Outer Visit H.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Visit))as Tail.
refine(Yhvg start en s h out(n2w 1)M B Sites Outer Visit H _ _).
2:{ intros u t ret At Run Own;exact(YjSj start u t h out(n2w 1)ret M B Constants P S
(Yn _ _ _ _ _ _ Tail At)Own Run). }
intros caller t At Own Run;destruct(Rows en s caller h out Outer Visit H At Own)as(hp & root & live & kinds & row & Tab & Graph & Paths & Ready & Apart).
pose proof(Yn _ _ _ _ _ _ Tail(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as MC.
destruct ProofBatch0064.Qavu.cache_heap_checked as(W & I).
destruct(YAX _ W I eq_refl eq_refl eq_refl start caller YVr M B eq_refl Site)as(old & Ptr & _ & Lim & _).
pose proof(proj1 Graph)as Hp;unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
let args:=eval hnf in YVr in lazymatch args with Call _ _ ?xs=>set(av:=xs)end.
destruct(Ydi caller _ av body ls rt _ _ _ 0%nat _ _(proj1 MC)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)
as(tab & -> & Addr & T).
change(FLOOKUP(locals caller)(strlit "cache")=Some(ValWord tab))in Addr;rewrite Tab in Addr;injection Addr as <-.
destruct(Ydi caller _ av _ ls rt _ _ _ 1%nat _ _(proj1 MC)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(key & _ & _ & K).
destruct(Ydi caller _ av _ ls rt _ _ _ 2%nat _ _(proj1 MC)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(value & _ & _ & V).
set(entry:=set_locals ls(dec_clock caller)).
assert(Row:Ybb entry hp row).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ylh caller entry hp hp _ _ _(table_lanes row)_ Content(N.le_refl _)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exact(YhS5(set_locals ls(dec_clock caller))last h hp out root(n2w 1)live kinds row key value ret Graph Paths MC Lim Row T K V Apart Exec).
Qed.
End Qb89.

Module QcrA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qcw Qs1 QbK QyT Qdnv QbjA Qa6J QbW8 QbfN QaK9 Qb89 Qa9o QdP QbG Qai Qan Qdj QaOy Qar5 QOc QapC QaQo QaQq Qcd Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YhSS {F}(start en s caller:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "cache")cache ->
w2n YF<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
YbN7 en cache ->YadH s cache h out sec(OutsideInterval(Ygm out)(w2n h)(w2n h+16)) ->
(forall u,lreach account_tail s Y4Q u ->forall p,Y2y p=true ->
YPw Y4Q u(fun st=>YadH st cache h out sec(OutsideInterval(Ygm out)(w2n h)(w2n h+16)))p) ->
lreach account_tail s YVr caller ->
exists hp root live kinds row,Ya caller(strlit "cache")(Yv row) /\
YlP caller h hp out root sec live kinds /\
Ygr caller(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds /\
Ybb caller hp row /\
forall a,YAT caller h hp root sec live kinds a ->YCs hp row a.
Proof.
intros M B Constants P S En Tail Cache Floor Nib Items Init Block Site.
destruct(Yht9 s caller Site)as(u & Frame & Loop & At).
assert(Keep:keeps_local(strlit "cache")account_tail && nobind(strlit "cache")account_tail=true)by(vm_compute;reflexivity).
assert(C:Ya u(strlit "cache")cache)by(unfold Ya;rewrite(YiQ _ _ _ _ _ Keep Loop);exact Cache).
destruct(Yjko start en u caller cache h out sec _ M B Constants P S En
(Qaq8.YKI _ _ _ _ _ _ Tail Loop)C Floor Nib Items
(Ycul s u _ _ _ _ _ Frame Init)(Block u Loop)At)as(hp & row & root & live & kinds & Addr & Size & Row & Graph & Paths & Apart).
exists hp,root,live,kinds,row;split;[rewrite Addr;unfold Ya;rewrite(YiQ _ _ _ _ _ Keep Site);exact Cache|exact(conj Graph(conj Paths(conj(proj1 Row)Apart)))].
Qed.
End QcrA.

Module QbNA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QbW7 QbfQ Qa9p Qbq7 QyT.
Theorem YgbX {F}(s t:state 64 F)h hp next out root r sec live kinds more ks row fence:
Ybb s fence row ->88<=w2n fence ->w2n fence<=w2n hp ->w2n fence+24<=w2n next ->
aligned 3 next ->YlP t h next out r sec more ks ->
Y7Z hp live kinds next more ks ->YbOa s t hp live kinds more ks ->
(forall a,YAT s h hp root sec live kinds a ->YCs hp row a) ->
forall a,YAT t h next r sec more ks a ->YCs next row a.
Proof.
intros Ready Low Old Room Al G(Rise & Stay & Born)Paths Prior a At.
pose proof(YdxD t h next out r sec more ks a G Al At)as(_ & End).
assert(Fresh:w2n hp<=w2n a ->YCs next row a).
{ intros Floor;exists fence,(w2n next-w2n fence).
assert(C:YA fence(w2n next-w2n fence)a)by(unfold YA;lia).
split;[exact Low|split;[lia|split;[apply(Yfdj s fence row);[exact Ready|lia]|split;[exact C|]]]].
eapply(YdVV _ _ _ next Low);[lia|lia|exact C]. }
assert(FromOld:YAT s h hp root sec live kinds a ->YCs next row a)by(intro It;exact(YcH6 hp next row a Rise(Prior a It))).
destruct At as[(n & In & Left & Right)|[Head|Path]].
- destruct(Born n In)as[Was|Above];[apply FromOld;left;exists n;destruct(Stay n Was)as(_ & Eq);rewrite Eq in Right;auto|apply Fresh;lia].
- apply FromOld;right;left;exact Head.
- destruct(Paths a Path)as[Was|New];[apply FromOld;right;right;exact Was|exact(Fresh New)].
Qed.
End QbNA.

Module QbNB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import QapC Qcg9 Qar5 Qa9p Qcha Qayl QJ Qaf QG QQ QCa Qpk QaZ QU QN QT QyT QWH QaaK Q28 QaqJ QaM Qat QaB QaX QaC Qa6I QafX Qao QpS Qbz Qfx Qo5 QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ6 QbtM Qbq7 QaPQ QaAy QaL Qo5.
Theorem YgEC {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->Yy0 hp h kinds live vp vn ->
YlP s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,YlP t h next out r sec more ks /\
Ygr t(w2n next)(OutsideInterval(Ygm out)(w2n h)end_)more ks /\
Y7Z hp live kinds next more ks /\YbOa s t hp live kinds more ks.
Proof.
intros M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=InheritedOrFresh(w2n hp)(fun x=>Yauk s live kinds(n2w x))).
assert(Origin:Ygr s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:YPC region<=w2n hp).
{ unfold region;cbn[YPC];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(YaZo _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(Yc2N start s en h hp out root sec live kinds vp vn region M B At H Graph Val Origin Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
assert(Locs:Ya en(strlit "vptr")vp /\Ya en(strlit "vlen")vn).
{ destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(YES _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(YaEa en v Read)as(handle & old & Handle & Cell & ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(YaB p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h /\Ya caller(strlit "root")old /\Ya caller(strlit "vptr")vp /\Ya caller(strlit "vlen")vn /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in Y2g in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBp YCc,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Yn1 _ _ _ _ G)in Step.
destruct(YfjD start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child).
assert(Zone:Ygr before(w2n next)(OutsideInterval(Ygm out)(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Above].
- rewrite n2w_w2n in Was;destruct Was as(oldnode & oldkey & oldlen & WA & WK & WP & WL & WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply YbLP;cbn[YPC];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(Ykkt before endstate h next out r sec more ks ret end_ Hret Rret Pool Zone Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]]|].
destruct Pool as(_ & _ & _ & _ & _ & Apart & Blocks & _).
destruct(YaZ6 before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
assert(Change:Yva(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:Yh8(cells(YLU h next ks more))(fun a=>a=h)).
{ intros a(n & In & Lower & Upper) ->;destruct(Apart n In);lia. }
pose proof(YaVy before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n & k & l & In & K & Pk & Ln & Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right].
Qed.
End QbNB.

Module Qby4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcrA QbNA QbNB QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT.
Lemma Yefs hp row w base bytes:
YCs hp row w ->YV row base bytes ->YA base bytes w ->False.
Proof.
intros(b & n & Low & End & (Header & Keys & Nodes & Ord) & C & _)Seg In.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YA,YS in *;lia.
Qed.

Import QwB.
Lemma Ydlt {F}(s:state 64 F)h hp root sec live kinds row base bytes w:
YjG(w2n hp)live kinds ->
(forall x,YAT s h hp root sec live kinds x ->YCs hp row x) ->
YV row base bytes ->YA base bytes w ->~Yvg live kinds w.
Proof.
intros(Fits & _)Away Seg Word(node & Inside & Bounds).
pose proof(Fits node Inside)as Top.
set(stop:=w2n node+Yde(kinds node)).
assert(Size:8<=Yde(kinds node))by(destruct(kinds node);cbn;lia).
set(pos:=N.min(w2n w)(stop-8)).
assert(At:w2n(n2w pos:word 64)=pos)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold pos;pose proof(w2n_lt w);lia]).
assert(G:YAT s h hp root sec live kinds(n2w pos)).
{ left;exists node;split;[exact Inside|];rewrite At;unfold pos,stop;lia. }
destruct(Away _ G)as(b & n & Low & End & (Header & Keys & Nodes & Ord) & C & _).
unfold YA in Word,C;rewrite At in C;unfold pos,stop in C.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YS in *;unfold YcT in *;lia.
Qed.
End Qby4.

Module QbNC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbP QdK QaS Qhp.
Import QhU Qa2 ProtectedGlobal Qah QQ.
Import finite_map.
Definition Ygqu:=List.map strlit["memzero";"memcpy";"mpt_fail";"node_invalidate";"memeq";"min";"common_prefix_length";"node_new_leaf";"node_new_ext";"node_new_branch";"_create_branch_from_two_leaves";"_insert_into_leaf";"_split_extension";"_mpt_insert_node"].
Definition YjJ4:=fold_left Yp4 Ygqu YK9.
Import QaqJ.
Example mpt_heap_checked:arena_check YjJ4 YCc=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yjf4 {F}:@Y5i YEs F YCc.
Proof.
refine(Yp8 _ Y6U _ _ _ mpt_heap_checked).
exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)Ygqu YK9 YaMd).
Qed.
End QbNC.

Module Qdnw.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import alignment.
Import QzW Qxy QTn Qjd Qajo QaaZ Q89 QoF QEE Qq9 QaUn Qwe Qol QO8 QWH Qat6.
Import QbtN QbtO Qar5 QbhM QOc Qaf.
Import QaIg QaTy QagV Qat QRd Qfk QabW Qaed Qde Qab QaXz Qa7 Qbm4 Qbm3 Qa6I Qakw Qa37 Qayl QaAy Qbek Qbb1 QzX Qad.
Import Qbq8.
Theorem YlvX {F}(start s t:state 64 F)h hp out sec live kinds x y z nib len child ret lo:
let call:=panLang.Call None(strlit "node_new_ext")[x;y;z]in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
YlQ s h hp out sec live kinds ->Ygq live child ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
Ygr s(w2n hp)lo live kinds ->YpB s(w2n hp)lo live kinds nib len ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE & _ & BeE & _).
destruct(YaDP s t _ _ ret E)as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(N:Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")len /\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Cn).
assert(Pe:YlQ entry h hp out sec live kinds)by exact Pool.
destruct(YbSK start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(_ & _ & Old & _).
intros w Small;rewrite(f_equal fst MG:memory t=memory u);exact(Old w Small).
Qed.
Theorem YlgV {F}(start s t:state 64 F)h hp out sec live kinds nib pl br ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1l s ->
YlQ s h hp out sec live kinds ->live br ->
Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->
Ygr s(w2n hp)lo live kinds ->YpB s(w2n hp)lo live kinds nib pl ->
evaluate(Y1l,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in Y1l in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w).
{ intro R;destruct(Yly s t(Var Local(strlit "br"))br ret Z R)as(-> & ->);auto. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(YccE s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
exact(YlvX start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem YlgP {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YanK s ->
YlQ s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Yy0 hp h kinds live vp vn ->
((el-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(ek+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) ->
((rl-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(rk+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->
aligned 3 hp ->Ygr s(w2n hp)lo live kinds ->
YpB s(w2n hp)lo live kinds ek el ->YpB s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(YanK,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof Mem as((_ & Values & _) & _).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48 & D56 & _).
pose proof(YcvR h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in YanK in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y1l,s)=(Some(panSem.Return ret),t))in E.
pose proof(YYy _ _ _ _ _ _ _ _ E)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & Args & L & Run & End & ->).
assert(Enter:QJ.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt)by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))
by(apply YdEx;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))
by(apply YdEx;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn[extra.OPT_MMAP]in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Pc:YlQ callee h hp out sec live kinds)by exact Pool.
assert(I1:Ya1v callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:Ya1v callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:YbBg callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(Yaip el pl Le1);rewrite <-(n2w_w2n pl)at 1;exact(Ya1t s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:YbBg callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(Yaip rl pl Le2);rewrite <-(n2w_w2n pl)at 1;exact(Ya1t s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:Ygr callee(w2n hp)lo live kinds)by exact Paths.
destruct(Yhq7 start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)
as(-> & next & more & ks & P & R & T & G & Up & Old & Frz & PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ & _ & BZ & _).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state)in * end.
assert(Site:reached QG.entry_call start Y1l en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:Ya en(strlit "ek")ek /\Ya en(strlit "pl")pl /\Ya en(strlit "br")hp).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A & Pq & C).
assert(Pen:YlQ en h next out sec more ks)by exact P.
assert(PE:Ygr en(w2n next)lo more ks)by exact PZ.
assert(KE:YpB en(w2n next)lo more ks ek pl).
{ change(YpB z(w2n next)lo more ks ek pl).
apply(YaLQ callee z hp next lo live kinds more ks ek pl HAl G DZ BZ);
[intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(YfjF s _ lo live kinds ek el pl KsE Le1)]. }
intros w Small;etransitivity;[exact(YlgV start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End w ltac:(lia))|exact(Frz w Small)].
Qed.
Theorem Ylhd {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y5S s ->
YlQ s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Yy0 hp h kinds live vp vn ->
aligned 3 hp ->Ygr s(w2n hp)lo live kinds ->
YpB s(w2n hp)lo live kinds ek el ->YpB s(w2n hp)lo live kinds rk rl ->
evaluate(Y5S,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old & _);pose proof KsR as(Incoming & _).
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YNZ(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Q89.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Al:Ya en(strlit "al")el /\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YbcL en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:YlQ after h hp out sec live kinds)by exact(YcFV s after h hp out sec live kinds Mem G Pool).
pose proof(YdXQ s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(YdXQ s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->Ya s k w ->Ya after k w).
{ intros k w Ne W;unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W. }
pose proof(YbSJ s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(YbaU s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(YbaU s after _ _ _ _ _ _ Mem D BE KsR)as RA.
intros w Small;change(memory u w=memory s w);rewrite <-Mem.
apply(YlgP start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);
try(apply Lw;[discriminate 1|assumption]).
- unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(YbQg after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(YbQg after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
- exact Small.
Qed.
End Qdnw.

Module Qdnx.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import alignment.
Import QzW Qxy QTn Qjd Qajo QEE Qq9 QaUn Qwe QO8 QWH Qat6.
Import QbhM QOc Qaf.
Import QaIg QaTy QagV Qat QRd Qfk QabW Qaed Qde QaXz Qa7 Qbm4 Qa37 QzX Qad.
Import Qadu Q1f Qbo7 QbhL QbtO.
Import QadM QAJ QkC Q75 Qfe.
Import QbtP QamR Qm2 Qtq QwB QaAe Qfh QbqT Qakw Qnk Qbb1 Qbek QaAy Qa6I Qbm3 Qar5 QaF QaC Qfx.
Import QbCC QbF4 QbtN QbN QiQ QyN QaY.
Import QaaZ Q89 QoF Qol Qab QU Qayl Qav QEe.
Import Qdnw QbF5 Qbq8.
Theorem YjfU {F}(start s t:state 64 F)h hp out sec live kinds node rk rl ptr len ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->
YaeT s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->
aligned 3 hp ->Ygr s(w2n hp)lo live kinds ->YpB s(w2n hp)lo live kinds rk rl ->
Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->
forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(YbBf s h ptr len hp out sec live kinds)St)as(Pool & V).
destruct(YbBe s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek & el & K & Lk & KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & u & A & _ & At1 & E1 & ->).
pose proof(Yyq s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in *.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v & z & A2 & _ & Site & Run & ->).
pose proof(Yyq a node 40 el v Na Lk A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ls:Ya en(strlit "node")node /\Ya en(strlit "ek")ek /\Ya en(strlit "el")el /\Ya en(strlit "rk")rk /\Ya en(strlit "rl")rl /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & Pv & Ln).
change(evaluate(Seq YTr Y5S,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YTr Y5S)en)in Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Sen:YaeT en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YTr,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-.
rewrite YghB in Probe;apply YaoU in Probe.
destruct(Ya8 _ _ _ _ _ _ _ _ Probe)as(vs & pc & ls & rt & vq & z' & u' & Args & Look & Compare & Tail & ->).
apply YaoU in Tail;rewrite C in Look.
pose proof(YNZ(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock en))z' _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Wl:forall k w,k<>strlit "eq" ->Ya en k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:YaeT entry h ptr len hp out sec live kinds).
{ unfold YaeT,Yo in *;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:Ya entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:Ya entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:Ya entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(YgSA entry u' node ptr len ret WN WPv WL Tail)as(Dt & Bt & Wt).
intros w Small Apart;change(memory u' w=memory s w);assert(Eq:memory entry=memory s)by exact(f_equal fst Obs).
rewrite <-Eq;destruct(classic(memory u' w=memory entry w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;exists node;split;[exact In|];pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp);rewrite Kn in Fit|-*;cbn[Yde]in Fit|-*;
destruct(Wt w Ne)as[->| ->];rewrite Yq by lia;lia.
- destruct(Ycje en mid C Probe)as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D & _ & BE & _).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Pm:YlQ mid h hp out sec live kinds)by(apply(YcFV en mid h hp out sec live kinds Mem G);exact Pool).
intros w Small _;change(memory z w=memory s w);rewrite <-(Mem:memory mid=memory s).
apply(Ylhd start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn);
try(unfold Ya;rewrite Loc;assumption).
+ exact V.
+ exact HAl.
+ exact(YbSJ en mid _ _ _ _ Mem D BE WP).
+ exact(YbaU en mid _ _ _ _ _ _ Mem D BE KsE).
+ exact(YbaU en mid _ _ _ _ _ _ Mem D BE KsR).
+ exact Run.
+ exact Small.
Qed.
Theorem Yjrb {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1v s ->aligned 3 hp ->
Y0S s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->
Ya s(strlit "go")(n2w 0) ->evaluate(Yb1v,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(YqM _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Yb1v,YbnB in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:Ya c(strlit "node")node /\Ya c(strlit "rk")(key+level)%w /\Ya c(strlit "rl")(klen-level)%w /\
Ya c(strlit "vptr")vp /\Ya c(strlit "vlen")vn).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4 & H5).
assert(Sc:YaeT c h vp vn hp out sec live kinds)by(apply(proj2(YbBf c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:Ygr c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:YpB c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(Yaip klen level Le);rewrite <-(n2w_w2n level)at 1.
change(YpB s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(Ya1t s _ lo live kinds key klen(w2n level)HpL Ks Le). }
exact(YjfU start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call).
Qed.
End Qdnx.

Module Qdny.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import alignment.
Import QzW Qxy QTn Qjd Qajo QEE Qq9 QaUn Qwe QO8 QWH Qat6.
Import QbhM QOc Qaf.
Import QaIg QaTy QagV Qat QRd Qfk QabW Qaed Qde QaXz Qa7 Qbm4 Qa37 QzX Qad.
Import Qadu Q1f Qbo7 QbhL QbtO.
Import QadM QAJ QkC Q75 Qfe.
Import QbtP QamR Qm2 Qtq QwB QaAe Qfh QbqT Qakw Qnk Qbb1 Qbek QaAy Qa6I Qbm3 Qar5 QaF QaC Qfx.
Import QbCC QbF4 Qbq8 QbtN QbN QiQ QyN QaY.
Import QaaZ Q89 QoF Qol Qab QU Qayl Qav QEe.
Import QbF5 QmM Qac.
Theorem YjL5 {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1w s ->
Y0S s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->Ya s(strlit "go")(n2w 0) ->
evaluate(Yb1w,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & _ & _)Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(YqM _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Yb1w,YbnB in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hc:Ya callee(strlit "nib")(key+level)%w /\Ya callee(strlit "nlen")(klen-level)%w /\
Ya callee(strlit "vptr")vp /\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
assert(Pc:YlQ callee h hp out sec live kinds)by exact Pool.
destruct(YbSL start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(_ & _ & Old & _).
exact Old.
Qed.
Theorem YhPv {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
Y0S s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->
Ya s(strlit "go")(n2w 0) ->evaluate(YcUt,s)=(None,t) ->forall w,~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _)In Kn Go Run.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yde]in NF;pose proof(w2n_lt hp)as HpL.
unfold YcUt in Run;destruct(Ya3 _ _ _ _ Run)as(u & W1 & Rest);destruct(Ya3 _ _ _ _ Rest)as(u2 & W2 & A3).
destruct(header_store s u(strlit "node")node 160(lv "vptr")vp N Vp W1)as(Lu & Gu & S1).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u(strlit "vlen")vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u u2(strlit "node")node 168(lv "vlen")vn Nu Vu W2)as(Lu2 & Gu2 & S2).
destruct(YcU _ _ _ _ A3)as(rv & Rv & ->).
assert(Nu2:Ya u2(strlit "node")node)by(unfold Ya;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as <-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1 & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ W2)as(D2 & _ & B2 & _).
intros w Outside;change(memory u2 w=memory s w);rewrite S2,S1.
destruct(decide _)as[->|_];[|destruct(decide _)as[->|_];[|reflexivity]].
all:exfalso;apply Outside;exists node;split;[exact In|];rewrite Kn;cbn[Yde];rewrite Yq by lia;lia.
Qed.
Theorem YhOX {F}(s t:state 64 F):
code s=Yi -> evaluate(YcUs,s)=(None,t) ->memory t=memory s.
Proof. intros C Run;exact(f_equal(@memory 64 F)(YIJ YcUs ltac:(vm_compute;reflexivity)s t None C Run)). Qed.
End Qdny.

Module Qdnz.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import alignment.
Import QzW Qxy QTn Qjd Qajo QEE Qq9 QaUn Qwe QO8 QWH Qat6.
Import QbhM QOc Qaf.
Import QaIg QaTy QagV Qat QRd Qfk QabW Qaed Qde QaXz Qa7 Qbm4 Qa37 QzX Qad.
Import Qadu Q1f Qbo7 QbhL QbtO.
Import QadM QAJ QkC Q75 Qfe.
Import QbtP QamR Qm2 Qtq QwB QaAe Qfh QbqT Qakw Qnk Qbb1 Qbek QaAy Qa6I Qbm3 Qar5 QaF QaC Qfx.
Import QbCC QbF4 Qbq8 QbtN QbN QiQ QyN QaY.
Import QaaZ Q89 QoF Qol Qab QU Qayl Qav QEe.
Import QbF5 QmM Qac.
Theorem YiHw {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1s s ->aligned 3 hp ->
Y0S s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->
Ya s(strlit "go")(n2w 0) ->
evaluate(Yb1s,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbBe s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg & sl & K32 & K40 & KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph & _ & _ & Edges & _) & _).
assert(Lc:Ygq live child)by(destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[YGP]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold Yb1s in Run,At.
destruct(YdH _ _ _ _ _ _ Run)as(v1 & u1 & A1 & R1 & ->).
pose proof(Yyq s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in *.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yav;[discriminate|exact N]).
destruct(YdH _ _ _ _ _ _ R1)as(v2 & u2 & A2 & R2 & ->).
pose proof(Yyq a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in *.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya a2 k w)
by(intros k w X Y W;unfold a2,a1;apply Yav;[congruence|apply Yav;[congruence|exact W]]).
pose proof(YIA _ _ _ _ _ _ _ R2)as Ck.
destruct(Yhj _ _ _ _ _ _ _ R2)as(vs & b & ls & sh & pv & z & u3 & Args & Look & Cpl & Rest & ->).
assert(Seg2:Ya a2(strlit "seg")seg)by(unfold a2;apply Yav;[discriminate|apply YaS]).
assert(Sl2:Ya a2(strlit "sl")sl)by apply YaS.
assert(K2:Ya a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:Ya a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:Ya a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code Yi(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite <-C;exact Look).
pose proof(YNZ(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl)as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Q89.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Al:Ya en(strlit "al")sl /\Ya en(strlit "bl")(klen-level)%w)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YbcL en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl)as(pl & -> & B1 & B2).
rewrite(Yaip klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st)in * end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3 & _ & Be3 & _).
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
assert(Pool3:YlQ a3 h hp out sec live kinds)by exact(YcFV s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:Ygr a3(w2n hp)lo live kinds)by exact(YbSJ s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:YpB a3(w2n hp)lo live kinds key klen)by exact(YbaU s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
destruct(bool_decide(pl=sl))eqn:Eq.
- rewrite Yrz in Rest by exact G.
pose proof(YIJ YeBe ltac:(vm_compute;reflexivity)a3 u3 None(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)Rest)as Same.
intros w _;change(memory u3 w=memory s w);rewrite(f_equal(@memory 64 F)Same:memory u3=memory a3),Mem3;reflexivity.
-
assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite Yn1 in Rest by exact G.
unfold YeBf in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(YIA _ _ _ _ _ _ _ Rest)as Ck2.
destruct(Yhj _ _ _ _ _ _ _ Rest)as(vs2 & b2 & ls2 & sh2 & bv & z5 & u5 & Args2 & Look2 & Split & Cont & ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)
by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP Yi(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(Yh guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as <-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:Ya c(strlit "node")node /\Ya c(strlit "rk")(key+level)%w /\Ya c(strlit "rl")(klen-level)%w /\
Ya c(strlit "vptr")vp /\Ya c(strlit "vlen")vn /\Ya c(strlit "pl")pl).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn & Hrk & Hrl & Hvp & Hvn & Hpl).
assert(Pc:YlQ c h hp out sec live kinds)by exact Pool3.
assert(Pac:Ygr c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:YpB c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(Yaip klen level Le);rewrite <-(n2w_w2n level)at 1.
change(YpB a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(Ya1t a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(Yaip klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as <-;exact LtS. }
destruct(Yhq8 start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V
Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1 & more & ks & P1 & Rh1 & G1 & Up1 & Old1 & Q1) & Dz5 & Bz5 & Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e k w)by(intros k w X W;unfold e;apply Yav;[congruence|exact W]).
assert(Br5:Ya e(strlit "br")hp)by apply YaS.
assert(Pe1:YlQ e h hp1 out sec more ks)by exact P1.
assert(Qe1:Ygr e(w2n hp1)lo more ks)by exact Q1.
assert(PlE:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold Ya in PlE;rewrite PlE;reflexivity).
destruct(YdzQ e _ _ _ u5 GE Cont)as(gw & Gw & Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+ destruct(YqM _ _ _ _ _ Rb)as(vs3 & pc3 & ls3 & rt3 & v3 & z6 & Args3 & Look3 & Call3 & ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold YbnB in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
assert(Se:Ya e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn[extra.OPT_MMAP eval lv]in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as <-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in * end.
assert(Hx:Ya c3(strlit "nib")seg /\Ya c3(strlit "nlen")pl /\Ya c3(strlit "child")hp).
{ unfold c3,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1 & X2 & X3).
assert(Pc3:YlQ c3 h hp1 out sec more ks)by exact P1.
destruct(YbSK start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(_ & _ & Old & _).
intros w Small;change(memory z6 w=memory s w);rewrite Old by lia;exact(Mm5 w Small).
+ destruct(YcU _ _ _ _ Rb)as(rv & Rv & ->);exact Mm5.
Qed.
End Qdnz.

Module QdnA.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import alignment.
Import QzW Qxy QTn Qjd Qajo QEE Qq9 QaUn Qwe QO8 QWH Qat6.
Import QbhM QOc Qaf.
Import QaIg QaTy QagV Qat QRd Qfk QabW Qaed Qde QaXz Qa7 Qbm4 Qa37 QzX Qad.
Import Qadu Q1f Qbo7 QbhL QbtO.
Import QadM QAJ QkC Q75 Qfe.
Import QbtP QamR Qm2 Qtq QwB QaAe Qfh QbqT Qakw Qnk Qbb1 Qbek QaAy Qa6I Qbm3 Qar5 QaF QaC Qfx.
Import QbCC QbF4 Qbq8 QbtN QbN QiQ QyN QaY.
Import QaaZ Q89 QoF Qol Qab QU Qayl Qav QEe.
Import Qdnx Qdny Qdnz QbF5.
Theorem Yjns {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1u s ->aligned 3 hp ->
Y0S s h hp out sec live kinds lo key klen level vp vn node ->live node ->Ya s(strlit "go")(n2w 0) ->
evaluate(Yb1u,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool & _ & _ & _ & _ & K & Kl & Lv & Vp & Vn & N & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & Mem & _).
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold Yb1u in Run,At.
destruct(YdH _ _ _ _ _ _ Run)as(vk & u & Ek & Body & ->).
pose proof(Ybc _ _ _(n2w 0)N)as A0;unfold increment in A0.
destruct(YWb s _ _ vk A0 Ek)as(tag & -> & Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=YnA(kinds node)).
{ destruct Mem as((Graph & _) & _);destruct(Graph node In)as(T & _);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->Ya s k0 w ->Ya s1 k0 w)by(intros k0 w X W;unfold s1;apply Yav;[congruence|exact W]).
assert(K1:Ya s1(strlit "k")tag)by apply YaS.
destruct(Ya3 _ _ _ _ Body)as(u1 & Gd & Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))
by(pose proof K1 as K1';unfold Ya in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(YeKn(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(YMq _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(Ya3 _ _ _ _ Rest1)as(u2 & Inv & Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:Y0S s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1 & P2 & P3 & P4 & P5 & _ & _ & _ & _ & _ & _ & P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(YfDq s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2 & Loc2).
assert(W2:forall k0 w,Ya s1 k0 w ->Ya u2 k0 w)by(intros k0 w X;unfold Ya;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:Ya u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:Ya u2(strlit "k")tag)by(apply W2;exact K1).
intros w Small Apart;change(memory u w=memory s w).
assert(Old:memory u2 w=memory s w).
{ destruct(YaHV s1 u2 node C(W1(strlit "node")node ltac:(discriminate)N)Inv)as(_ & Words).
rewrite Words;destruct(decide _)as[Hit|_];[|reflexivity].
exfalso;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In);pose proof(Yoo(kinds node));pose proof(w2n_lt hp);
destruct Hit as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
rewrite <-Old.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1)then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite Yrz in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(Yjrb start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp w Small Apart).
- cbn in Tag;subst tag;rewrite Yn1 in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite Yrz in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(YiHw start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp w Small).
- cbn in Tag;subst tag;rewrite Yn1 in Disp by exact G1.
rewrite Yn1 in Disp by exact G2.
pose proof Pre2 as(_ & _ & _ & _ & _ & _ & Kl2 & Lv2 & _).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen)then n2w 1 else n2w 0)))
by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold Ya in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold YeBc in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+ rewrite Yrz in Disp by exact GL.
exact(YhPv u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp w Apart).
+ rewrite Yn1 in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
apply(f_equal(fun m=>m w)(YhOX u2 u(YN _ _(proj1 M)_ _ AtD)Disp)).
Qed.
Theorem Yh1D {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ya5k s ->aligned 3 hp ->
Y0S s h hp out sec live kinds lo key klen level vp vn node ->Ya s(strlit "go")(n2w 0) ->
evaluate(Ya5k,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N & Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0)then n2w 1 else n2w 0)))
by(pose proof N as N';unfold Ya in N';cbn[eval lv];rewrite N';reflexivity).
unfold Ya5k in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite Yrz in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
intros w Low _;exact(YjL5 start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run w Low).
- rewrite Yn1 in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(Yjns start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End QdnA.

Module QdnB.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import alignment.
Import QzW Qxy QTn Qjd Qajo QEE Qq9 QaUn Qwe QO8 QWH Qat6.
Import QbhM QOc Qaf.
Import QaIg QaTy QagV Qat QRd Qfk QabW Qaed Qde QaXz Qa7 Qbm4 Qa37 QzX Qad.
Import Qadu Q1f Qbo7 QbhL QbtO.
Import QadM QAJ Q75 Qfe.
Import QbtP Qm2 Qtq QwB QaAe Qfh QbqT Qnk Qbb1 Qbek QaAy Qa6I Qbm3 Qar5 QaF Qfx.
Import QbCC QbF4 Qbq8 QbtN QbN QiQ QyN.
Import QaaZ Q89 QoF Qol Qab QU Qayl Qav QEe.
Import QbF5 QamR Qeq QkC QhB QafX QaY QaC Qbd Qakw Qdf.

Import Qa9p QdnA QmM Qac.
Theorem Yjgp {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node slot res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1x s ->
Yb1t s h hp out sec live kinds lo key klen level vp vn node slot res ->
evaluate(Yb1x,s)=(None,t) ->
forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B At(Pre & Sl & Rs & Lr & Cur)Run.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
unfold Yb1x in Run,At.
destruct(YdH _ _ _ _ _ _ Run)as(v1 & u1 & E1 & R1 & ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(YdH _ _ _ _ _ _ R1)as(v2 & u2 & E2 & R2 & ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(YdH _ _ _ _ _ _ R2)as(v3 & u3 & E3 & R3 & ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(YdH _ _ _ _ _ _ R3)as(v4 & u4 & E4 & R4 & ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(Ya3 _ _ _ _ R4)as(s5 & Ga & Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(QaHm.assigned_value _ _ _ _ Ga)as(vg & Eg & ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->
Ya s k w ->Ya(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply Yav;[congruence|apply Yav;[congruence|apply Yav;[congruence|apply Yav;[congruence|apply Yav;[congruence|exact W]]]]]. }
assert(Pre5:Y0S(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))
h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with Y0S ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in * end.
assert(Go5:Ya s5(strlit "go")(n2w 0))by apply YaS.
destruct(Ya3 _ _ _ _ Rest)as(s6 & Ch & Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:YbIu Ya5k=true)by(vm_compute;reflexivity).
destruct(YgLp start s5 Ya5k hp M B Site AtC(proj1 Pool))as(HAl & _).
destruct(YfDr start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)
as(hp' & more & ks & r & P6 & Q6 & G6 & U6 & O6 & R6 & L6 & Fr & Kp & Chs).
destruct(Ya3 _ _ _ _ Tail)as(s7 & Wp & Rot).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blk & _).
assert(Par:slot<>n2w 0 ->exists parent,more parent /\Ych8 ks parent slot /\r<>parent).
{ intros Nz;destruct Cur as[Z|(par & Ip & Cs & Np)];[contradiction|].
destruct(O6 par Ip)as(Mp & Kq);exists par;split;[exact Mp|split;[unfold Ych8 in *;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(Yoo(kinds par));lia. }
assert(Sl6:Ya s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:Ya s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(Yhsf s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
intros w Small Apart.
assert(Same6:memory s6 w=memory s w)by(exact(Yh1D start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch w Small Apart)).
assert(Same7:memory s7 w=memory s6 w).
{ destruct(classic(memory s7 w=memory s6 w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;destruct(Cells w Ne)as(n & In & L & R);destruct(U6 n In)as[Was|Above];[|lia].
exists n;destruct(O6 n Was)as(_ & Eq);rewrite Eq in R;auto. }
lazymatch type of Rot with evaluate(_,_)=(None,?last)=>change(memory last w=memory s w);
pose proof(YIJ Y8Z ltac:(vm_compute;reflexivity)s7 last None
(eq_trans(evaluate_code_invariant _ _ _ _ Wp)(eq_trans(evaluate_code_invariant _ _ _ _ Ch)(YN _ _(proj1 M)_ _ AtC)))Rot)as Eq;
rewrite(f_equal(@memory 64 F)Eq:memory last=memory s7),Same7;exact Same6 end.
Qed.
Theorem Yjgn {F}(start:state 64 F)h out sec lo key klen vp vn:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds level node slot res,reached QG.entry_call start(While Yff Yeq)s ->
Yb1t s h hp out sec live kinds lo key klen level vp vn node slot res ->Ya s(strlit "go")(n2w 1) ->
evaluate(While Yff Yeq,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds level node slot res At Inv Go E w Small Apart.
assert(G:eval s Yff=Some(ValWord(n2w 1)))by(cbn[Yff Yyv eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yeq,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yeq eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yeq(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite YgbS in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
pose proof(Yjgp start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row' w Small Apart)as Same.
destruct(YgbH start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')
as[Done|(hp' & more & ks & n' & sl' & lv' & rs' & Inv' & Gr & Go')].
+ pose proof Done as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Gz).
assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(cbn[Yff Yyv eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exact Same.
+ assert(Next:reached QG.entry_call start(While Yff Yeq)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
change(memory u w=memory s w)in Same;rewrite <-Same;apply(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E w).
* destruct Gr as(Rise & _);lia.
* intros(n & In & L & R);destruct Gr as(_ & Old & Born);destruct(Born n In)as[Was|Above];[|lia].
apply Apart;exists n;destruct(Old n Was)as(_ & Eq);rewrite Eq in R;auto.
Qed.
End QdnB.

Module QdnC.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import alignment.
Import QzW Qxy QTn Qjd Qajo QEE Qq9 QaUn Qwe QO8 QWH Qat6.
Import QbhM QOc Qaf.
Import QaIg QaTy QagV Qat QRd Qfk QabW Qaed Qde QaXz Qa7 Qbm4 Qa37 QzX Qad.
Import Qadu Q1f Qbo7 QbhL QbtO.
Import QadM QAJ Q75 Qfe.
Import QbtP Qm2 Qtq QwB QaAe Qfh QbqT Qnk Qbb1 Qbek QaAy Qa6I Qbm3 Qar5 QaF Qfx.
Import QbCC QbF4 Qbq8 QbtN QbN QiQ QyN.
Import QaaZ Q89 QoF Qol Qab QU Qayl Qav QEe.
Import QbF5 QamR Qeq QkC QhB QafX QaY QaC Qbd Qakw Qdf.

Import Qa9p QdnB QapC QaAy QaaK QaqJ Q28 QOW QZ.
Import QaNL QaX Qfk.
 
Theorem YjfO {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Y0S s h hp out sec live kinds lo key klen level vp vn node ->
evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold YaBW,YaBT in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
unfold Yanw in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yff Yeq,entry))as[[o|]u]eqn:Loop.
- injection Run as -> _;exact(False_rect _(YfQ(While Yff Yeq)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->Ya s k w ->Ya entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply Yav;[congruence|apply Yav;[congruence|apply Yav;[congruence|exact W]]]. }
assert(Inv:Yb1t entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply Yav;[discriminate|apply YaS].
- unfold entry;apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]].
- now left.
- now left. }
assert(Go:Ya entry(strlit "go")(n2w 1))by(unfold entry;apply YaS).
destruct(YgbG start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop)
as(hp' & more & ks & r & P & Q & Gr & R & L & _).
destruct(Yly u _(Var Local(strlit "result"))r ret R Run)as(-> & ->).
exact(Yjgn start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop).
Qed.
Theorem YjfP {F}(start s t:state 64 F)h hp out node sec live kinds key len vp vn region:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCc s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->YlP s h hp out node sec live kinds ->
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->
Ygr s(w2n hp)region live kinds ->YPC region<=w2n key ->aligned 3 key ->YaBo s(w2n hp)live kinds key len ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Yy0 hp h kinds live vp vn ->
evaluate(YCc,s)=(None,t) ->
forall w,w2n w<w2n hp ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp & Out & Room & Low & Above & Apart & Blocks & Floor & Mem & Handle & Valid & SP & PA).
destruct Handle as(_ & Sec).
destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Hw:Ya entry(strlit "node")node /\Ya entry(strlit "key")key /\Ya entry(strlit "klen")len /\
Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "vptr")vp /\Ya entry(strlit "vlen")vn).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N & K & Kl & Lv & Vp & Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1 & _)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:Y0S entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply YbLP;exact(YeLe key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
exact(YjfO start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run).
Qed.
End QdnC.

Module QcWq.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QUO QbfB QwB Qat6.
Import Qbec.
Import QOc QbyH QaaK.
Import alignment.
Import QWH QO8 QYC QEf.
Import QapC Qad QzX QaAy Qayl Qbb1 Qbq7 QaPQ.
Theorem Yg5g {F}(start st before:state 64 F)h hp bytes:
(forall hashed,40<=2*key_words hashed bytes) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")h ->Yo st hp ->Ya st(strlit "klen")bytes ->
child_run setter_body st Yapc before ->
exists next,Yo before next /\w2n hp+40<=w2n next /\aligned 3 next.
Proof.
intros Size M B Site Hm Hp Klen Edge.
destruct(YaYG start st M B Site)as(base & n & Ptr & Lim & K & Fit);unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
unfold Ya in K,Klen;rewrite Klen in K;injection K as <-.
destruct(YcEh entry z hp bytes val C Hp Lim En Fit Exec)
as(hashed & More & (_ & Next & _ & _) & _).
exists(Yaa hp(n2w(2*key_words hashed bytes)));split;[exact Next|split;[|apply aligned_align]].
specialize(Size hashed).
lia.
Qed.
End QcWq.

Module QbND.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import QapC Qcg9 Qar5 Qa9p Qcha Qayl QJ Qaf QG QQ QCa Qpk QaZ QU QN QT QyT QWH QaaK Q28 QaqJ QaM Qat QaB QaX QaC Qa6I QafX Qao QpS Qbz Qfx Qo5 QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QbNC QhU Qad QdnC QcEg QcWq QQ6 QO8.
Theorem YgEB {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret bytes:
(bytes=n2w 20 \/bytes=n2w 32) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->Yy0 hp h kinds live vp vn ->
YlP s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)end_)live kinds ->
Ya s(strlit "klen")bytes ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next,Yo t next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,Ygm out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros Width M B At H P L Pnz Lnz Val Graph Gap Room Paths Klen Run.
set(region:=OutsideInterval(Ygm out)(w2n h)end_)in *.
assert(Fit:YPC region<=w2n hp).
{ unfold region;cbn[YPC];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(YaZo _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(Yg5g start s en h hp bytes ltac:(destruct Width as[->| ->];intros[];vm_compute;discriminate || reflexivity)M B At H(proj1 Graph)Klen Edge)as(next0 & Ptr0 & Room0 & AlTop).
pose proof Graph as(_ & Hash & _ & Above & _).
pose proof(Ye6H start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold Ygm in Above;lia)Edge)as Older.
destruct(Yc2N start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
pose proof(proj1 Data)as Ptr1;unfold Yo in Ptr0,Ptr1;rewrite Ptr1 in Ptr0;injection Ptr0 as <-.
assert(Locs:Ya en(strlit "vptr")vp /\Ya en(strlit "vlen")vn).
{ destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(YES _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(YaEa en v Read)as(handle & old & Handle & Cell & ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(YaB p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h /\Ya caller(strlit "root")old /\Ya caller(strlit "vptr")vp /\Ya caller(strlit "vlen")vn /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in Y2g in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBp YCc,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Yn1 _ _ _ _ G)in Step.
destruct(YfjD start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child).
pose proof(YjfP start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as Outside.
destruct(YaZ6 before endstate h r ret Hret Rret Store)as(Globals & _ & Writes).
destruct(Yjf4 caller before None(path_mapped _ _ _ _ M Visit)(ex_intro _ top(conj Ptr1 AlTop))Step Logic.I)as(top2 & H2 & Al2).
pose proof(proj1 Pool)as PoolHp;unfold Yo in PoolHp;rewrite PoolHp in H2;injection H2 as <-.
exists next;split;[unfold Yo;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=Some(ValWord next));rewrite Globals;exact(proj1 Pool)|split;[exact Al2|split;[lia|]]].
intros w Lo Hi Away Clear;change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite Outside by(first[lia|exact Clear]);exact(Older w Lo Hi).
Qed.


Theorem YgEx {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->Yy0 hp h kinds live vp vn ->
YlP s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)end_)live kinds ->
Ya s(strlit "klen")(n2w 20) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next,Yo t next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,Ygm out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
exact(YgEB start s t h hp out root sec live kinds vp vn end_ ret(n2w 20)(or_introl eq_refl)).
Qed.
End QbND.

Module Qb2u.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Theorem YlDb {F}(s t:state 64 F)h hp next out root r sec live kinds more ks p ret:
YlP s h hp out root sec live kinds ->YlP t h next out r sec more ks ->
Y7Z hp live kinds next more ks ->YbOa s t hp live kinds more ks ->
aligned 3 next ->w2n hp+24<=w2n next ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
(forall w,Ygm out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yvg live kinds w ->memory t w=memory s w) ->
forall row,YaM s hp row ->Ygm out<=w2n(Yv row) ->
(forall w,YAT s h hp root sec live kinds w ->YCs hp row w) ->
YaM t next row /\forall w,YAT t h next r sec more ks w ->YCs next row w.
Proof.
intros G End Grow Origin AlEnd Space Run Words row Row Early Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);split.
- apply(YbN6 s t hp row next Row(proj1 Grow)D Byte).
intros b n w Seg C;destruct(YaoK s hp row b n w(proj1 Row)Seg C)as(Low & High).
assert(Off:~YAT s h hp root sec live kinds w)by(intro It;exact(Yefs hp row w b n(Away w It)Seg C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydlt s h hp root sec live kinds row b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Seg|exact C]].
- apply(YgbX s t h hp next out root r sec live kinds more ks row hp(proj1 Row)ltac:(pose proof G as(_ & _ & Hroom & Floor & _);unfold Ygm in Floor;change(w2n YF)with 2701132496 in Floor;lia) (N.le_refl _)ltac:(lia)AlEnd End Grow Origin Away).
Qed.
End Qb2u.

Module Qb2v.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import QapC Qcg9 Qar5 Qa9p Qcha Qayl QJ Qaf QG QQ QCa Qpk QaZ QU QN QT QyT QWH QaaK Q28 QaqJ QaM Qat QaB QaX QaC Qa6I QafX Qao QpS Qbz Qfx Qo5 QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaeo QbfP QcB.
Import QcEg QQ6 QO8.
Import lemmas.
Import QcWq Qad QbtM Qbq7 QaPQ QaAy.
Theorem YlUo {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:
Ya s(strlit "klen")(n2w 20) ->
Ygm out<=low ->low<=w2n hp ->
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")(n2w 0) ->Ya s(strlit "vlen")(n2w 0) ->
YlP s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
Ygr s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,YlP t h next out r sec more ks /\
Ygr t(w2n next)(OutsideInterval low(w2n h)end_)more ks /\
Y7Z hp live kinds next more ks /\w2n hp+40<=w2n next /\YbOa s t hp live kinds more ks /\
forall w,Ygm out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yvg live kinds w ->memory t w=memory s w.
Proof.
intros Klen FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=InheritedOrFresh(w2n hp)(fun x=>Yauk s live kinds(n2w x))).
assert(Origin:Ygr s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:YPC region<=w2n hp).
{ unfold region;cbn[YPC];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(YaZo _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(Yg5g start s en h hp(n2w 20)ltac:(intros[];vm_compute;discriminate || reflexivity)M B At H(proj1 Graph)Klen Edge)as(top0 & Top0 & Big & Al0).
pose proof Graph as(_ & Hash & _ & Above & _).
pose proof(Ye6H start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold Ygm in Above;lia)Edge)as Older.
destruct(Yc2N start s en h hp out root sec live kinds(n2w 0) (n2w 0)region M B At H Graph(YdfP hp h kinds live)Origin Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
pose proof(proj1 Data)as Top1;unfold Yo in Top0,Top1;rewrite Top1 in Top0;injection Top0 as <-.
assert(Locs:Ya en(strlit "vptr")(n2w 0) /\Ya en(strlit "vlen")(n2w 0)).
{ destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(YES _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(YaEa en v Read)as(handle & old & Handle & Cell & ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(YaB p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h /\Ya caller(strlit "root")old /\Ya caller(strlit "vptr")(n2w 0) /\Ya caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in Y2g in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBp YCc,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Yrz _ _ _ _ G)in Step.
destruct(YhqB start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia)Fresh Al Buf Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child & Outside).
assert(Zone:Ygr before(w2n next)(OutsideInterval low(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Newer].
- rewrite n2w_w2n in Was;destruct Was as(oldnode & oldkey & oldlen & WA & WK & WP & WL & WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply YbLP;cbn[YPC];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(YdN4 before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool Zone Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ split;[lia|]. split.
2:{ intros w Lo Hi Away Clear;destruct(YaZ6 before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite(Outside w ltac:(lia)Clear);exact(Older w Lo Hi). }
destruct Pool as(_ & _ & _ & _ & _ & Apart & Blocks & _).
destruct(YaZ6 before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
assert(Change:Yva(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:Yh8(cells(YLU h next ks more))(fun a=>a=h)).
{ intros a(n & In & Lower & Upper) ->;destruct(Apart n In);lia. }
pose proof(YaVy before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n & k & l & In & K & Pk & Ln & Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right]. }

split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End Qb2v.

Module Qchj.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcm QbO QfC Qf1 Qcu Qax QaS QQ QJ QU QN QT Qbo8 Qam.
Open Scope N_scope.
Local Abbreviation setter:=(Yh guestFn_mpt_set).
Local Example marked_setter:YjK[]setter=true /\YhO setter=true /\excludes_site YlV Yl9 setter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ye18 {F}(s t:state 64 F)args body ls rt ret low:
code s=Yi ->YaG low(globals s) ->QJ.entry_call s(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaG low(globals t).
Proof.
intros C Init(vs & _ & Lookup & _)Run.
pose proof(Yai _ _ _ _ _ _ _ _ _ C ProofBatch0064.Qbo8.setter_decl Lookup)as ->.
destruct marked_setter as(K & Pure & No).
exact(Yhk setter(set_locals ls(dec_clock s))t low ret C K Pure No Init Run).
Qed.
End Qchj.

Module Qb2w.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QQ Qchj QDv QbO QcA QiB QaN Qcu Qao QJ Qaf QG QU QN QT Qpk.
Open Scope N_scope.
Theorem YgMf {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->Yf4 t.
Proof.
intros M B At Run;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(eq_trans(YOq _ _ _ _ At)B)as Bs.
pose proof(YdWN start s setter_body M B eq_refl At)as Init.
destruct Qchj.marked_setter as(Marks & Pure & _).
assert(Rel:YWD setter_body s 0).
{ apply(Yal0 setter_body s C Marks);intros lower Old key sh tail st Visit Low.
exact(YakR setter_body s lower C Bs Old Init Pure _ st Visit eq_refl Low). }
exact(Yvw setter_body s 0 C Bs Rel(setter_body,s)(reached_root _ _)Pure _ t Run Logic.I(N.le_0_l _)Init).
Qed.
End Qb2w.

Module Qb9a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Import Qb2u Qb2v Qb2w QcB.
Theorem Yfms {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\Yy0 hp h kinds live vp vn)) ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,YlP t h next out r sec more ks /\
Ygr t(w2n next)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))more ks /\
Y7Z hp live kinds next more ks /\YbOa s t hp live kinds more ks /\
(forall w,Ygm out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yvg live kinds w ->memory t w=memory s w) /\
forall row,YaM s hp row ->Ygm out<=w2n(Yv row) ->
(forall w,YAT s h hp root sec live kinds w ->YCs hp row w) ->
YaM t next row /\forall w,YAT t h next r sec more ks w ->YCs next row w.
Proof.
intros M B Sites At H P L K Cases G Paths Run;pose proof G as(Hp & _ & Room & Floor & _).
assert(Answer:exists next r more ks,YlP t h next out r sec more ks /\
Ygr t(w2n next)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))more ks /\
Y7Z hp live kinds next more ks /\w2n hp+40<=w2n next /\YbOa s t hp live kinds more ks /\
forall w,Ygm out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yvg live kinds w ->memory t w=memory s w).
{ destruct Cases as[(-> & ->)|(PN & LN & Val)].
- exact(YlUo start s t h hp out root sec live kinds(w2n h+16)ret _ K(N.le_refl _)ltac:(lia)M B Sites At H P L G ltac:(lia)Room Paths Run).
- destruct(YgEC start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths Run)as(next & r & more & ks & End & Zone & Grow & Origin).
destruct(YgEx start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths K Run)as(top & Ht & Al & Size & Words).
pose proof(proj1 End)as Final;unfold Yo in Ht,Final;rewrite Final in Ht;injection Ht as <-.
exists next,r,more,ks;exact(conj End(conj Zone(conj Grow(conj Size(conj Origin Words))))). }
destruct Answer as(next & r & more & ks & End & Zone & Grow & Size & Origin & Words).
destruct(YgMf start s t ret M B At Run)as(top & Ht & _ & _ & Al).
pose proof(proj1 End)as Final;unfold Yo in Final;rewrite Final in Ht;injection Ht as <-.
exists next,r,more,ks;split;[exact End|split;[exact Zone|split;[exact Grow|split;[exact Origin|split;[exact Words|]]]]].
exact(YlDb s t h hp next out root r sec live kinds more ks setter_body ret G End Grow Origin Al ltac:(lia)Run Words).
Qed.
End Qb9a.

Module QcrB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qayl QbfQ QbW7 Qa6J QbjA QaQp Qbjy Qcg7 Qb87 Qdj Qan QiO Qchd QaOy Qar5 QOc QapC QaQo QaQq Qcd QyT.
Local Opaque evaluate Yi.
Theorem Yeaf {F}(s t last:state 64 F)cache h hp out root sec row live kinds region key a als art val xs body ls rt ret:
code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->
Yv row=cache ->Yas row=20 ->YaM s hp row ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)region live kinds ->
(forall w,YAT s h hp root sec live kinds w ->YCs hp row w) ->
w2n out+32<=w2n cache ->
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->
QJ.entry_call bound(strlit "encode_account")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\YaM last(Yaa hp(n2w 128))row /\
YlP last h(Yaa hp(n2w 128))out root sec live kinds /\Ygr last(w2n(Yaa hp(n2w 128)))region live kinds /\
(forall w,YAT last h(Yaa hp(n2w 128))root sec live kinds w ->YCs(Yaa hp(n2w 128))row w) /\
exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\Yy0(Yaa hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Addr Size Row G Paths Apart Early Alloc Run bound Arg Enter Enc.
destruct(Yeag s t last h hp out root sec live kinds key a als art val xs body ls rt ret region
C Lim Al G Paths Alloc Run Arg Enter Enc)as(Ptr & Graph & Zone & Payload).
destruct(Ydi s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0064.Qbjy.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(YdK(set_locals als(dec_clock s))t _ val C Narg Run)
as(old & Hp & Grow & _ & V & Mem & Glob).
rewrite Ptr in V;injection V as <-.
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydi bound _ xs body ls rt _ _ _ 4%nat _ _ Cb Enter ProofBatch0064.Qbjy.account_decl eq_refl Arg)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (key,val))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[rewrite Ptr in Ev;injection Ev as <-|contradiction].
assert(Hash:FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord out)).
{ unfold bound;cbn[set_var set_locals globals];rewrite Glob,FLOOKUP_UPDATE;exact(proj1(proj2 G)). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n Yy+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(Ye1I(set_locals ls(dec_clock bound))last hp ret Cb Dst Room
ltac:(intros ptr Found;change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr))in Found;rewrite Hash in Found;injection Found as <-;pose proof(w2n_lt cache);lia)Enc)as(buf & Buf & _ & Words).
change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord buf))in Buf;rewrite Hash in Buf;injection Buf as <-.
assert(Old:forall w,w2n out+32<=w2n w ->w2n w+8<=w2n hp ->memory last w=memory s w).
{ intros w L R;rewrite Words by(first[left;lia|right;lia]);exact(f_equal(fun m=>m w)Mem). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Enc)as(D2 & _ & Byte2 & _).
pose proof(Grow Lim)as Rise.
split;[exact Ptr|split;[|split;[exact Graph|split;[exact Zone|split;[|exact Payload]]]]].
- apply(YbN6 s last hp row(Yaa hp(n2w 128))Row ltac:(lia) (eq_trans D2 D)(eq_trans Byte2 Byte)).
intros b n w Seg Cell;destruct(YaoK s hp row b n w(proj1 Row)Seg Cell);apply Old;rewrite ?Addr in *;lia.
- intros w In;apply(YcH6 hp(Yaa hp(n2w 128))row w ltac:(lia)),Apart.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
refine(YdUk s last h hp _ root sec live kinds Blocks _ w In).
intros x Cell;destruct(YdxD s h hp out root sec live kinds x G Al(or_introl Cell));apply Old;unfold Ygm in *;lia.
Qed.
End QcrB.

Module QbjB.
Import QyT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbrc Qbwd Qa9q Qby1 QtX QbNz Qan Qdj QbG Qai QaOy Qar5 QOc QapC QaQo QaQq QaQp Qbo6 Qam.
Import QcEw.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YRr {F}(s:state 64 F)cache roots(upper:word 64)h out sec:Prop:=
exists hp r peer root live kinds,Yv r=cache /\Yv peer=roots /\Yas r=20 /\Yas peer=20 /\Yat(YV peer)r /\
YaM s hp r /\YaM s hp peer /\YlP s h hp out root sec live kinds /\
Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\
forall w,YAT s h hp root sec live kinds w ->YCs hp r w /\YCs hp peer w.
Theorem Yh8k {F}(start en s t:state 64 F)cache roots(upper:word 64)protect site args pc ls rt ret ws hp lo hi:
w2n upper<=w2n cache ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->Ypl en ws hi s ->
YyT cache roots protect s ->reached replay en site s ->YJ site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out,ret=ValWord h /\FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YRr t cache roots upper h out(n2w 1).
Proof.
intros U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
(fence & row & peer & Ptr & Bound & A & D & Z & Sz & Row & Peer & Apart & _)At Here Enter Run.
destruct(YfGA start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & Nodes & Rows).
assert(Low:w2n upper<=w2n fence).
{ rewrite <-A in U;destruct(proj1 Row)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
destruct(YdPb start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)
as(h2 & scratch & rr & ll & ks & V & _ & _ & _ & Rise & _).
rewrite Value in V;injection V as <-.
destruct(Rows row Row)as(New & Away);destruct(Rows peer Peer)as(Next & Fresh).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(Yaa h(n2w 16)),row,peer,root,live,kinds;split;[exact A|];split;[exact D|];split;[exact Z|];split;[exact Sz|];split;[exact Apart|];split;[exact New|split;[exact Next|split;[exact Graph|split;[exact Paths|split;[lia|split;[intros n In;specialize(Nodes n In);lia|auto]]]]]].
Qed.
End QbjB.

Module QbW9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qayl QbfQ QbW7 Qa6J QbjA QaQp Qbjy Qcg7 Qb87 Qdj Qan QiO Qchd QaOy Qar5 QOc QapC QaQo QaQq Qcd QyT.
Local Opaque evaluate Yi.
Import QcrB QbjB.
Definition Yazv {F}(s:state 64 F)cache roots(upper:word 64)h out sec hp r peer root live kinds:Prop:=
Yv r=cache /\Yv peer=roots /\Yas r=20 /\Yas peer=20 /\Yat(YV peer)r /\
YaM s hp r /\YaM s hp peer /\YlP s h hp out root sec live kinds /\
Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\
forall w,YAT s h hp root sec live kinds w ->YCs hp r w /\YCs hp peer w.
Theorem YfpJ {F}(s t last:state 64 F)cache roots upper h hp out root sec row peer live kinds key a als art val xs body ls rt ret:
code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->
Yv row=cache ->Yv peer=roots ->Yas row=20 ->Yas peer=20 ->Yat(YV peer)row ->YaM s hp row ->YaM s hp peer ->
w2n(upper:word 64)<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds ->
(forall w,YAT s h hp root sec live kinds w ->YCs hp row w /\YCs hp peer w) ->
w2n out+32<=w2n cache ->w2n out+32<=w2n roots ->
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->
QJ.entry_call bound(strlit "encode_account")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\Yazv last cache roots upper h out sec(Yaa hp(n2w 128))row peer root live kinds /\
exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\Yy0(Yaa hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al A B Z Sz AD R Q Base Nodes G Paths Apart Cmin Rmin Alloc Run bound Arg Enter Enc.
destruct(Yeaf s t last cache h hp out root sec row live kinds _ key a als art val xs body ls rt ret C Lim Al A Z R G Paths
(fun w In=>proj1(Apart w In))Cmin Alloc Run Arg Enter Enc)as(Ptr & New & Graph & Zone & Sep & Payload).
destruct(Yeaf s t last roots h hp out root sec peer live kinds _ key a als art val xs body ls rt ret C Lim Al B Sz Q G Paths
(fun w In=>proj2(Apart w In))Rmin Alloc Run Arg Enter Enc)as(_ & Updated & _ & _ & Away & _).
split;[exact Ptr|split;[|exact Payload]].
unfold Yazv;split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Updated|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;exact(conj(Sep w In)(Away w In)).
Qed.
End QbW9.

Module QcrC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Import Qb2u Qb2v Qb2w QcB.
Import Qb9a QbW9 QbjB.
Theorem Yhvr {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\Yy0 hp h kinds live vp vn)) ->
Ygm out<=w2n cache ->Ygm out<=w2n roots ->Yazv s cache roots upper h out sec hp row peer root live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
YRr t cache roots upper h out sec /\
forall w,Ygm out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor(A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart)Run.
destruct(Yfms start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin & Words & Fr).
destruct(Fr row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In)))as(New & Left).
destruct(Fr peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In)))as(Peer & Right).
pose proof G as(_ & _ & Room & _).
split.
- exists next,row,peer,r,more,ks;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact End|split;[exact Zone|split;[exact Base|split;[|intros w In;exact(conj(Left w In)(Right w In))]]]]]]]]]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End QcrC.

Module Qchk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaK9 QbfN QbW8.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition marker(p:prog 64):=match p with
|Seq(Assign Local i(Const n)) (Seq(While _(DecCall k _ _ _ _))_)=>bool_decide(k=strlit "s2")
|_=>false end.
Local Definition make(p:prog 64):=match p with
|DecCall key One f _ _=>bool_decide(key=strlit "state_mpt") &&bool_decide(f=strlit "mpt_from_witness")|_=>false end.
Local Definition parent(p:prog 64):=match p with
|Seq l r|If _ l r=>negb(marker l||marker r)
|While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(marker b)
|DecCall _ _ _ _ b=>negb(marker b)||make p
|_=>true end.
Local Example parents_checked:marker account_tail=true /\ marker replay=false /\forallb parent(subs replay)=true /\
List.filter make(subs replay)=[Y2z].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfmB {F}(en caller:state 64 F):
lreach replay en account_tail caller -> exists s,lreach replay en Y2z s /\lchild Y2z s account_tail caller.
Proof.
intros Path;remember account_tail as target eqn:T in Path.
destruct parents_checked as(M & Root & Check & Unique).
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
exists s;assert(Good:make p=true).
{ pose proof(proj1(forallb_forall _ _)Check p(lreach_sub _ _ _ _ Prior))as E.
remember account_tail as tgt eqn:Target in Edge;assert(H:marker tgt=true)by congruence.
destruct Edge;cbn[parent]in E;try rewrite H in E;try discriminate;try congruence.
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];congruence].
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];destruct(negb _)in H;congruence].
cbn[negb orb]in E;exact E. }
assert(In:List.In p(List.filter make(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact Good]).
rewrite Unique in In;destruct In as[<-|[]];auto.
Qed.
End Qchk.

Module QbJp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qchk QaK9 QbjB QaBi QapC Qae Qar5 QyT QaQo QaQq Qcd Qar Qac Qan Qdj QbG Qai QtX QapX Qad QJ Qaf Qa3 QQ QG QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbjB.
Lemma YaL2 {F}(s t:state 64 F)cache roots upper h out sec:
Yl t=Yl s ->YRr s cache roots upper h out sec ->YRr t cache roots upper h out sec.
Proof.
intros Frame(hp & row & peer & root & live & kinds & A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
exists hp,row,peer,root,live,kinds;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(YhL s t hp row Frame R)|split;[exact(YhL s t hp peer Frame Q)|]]]]]]].
change(YlP(Yl t)h hp out root sec live kinds /\Ygr(Yl t)(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\forall w,YAT(Yl t)h hp root sec live kinds w ->YCs hp row w /\YCs hp peer w).
rewrite Frame;exact(conj G(conj Paths(conj Base(conj Nodes Apart)))).
Qed.
Theorem Yfmz {F}(start en s:state 64 F)cache roots upper ws lo hi protect:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n upper<=w2n cache ->w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->lreach replay en account_tail s ->
(forall caller,lreach replay en Y2z caller ->clock s<clock caller ->Ypl en ws hi caller /\YyT cache roots protect caller) ->
exists h out,Ya s(strlit "state_mpt")h /\FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\YRr s cache roots upper h out(n2w 1).
Proof.
intros M B P S Outer U Floor Space H Lim Fit Hi Ws Layout Visit Hist.
destruct(YfmB en s Visit)as(caller & Earlier & Edge).
let args:=eval vm_compute in(match Y2z with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;
inversion Edge;subst;
match goal with Enter:QJ.entry_call caller _ _ ?pc ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>
assert(Time:clock t<clock caller)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_locals]in *;lia);
destruct(Hist caller Earlier Time)as(Reg & Pair);
destruct(Yh8k start en caller t cache roots upper protect Y2z args pc ls rt ret ws cache lo hi
U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair(Yac _ _ _ _ Earlier)(conj eq_refl eq_refl)Enter Run)as(h & out & -> & Hash & Own)end.
exists h,out;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Hash|apply(YaL2 u);[reflexivity|exact Own]]].
Qed.
End QbJp.

Module QcWr.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Import Qb2u Qb2v Qb2w QcB.
Import Qb9a QbW9 QbjB.
Import QcrC Qblf QlG QbJp.
Theorem Yfmr {F}(start caller last:state 64 F)args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e /\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e /\eval caller e=Some(ValWord vn)) ->
Ya caller(strlit "state_mpt")h ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\Yy0 hp h kinds live vp vn)) ->
Ygm out<=w2n cache ->Ygm out<=w2n roots ->Yazv caller cache roots upper h out sec hp row peer root live kinds ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
YRr last cache roots upper h out sec /\forall w,Ygm out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2(ep & Arg3 & E3) (el & Arg4 & E4)H Cases Cmin Rmin Contents Enter Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ydi caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg0)as(handle & -> & Handle & Hm).
destruct(Ydi caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg2)as(len & _ & Size & K).
destruct(Ydi caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg3)as(ptr & _ & Ptr & P).
destruct(Ydi caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg4)as(value & _ & Len & L).
change(Ya caller(strlit "state_mpt")handle)in Handle;unfold Ya in Handle,H;rewrite H in Handle;injection Handle as <-.
injection Size as <-;rewrite E3 in Ptr;injection Ptr as <-;rewrite E4 in Len;injection Len as <-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
assert(Input:Yazv st cache roots upper h out sec hp row peer root live kinds).
{ unfold Yazv;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(YhL caller st hp row eq_refl R)|split;[exact(YhL caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(Yhvr start st last h hp out root sec live kinds vp vn ret cache roots upper row peer M B Sites
(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter))Hm P L K Cases Cmin Rmin Input Run).
Qed.
End QcWr.

Module QdnD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Import Qb2u Qb2v Qb2w QcB.
Import Qb9a QbW9 QbjB.
Import QcrC Qblf QlG QbJp.
Import QcWr QaK9.
Import QgM.
Theorem Yhui {F}(start caller last:state 64 F)cache roots upper h out sec:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start YbBC caller ->
Ya caller(strlit "state_mpt")h ->Ygm out<=w2n cache ->Ygm out<=w2n roots ->
YRr caller cache roots upper h out sec ->evaluate(YbBC,caller)=(None,last) ->
YRr last cache roots upper h out sec /\forall w,Ygm out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At H C R(hp & row & peer & root & live & kinds & Contents)Run.
destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
set(args:=[Var Local(strlit "state_mpt");Var Local(strlit "addr3");Const(n2w 20);Const(n2w 0);Const(n2w 0)]:list(exp 64)).
destruct(Yfmr start caller fin args pc ls rt ret(Some(None,None))h hp out root sec live kinds(n2w 0)(n2w 0)cache roots upper row peer M B Sites At eq_refl eq_refl
(ex_intro _(Const(n2w 0)) (conj eq_refl eq_refl)) (ex_intro _(Const(n2w 0)) (conj eq_refl eq_refl))H(or_introl(conj eq_refl eq_refl))C R Contents Enter Exec)as(Graph & Words).
split;[apply(YaL2 fin);[reflexivity|exact Graph]|exact Words].
Qed.
End QdnD.

Module QcrD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbJo QbfN QaK9 Qa38 Qbel Qa9o QbW4 Qad QaZS Qawn Qa8b QbNx QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QcB QgM QqR.
Import Qcrs Qblg Qfe QOW Qam QbaI Qac.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaAN QdnD QbJp QbjB Qan Qdj Qaq8.
Theorem YhuX {F}(start en s:state 64 F)cache roots upper h out sec:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
Ygm out<=w2n cache ->Ygm out<=w2n roots ->
Qblg.optional_account_frame account_tail s(fun st=>YRr st cache roots upper h out sec) ->
(forall p,p<>YVr ->ProofBatch0064.QaK9.YbL7 p=true ->YPw account_tail s(fun st=>YRr st cache roots upper h out sec)p) /\
(forall key sh args tail(st u:state 64 F),lreach account_tail s(DecCall key sh(strlit "ws_get_account_optional")args tail)st ->lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)st tail u ->YRr st cache roots upper h out sec ->YRr u cache roots upper h out sec).
Proof.
intros M B Sites Outer Visit H Floor FloorR Optional.
assert(Code:code s=Yi)by exact(YcV _ _ _ _(YN _ _(proj1 M)_ _ Outer)Visit).
split.
- intros p Different Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.QaK9.YbL7(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite ProofBatch0064.QaAN.writers in In;destruct In as[<-|[<-|[<-|[]]]].
+ contradiction.
+ assert(Handle:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj2 ProofBatch0064.QaK9.account_checked)At);exact H).
exact(proj1(Yhui start caller t cache roots upper h out sec M B Sites(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _(Qaq8.YKI _ _ _ _ _ _ Visit At)))Handle Floor FloorR Own Run)).
+ destruct(YqM _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
pose proof(YcV _ _ _ _ Code At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C ProofBatch0064.QaAN.cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(Yh guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(Yac _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply YE6;exact Run]]]. }
apply(YaL2 z);[reflexivity|].
apply(Yefo(set_locals ls(dec_clock caller))z val(fun st=>YRr st cache roots upper h out sec)C).
* intros a b Eq;exact(YaL2 a b cache roots upper h out sec Eq).
* intros a b v Reach;exact(Optional a b v(Yn _ _ _ _ _ _ R Reach)).
* exact(YaL2 caller(set_locals ls(dec_clock caller))cache roots upper h out sec eq_refl Own).
* exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(YcV _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _ =>pose proof Enter as(vs & _ & Lookup & _)end.
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qblg.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt |- _ =>
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)
(bound_run key(shape_of val)_ args tail caller _ ls rt Enter))as Inner end.
apply(YaL2 u0);[reflexivity|].
exact(Optional _ u0 val Inner H9(YaL2 caller(set_locals ls(dec_clock caller))cache roots upper h out sec eq_refl Own)).
Qed.
End QcrD.

Module QbF7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaK9 Qa38 Qbel Qa9o Q0o QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QbN Qac Qasv QaY Qd9 Q93 Qcr QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbfN.
Definition Ybm7 p:=YaL1 p || ProofBatch0064.QaK9.Ya4g p.
Local Definition YbV0(p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(Ybm7 q))(List.tl(subs p))end.
Local Example marked_children_clear:forallb(fun p=>negb(account_leaf p)||YbV0 p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhvf {F}(en caller:state 64 F)p(P:state 64 F->Prop):
(forall a b,Yl b=Yl a ->P a ->P b) ->
(forall q,account_leaf q=true ->YPw account_tail en P q) ->
(forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->
P en ->lreach account_tail en p caller ->Ybm7 p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(Yb4A account_tail en P account_leaf account_bound Same Atomic Bind p caller(proj1 ProofBatch0064.QaK9.account_checked)Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||YbV0 q=true)in Clear;rewrite Leaf in Clear;change(YbV0 q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[YbV0]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(Ybm7 p)=true)in No;now rewrite Mut in No.
Qed.
End QbF7.

Module QdnE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Theorem YhuD {F}(start s t:state 64 F)cache h hp out root sec row live kinds vp vn ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->
vp<>n2w 0 ->vn<>n2w 0 ->Yy0 hp h kinds live vp vn ->
Yv row=cache ->Yas row=20 ->YaM s hp row ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds ->
(forall w,YAT s h hp root sec live kinds w ->YCs hp row w) ->
Ygm out<=w2n cache ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
YadH t cache h out sec(OutsideInterval(Ygm out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L K PN LN Value Addr Size Row G Paths Away Early Run.
pose proof G as(Heap & _ & Room & _).
destruct(YgEC start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin).
destruct(YgEx start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths K Run)
as(top & Last & AlEnd & Space & Words).
pose proof(proj1 End)as Final;unfold Yo in Last,Final;rewrite Final in Last;injection Last as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists next,row,r,more,ks;split;[exact Addr|split;[exact Size|split;[|split;[exact End|split;[exact Zone|]]]]].
- apply(YbN6 s t hp row next Row(proj1 Grow)D Byte).
intros b n w Seg C;destruct(YaoK s hp row b n w(proj1 Row)Seg C)as(Low & High).
assert(Off:~YAT s h hp root sec live kinds w)by(intro It;exact(Yefs hp row w b n(Away w It)Seg C)).
apply Words;[rewrite Addr in Low;lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydlt s h hp root sec live kinds row b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Seg|exact C]].
- apply(YgbX s t h hp next out root r sec live kinds more ks row hp(proj1 Row)ltac:(pose proof G as(_ & _ & Hroom & Floor & _);unfold Ygm in Floor;change(w2n YF)with 2701132496 in Floor;lia) (N.le_refl _)ltac:(lia)AlEnd End Grow Origin Away).
Qed.
End QdnE.

Module QcWs.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdnE Qblf Qbwb Qa6J QcrB QbjA Qbel Qa38 QgM QaOy Qar5 QyT Qayl QaQq QaQo.
Import QapC QOc Qpk QbfQ.
Theorem YhuC {F}(start caller last:state 64 F)cache h hp out root sec row live kinds addr buf len vp bytes:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(account_insert_site addr buf len)caller ->
Ya caller(strlit "state_mpt")h ->Ya caller buf vp ->Ya caller len(n2w bytes) ->
1<=bytes<=110 ->Yy0 hp h kinds live vp(n2w bytes) ->
Yv row=cache ->Yas row=20 ->YaM caller hp row ->
YlP caller h hp out root sec live kinds ->Ygr caller(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds ->
(forall w,YAT caller h hp root sec live kinds w ->YCs hp row w) ->
Ygm out<=w2n cache ->evaluate(account_insert_site addr buf len,caller)=(None,last) ->
YadH last cache h out sec(OutsideInterval(Ygm out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L Bound Value Addr SizeR Row Graph Paths Apart Early Exec.
destruct(call_none _ _ _ _ Exec)as(body & ls & rt & ret & fin & Enter & Run & ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64))in *.
set(vn:=n2w bytes:word 64)in *.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ydi caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(Ydi caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(Ydi caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)(strlit "state_mpt")=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as <-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as <-.
destruct(Ydi caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl eq_refl)
as(klen & _ & Ev & K).
change(Some(ValWord(n2w 20))=Some(ValWord klen))in Ev;injection Ev as <-.
destruct(Yb6E hp h kinds live vp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz & Lnz & Ext).
set(entry:=set_locals ls(dec_clock caller)).
assert(R:YaM entry hp row)by(exact(YhL caller entry hp row eq_refl Row)).
apply(Ycul fin);[reflexivity|].
exact(YhuD start entry fin cache h hp out root sec row live kinds vp vn ret M B
(reached_child _ _ _ _ _ _ At(called_run(Some(None,None))_ args caller _ ls rt Enter))
Hm Vp Vn K Pnz Lnz Value Addr SizeR R Graph Paths Apart Early Run).
Qed.
End QcWs.

Module QcrE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcWs Qayl QcrB QbjA Qa6J Qa38 Qbel QbW8 QaK9 QbfN Qa9o QdP Qcw QbG Qai Qan Qdj QaOy Qar5 QOc QapC QaQo QaQq Qcd QyT Qty QiB Qf9 Qjv Qd9.
Import QcWr QbW9 QbjB QbJp Qbwb QcB.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QgM.
Theorem YjOs {F}(start en s t:state 64 F)cache roots upper h out sec addr buf len xs:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start replay en ->
lreach replay en(Ybm2 addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
Ygm out<=w2n cache ->w2n cache<=w2n roots ->YRr s cache roots upper h out sec ->
Ya s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
evaluate(Ybm2 addr buf len xs,s)=(None,t) ->YRr t cache roots upper h out sec.
Proof.
intros M B Sites En At Operand Early Order(hp & row & peer & root & live & kinds & Addr & Ad2 & Size & Sz2 & Sep & Row & Peer & G & Paths & Base & Nodes & Apart)Handle Diff Bh Lh Run.
destruct(ProofBatch0064.Qa38.Ycgx _ _ _ _ _ _ _ Run)as(a & als & art & ptr & mid & last & Alloc & Returns & E1 & EncRun & ->).
destruct(ProofBatch0064.Qa38.Ycgx _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & endstate & Encode & Enc & E2 & SetRun & ->).
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W & I & Init).
destruct(YAX Y2y W I Init eq_refl eq_refl start s(Ybm2 addr buf len xs)M B eq_refl Actual)
as(top & Ptr & _ & Lim & Al).
pose proof(proj1 G)as Hp;unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(YfpJ s mid z cache roots upper h hp out root sec row peer live kinds buf a als art ptr xs b bls brt rv
(YN _ _(proj1 M)_ _ Actual)Lim Al Addr Ad2 Size Sz2 Sep Row Peer Base Nodes G Paths Apart ltac:(unfold Ygm in Early;lia)ltac:(unfold Ygm in Early;lia)Alloc Returns Operand Encode Enc)
as(PtrVal & Ready & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:Ya caller(strlit "state_mpt")h /\Ya caller buf hp /\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
destruct(call_none _ _ _ _ SetRun)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64)).
destruct(Yb6E(Yaa hp(n2w 128))h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz & Lnz & Ext).
destruct Ready as(A & D & Z & Sz & AD & R & Q & Graph & Zone & Low & Ns & Away).
assert(Input:Yazv caller cache roots upper h out sec(Yaa hp(n2w 128))row peer root live kinds).
{ unfold Yazv;repeat first[exact A|exact D|exact Z|exact Sz|exact AD|exact(YhL z caller _ _ eq_refl R)|exact(YhL z caller _ _ eq_refl Q)|exact Graph|exact Zone|exact Low|exact Ns|exact Away|split]. }
apply(YaL2 fin);[reflexivity|].
exact(proj1(Yfmr start caller fin args pc ls rt ret(Some(None,None))h(Yaa hp(n2w 128))out root sec live kinds hp(n2w bytes)cache roots upper row peer M B Sites
(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Site))eq_refl eq_refl(ex_intro _ _(conj eq_refl Ap)) (ex_intro _ _(conj eq_refl An))Ah(or_intror(conj Pnz(conj Lnz Value)))Early ltac:(lia)Input Enter Exec)).
Qed.
End QcrE.
