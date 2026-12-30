From Candidate Require Import ProofBatch0054 ProofBatch0076 ProofBatch0086 ProofBatch0043 ProofBatch0047 ProofBatch0051 ProofBatch0038 ProofBatch0013 ProofBatch0004 ProofBatch0084 ProofBatch0000 ProofBatch0014 ProofBatch0023 ProofBatch0015 ProofBatch0042 ProofBatch0059 ProofBatch0045 ProofBatch0024 ProofBatch0001 ProofBatch0046 ProofBatch0036 ProofBatch0057 ProofBatch0067 ProofBatch0009 ProofBatch0006 ProofBatch0022 ProofBatch0025 ProofBatch0026 ProofBatch0005 ProofBatch0003 ProofBatch0012 ProofBatch0011 ProofBatch0018 ProofBatch0075 ProofBatch0035 ProofBatch0039 ProofBatch0033 ProofBatch0072 ProofBatch0037 ProofBatch0044 ProofBatch0034 ProofBatch0060 ProofBatch0052 ProofBatch0030 ProofBatch0053 ProofBatch0061 ProofBatch0027 ProofBatch0031 ProofBatch0016 ProofBatch0019 ProofBatch0029 ProofBatch0008 ProofBatch0007 ProofBatch0063 ProofBatch0064 ProofBatch0078 ProofBatch0073 ProofBatch0058 ProofBatch0074 ProofBatch0055 ProofBatch0056 ProofBatch0079 ProofBatch0071 ProofBatch0028 ProofBatch0081 ProofBatch0065 ProofBatch0050 ProofBatch0010 ProofBatch0017 ProofBatch0032 ProofBatch0062 ProofBatch0066 ProofBatch0082 ProofBatch0049 ProofBatch0077 ProofBatch0070 ProofBatch0069 ProofBatch0085 ProofBatch0068 ProofBatch0041 ProofBatch0040 ProofBatch0080.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaoE.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qiu QDi QbI Qar Qbx QcV Qa4 Qaq Qdk Qad Qae QZ.
Open Scope N_scope.

Import QYx QaiF QT QU QJ Qfv QQ QG Qaf Qab QbT.

Import QadC Qfp Qzv.


Theorem YdWF {F}(s t:state 64 F)hp owns row peer key value ret:
YdC s hp owns[row;peer] ->Yv row<>Yv peer ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->Yas row=20 ->
(forall b n,YV row b n ->YS key 24 b n) ->
(forall a,Yct key 20 a ->YA key 24 a) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->
Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
YdC t top owns[Ydt row a;peer] /\
forall b n c,Ymx owns[peer]b n ->YA b n c ->memory t c=memory s c.
Proof.
intros(Items & Apart)Ne Bounds Low High Width KeySafe Query Hp Al Cap M Tab K V Run.
set(Y:=Ymx owns[peer]).
destruct(Items row(or_introl eq_refl))as(R & Safe).
destruct(Items peer(or_intror(or_introl eq_refl)))as(P & PSafe).
assert(PeerFit:forall b n,YV peer b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n Seg;destruct P as(B & _ & S & Ct);exact(YgU _ _ _ _ _ _ Ct B S b n Seg). }
assert(YFit:forall b n,Y b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[O|(p & [<-|[]] & S)];[exact(Bounds b n O)|exact(PeerFit b n S)]. }
assert(Single:YdC s hp(Ykn Y key) [row]).
{ split;[|intros p q[<-|[]][<-|[]]N;contradiction].
intros p[<-|[]];split;[exact R|];intros b n c k[[O|(p & [<-|[]] & S)]|(-> & ->)]C.
- exact(Safe b n c k O C).
- exact(Apart row peer(or_introl eq_refl)(or_intror(or_introl eq_refl))Ne b n c k S C).
- exact(KeySafe c k C). }
destruct(Yk8n s t hp Y[]row[]key value ret Single
ltac:(constructor;[intros[]|constructor])YFit Low High Width Query Hp Al Cap M Tab K V Run)
as(top & a & Top & AlTop & Span & G & Keep).
assert(Frame:forall b n c,Y b n ->YA b n c ->memory t c=memory s c).
{ intros b n c O C;exact(Keep b n c(or_introl(or_introl O))C). }
destruct(proj1 G _(or_introl eq_refl))as(New & NewTableApart).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Pnew:Yay t top peer).
{ destruct P as(B & W & S & Ct);split;[exact B|split;[exact W|split;[exact S|]]].
refine(Yfr s t hp top _ _ _(table_lanes peer)_ Ct(proj1 Span)W eq_refl D Byte _).
intros b n c Seg C;apply(Frame b n c);[right;exists peer;exact(conj(or_introl eq_refl)Seg)|exact C]. }
assert(Cross:Yat(YV peer)(Ydt row a)).
{ intros b n c k S C;apply(NewTableApart b n c k);[left;right;exists peer;exact(conj(or_introl eq_refl)S)|exact C]. }
exists top,a;split;[exact Top|split;[exact AlTop|split;[exact Span|split;[|exact Frame]]]].
split.
- intros r[<-|[<-|[]]];[split;[exact New|]|exact(conj Pnew PSafe)].
intros b n c k O C;exact(NewTableApart b n c k(or_introl(or_introl O))C).
- intros p q[<-|[<-|[]]][<-|[<-|[]]]Different;try contradiction;[exact Cross|exact(YCx _ _ Cross)].
Qed.

Lemma YdvQ {F}(s:state 64 F)hp owns a b:
YdC s hp owns[a;b] ->YdC s hp owns[b;a].
Proof. apply YahB;cbn;tauto. Qed.

Theorem Yk8A {F}(s t:state 64 F)hp(X extra:word 64->N->Prop)written second a b tab key ret:
let kept:=fun base len=>X base len \/ extra base len in
YdC s hp kept[auth_row written a;auth_row second b] ->
(forall p k,kept p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n hp) ->
written<>second ->(tab=written \/tab=second) ->88<=w2n key ->w2n key+24<=w2n hp ->
(forall row,Yay s hp row ->Yv row=tab -> forall p k,YV row p k ->YS key 24 p k) ->
(forall c,Yct key 20 c ->YA key 24 c) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a1 b1,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
YdC t top kept[auth_row written a1;auth_row second b1] /\
forall p k c,X p k ->YA p k c ->memory t c=memory s c.
Proof.
intros kept Gr Fits Ne[->| ->]Low High Away Query H Al Cap M Tab K V Run.
- destruct(YdWF s t hp kept(auth_row written a)(auth_row second b)key(n2w 1)ret Gr Ne Fits Low High eq_refl
(Away _(proj1(proj1 Gr _(or_introl eq_refl)))eq_refl)Query H Al Cap M Tab K V Run)as(top & a1 & T & A & Bound & Pair & Frame).
exists top,a1,b;split;[exact T|split;[exact A|split;[exact Bound|split;[exact Pair|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
- destruct(YdWF s t hp kept(auth_row second b)(auth_row written a)key(n2w 1)ret(YdvQ _ _ _ _ _ Gr)
ltac:(change(second<>written);congruence)Fits Low High eq_refl
(Away _(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))eq_refl)Query H Al Cap M Tab K V Run)as(top & b1 & T & A & Bound & Pair & Frame).
exists top,a,b1;split;[exact T|split;[exact A|split;[exact Bound|split;[exact(YdvQ _ _ _ _ _ Pair)|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
Qed.
End QaoE.

Module Qajs.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qiu QDi QbI Qar Qbx QcV Qa4 Qaq Qdk Qad Qae QZ.
Open Scope N_scope.

Import QYx QaiF QT QU QJ Qfv QQ QG Qaf Qab QbT.


Import extra.
Import Qam QLQ Qh3 QdP Qcw Qa3 Qao Qaj.

Definition YckM(name:mlstring):list(exp 64):=
[Var Local name;Var Local(strlit "authority");Const(n2w 1)].
Example delegation_insert_sites:
allcalls(strlit "htab_set")Ygk=
[YckM(strlit "written");YckM(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Example delegation_table_locals:
forallb(fun k=>keeps_local k Ygk &&nobind k Ygk)
[strlit "written";strlit "set_for"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfNz {F}(head u:state 64 F)q args body ls rt written second:
mapped head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->
lreach Ygk head q u ->YJ q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let call:=set_locals ls(dec_clock u)in
body=Yh guestFn_htab_set /\
exists tab key,(tab=written \/tab=second) /\Ya u(strlit "authority")key /\
Ya call(strlit "t")tab /\Ya call(strlit "key")key /\Ya call(strlit "value")(n2w 1).
Proof.
intros M W S Lex Here(vs & Args & Look & Tick)call.
pose proof(YcV _ _ _ _(proj1 M)Lex)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C setter_decl Look)as ->;split;[reflexivity|].
rewrite C in Look;destruct(YYK _ _ _ Look)as(tab & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ Lex Here)as In;rewrite delegation_insert_sites in In.
assert(Slots:forall k,List.In k[strlit "written";strlit "set_for"] ->FLOOKUP(locals u)k=FLOOKUP(locals head)k).
{ intros k I;exact(YiQ k _ _ _ _(proj1(forallb_forall _ _)delegation_table_locals k I)Lex). }
assert(Operands:forall name,args=YckM name ->
Ya u name tab /\Ya u(strlit "authority")key /\val=n2w 1).
{ intros name ->.
destruct(mmap_nth _ _ _ 0%nat _ Args eq_refl)as(x & [= <-] & A).
destruct(mmap_nth _ _ _ 1%nat _ Args eq_refl)as(y & [= <-] & B).
destruct(mmap_nth _ _ _ 2%nat _ Args eq_refl)as(z & [= <-] & D).
injection D as Eq;exact(conj A(conj B(eq_sym Eq))). }
exists tab,key;destruct In as[Eq|[Eq|[]]];destruct(Operands _(eq_sym Eq))as(LocalTab & Auth & ->).
all: split;[|exact(conj Auth(conj T(conj K V)))].
- left;unfold Ya in W,LocalTab;rewrite(Slots _(or_introl eq_refl)),W in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
- right;unfold Ya in S,LocalTab;rewrite(Slots _(or_intror(or_introl eq_refl))),S in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
Qed.

Import QadC Qzv Qtl QaV Qbr.
End Qajs.

Module Qagx.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qiu QDi QbI Qar Qbx QcV Qa4 Qaq Qdk Qad Qae QZ.
Open Scope N_scope.

Import QYx QaiF QT QU QJ Qfv QQ QG Qaf Qab QbT.

Import QadC Qfp Qzv.


Import QbW Qcb QY.
Definition Ywy {F}(s:state 64 F)tab:=
let a:=table_arrays_at(YAQ s tab)in w2n(array_order a)+(YcT a+1)*8.

Lemma YfrU {F}(s:state 64 F)hp row:
Yay s hp row ->Ywy s(Yv row)<=w2n hp.
Proof.
intros R;unfold Ywy;rewrite(Yqh s hp row(YaO _ _ _ R)).
destruct R as(_ & _ & _ & _ & _ & _ & _ & Bound & _);exact Bound.
Qed.

Lemma YbT4 {F}(s t:state 64 F)tab:
Yj t tab 48=Yj s tab 48 ->Yj t tab 80=Yj s tab 80 ->
Ywy t tab=Ywy s tab.
Proof.
intros Ord Cap;unfold Ywy,YAQ,YMC;cbn[table_arrays_at array_order YcT array_half];now rewrite Ord,Cap.
Qed.

Lemma YfrT {F}(s:state 64 F)hp row key:
Yay s hp row ->Ywy s(Yv row)<=w2n key ->
forall p k,YV row p k ->YS key 24 p k.
Proof.
intros R End p k Seg;unfold Ywy in End;rewrite(Yqh s hp row(YaO _ _ _ R))in End.
assert(AtKey:Yay s key row).
{ destruct R as(Base & Width & Stride & Min & Ks & Ns & Ord & Size & Shape).
exact(conj Base(conj Width(conj Stride(conj Min(conj Ks(conj Ns(conj Ord(conj End Shape)))))))). }
right;exact(proj2(Yc1 s key row p k AtKey Seg)).
Qed.
End Qagx.

Module QbST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Ast.
Import Qauh Q6m Quu QQ QdQ QcE QaX.
Definition YbGY:=Op asm.Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Lemma Yet3 {F}(s:state 64 F)arr idx:Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->
eval s YbGY=Some(ValWord(Yom arr idx+n2w 8)%w).
Proof.
intros A I;cbn[YbGY eval extra.OPT_MMAP];rewrite A,I;unfold Yom,Ygh.
change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
Qed.
Lemma YfZg {F}(s t:state 64 F)arr idx p n width hi ret:
mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->Ya s(strlit "width")width ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->
exists address,ret=ValWord address /\w2n p<=w2n address /\w2n address+w2n width<=hi.
Proof.
intros M A I Width(P & N)Fit High Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One YbGY]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One YbGY))as[w|]eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(Yhm _ _ _ R)as(a & ->);destruct(Yhm _ _ _ S)as(b & ->).
pose proof(Ym5 _ _ _ _(Yud s _ _ _ _ 16 A I)R)as W;change(memory s(Yom arr idx)=panSem.Word a)in W;rewrite P in W;injection W as <-.
pose proof(Ym5 _ _ _ _(Yet3 s arr idx A I)S)as W;rewrite N in W;injection W as <-.
rewrite(proj1 M)in Look;destruct(YcUV p n val hi(Ycok p n pc ls rt(dec_clock s)z val M Look Call)Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(YK6 _ _ _ _ _ _ _ Body)as(_ & Next);destruct(YK6 _ _ _ _ _ _ _ Next)as(G & Done).
lazymatch type of Done with evaluate(_,?st)=_ =>set(en:=st)in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Wi:Ya en(strlit "width")width)by(apply Yav;[discriminate|exact Width]).
pose proof(Yuw _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as <-.
cbn[eval]in G;rewrite It,Wi in G;cbn[ValWord word_cmp]in G;destruct(decide(size=width))as[->|Ne];[exists addr;auto|].
change(Some(ValWord(if negb(bool_decide(size=width))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=width))eqn:Z in G;[apply bool_decide_spec in Z;contradiction|discriminate G].
Qed.
Lemma YfnN {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret:
mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "width")(n2w 20) ->
YuW s arr count lo hi ->j<count ->hi+7<=w2n tab ->
evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\lo<=w2n key /\w2n key+27<=w2n tab.
Proof.
intros M A I W Rows J End Run;destruct(Rows j J)as(p & n & Row & L & _ & Room).
destruct(YfZg s t arr _ p n(n2w 20)hi ret M A I W Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(k & -> & Low & Fit).
change(w2n(n2w 20:word 64))with 20 in Fit;exists k;repeat split;lia.
Qed.
End QbST.

Module QbJQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Ast.
Import Qauh Q6m Quu QQ QdQ QcE QaX.
Import QbST.
Lemma YjSM {F}(s t:state 64 F)arr idx p n hi ret:
mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(Yh guestFn_tx_to_item,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\(key=n2w 0 \/ w2n p<=w2n key /\w2n key+20<=hi).
Proof.
intros M A I(P & N)Fit High Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One YbGY]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One YbGY))as[w|]eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(Yhm _ _ _ R)as(a & ->);destruct(Yhm _ _ _ S)as(b & ->).
pose proof(Ym5 _ _ _ _(Yud s _ _ _ _ 16 A I)R)as W;change(memory s(Yom arr idx)=panSem.Word a)in W;rewrite P in W;injection W as <-.
pose proof(Ym5 _ _ _ _(Yet3 s arr idx A I)S)as W;rewrite N in W;injection W as <-.
rewrite(proj1 M)in Look;destruct(YcUV p n val hi(Ycok p n pc ls rt(dec_clock s)z val M Look Call)Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(YK6 _ _ _ _ _ _ _ Body)as(_ & Next).
lazymatch type of Next with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Next.
assert(Test:eval en(Cmp Equal(RField 2(Var Local(strlit "it")))(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(size=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite It;reflexivity. }
cbn[evaluate_body]in Next;rewrite Test in Next.
destruct(bool_decide(size=n2w 0))eqn:Zero in Next;cbn[ValWord negb]in Next.
- rewrite(evaluate_eqn(panLang.Return _))in Next;cbn[evaluate_body eval]in Next;destruct(_<=?_)in Next;[injection Next as <- _|discriminate];exists(n2w 0);auto.
- rewrite(evaluate_eqn panLang.Skip)in Next;cbn[evaluate_body]in Next.
destruct(YK6 _ _ _ _ _ _ _ Next)as(G & Done).
pose proof(Yuw _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as <-.
cbn[eval]in G;rewrite It in G;cbn[ValWord word_cmp]in G.
change(Some(ValWord(if negb(bool_decide(size=n2w 20))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=n2w 20))eqn:W in G;[apply bool_decide_spec in W;subst size|discriminate].
exists addr;split;[reflexivity|right;change(w2n(n2w 20:word 64))with 20 in *;lia].
Qed.
Theorem YfMI {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret p:
mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->
YuW s arr count lo hi ->j<count ->hi+7<=w2n tab ->
(p=Yh guestFn_tx_to_item \/(p=Yh guestFn_tx_fixed_bytes /\Ya s(strlit "width")(n2w 20))) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M A I Rows J End[->|(-> & Width)]Run.
- destruct(Rows j J)as(ptr & n & Row & Low & _ & Room).
destruct(YjSM s t arr _ ptr n hi ret M A I Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(key & -> & [Null|(L & Bound)]).
+ exists key;auto.
+ exists key;split;[reflexivity|right;lia].
- destruct(YfnN s t arr count lo hi j tab ret M A I Width Rows J End Run)as(key & -> & L & Bound);exists key;auto.
Qed.
End QbJQ.

Module Qbps.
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
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QOe QaM.
Theorem YgsE {F} early late p q:first_before early late p=Some q ->
forall(s t:state 64 F),evaluate(before_mark late p,s)=(None,t) ->
exists u last,caller_path early q u p s /\evaluate(before_mark late q,u)=(None,last) /\memory t=memory last /\clock t=clock last.
Proof.
induction p;intros Found st0 t Run;cbn[first_before]in Found;
match type of Found with context[if ?v then _ else _]=>destruct v eqn:Here in Found end;
try solve[injection Found as <-;exists st0,t;split;[apply at_mark;exact Here|auto]].
all:match type of Found with context[if ?v then _ else _]=>destruct v eqn:Late in Found end;try discriminate Found.
all:cbn[before_mark]in Run;rewrite Late in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
- destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(before_mark late p,_))as[r z]eqn:Tail;injection Run as -> <-.
destruct(IHp Found _ _ Tail)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_dec;eassumption|auto].
- rewrite fix_clock_evaluate in Run;destruct(evaluate(p1,st0))as[[r|]z]eqn:A;[discriminate Run|].
destruct(IHp2 Found _ _ Run)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock st0=?0)eqn:C;[discriminate Run|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(pc,_))as[[r|]mid]eqn:R;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
match type of Run with context[evaluate(before_mark late p,?st)]=>destruct(evaluate(before_mark late p,st))as[o z]eqn:Tail end.
injection Run as -> <-;destruct(IHp Found _ _ Tail)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_bind;[exact Here|exists vs;auto|exact R|exact X|exact Y|exact Path]|auto].
all: repeat split;assumption.
Qed.
End Qbps.

Module Qbzr.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Definition Yhx2:=Yh guestFn_check_transaction.
Definition Ybbd(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "price" /\f=strlit "check_transaction")|_=>false end.
Example admission_after_record:
forallb(cut_entry Yid Ybbd Yvo)(functions guestAst)=true /\
Ye0 Yid Ybbd Yvo QG.entry_call=true /\
Ye0 Yid Ybbd Yvo YfP=false /\
forallb(YaE Ybbd Qct.writer_family)(functions guestAst)=true /\
excludes_site Ybbd Qct.writer_family YtI=true /\
forallb(YaE Ybbd YMV)(functions guestAst)=true /\excludes_site Ybbd YMV YpV=true /\
Ybbd Yaq=false /\Ybbd(Seq YpV YrY)=false /\Ybbd YfP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qbzr.

Module QbGv.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbzr QsU Qvc Qfo Qt2 QAm QdF QcG Qaxq QZ.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qaf Qx7 Qxk Qbrk QbH Qayo.
Definition price_callees f:=existsb(fun k=>bool_decide(f=strlit k))["_rlp_validate_items_body";"acct_empty";"acct_new";"alloc";"calculate_blob_gas_price";"calculate_total_blob_gas";"check_transaction";"decode_account_from_leaf";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fee_mul";"get_account";"get_account_optional";"get_code";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"is_valid_delegation";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"min";"mpt_fail";"mul64x64";"nlz32";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"taylor_exponential";"trap_with";"trie_lookup";"trie_walk";"u256_add";"u256_add_carry";"u256_div";"u256_divmod";"u256_fits_word";"u256_from_word";"u256_is_zero";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_digits";"udivmod";"ws_account_leaf";"ws_get_account_optional";"ws_get_code"].
End QbGv.

Module QbSU.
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
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaa Qab QQ Qdb QRv Q7h Qag.
Definition validated_tail:=match Ya1W with Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QbSU.

Module QaJd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbw QbU QaL Qax Qjb Qo2 Qaf QdF QiW Qfo Qt4.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qh3 Qch QfT QcT Qao QU.
Import Qt2 Qlh Qda Qg0 Qvc Qad Qae QQ Qab QZ.
Import Qbzr QbGv QtD.
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition Yd81 f:=f=Ysz \/ f=block_reads \/ f=transaction_code.
End QaJd.

Module QbXH.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbu Qdb.
Definition YdMI:=match Yr5 with Seq _ q=>q|_=>Skip end.
Definition YdMH:=match YdMI with DecCall _ _ _ _ q=>q|_=>Skip end.




Import Qak QaM QbH.
End QbXH.

Module Qb9V.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaa Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbzr QsU Qvc Qt2 QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qaf Qx7 Qxk Qbrk QbH Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL QZ.
Import QbGv QbSU QtD QcT QfT Qh3 Qa8 Qfo Qad QaJd Qbu Qdb.
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition YlUI {F}(en:state 64 F)bo off:=forall u field holder tab key t rv,
reached Yhx2 en setter u ->Yd81 field ->YDl u field holder tab key ->
evaluate(setter,u)=(Some(panSem.Return rv),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End Qb9V.

Module QbJR.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaa Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbzr QsU Qvc Qt2 QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qaf Qx7 Qxk Qbrk QbH Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL QZ.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qfo Qad Qbu Qdb.
Import QbXH QpY QcT QaJd.
Import Qb9V QqT.
Local Abbreviation lookup := (Yh guestFn_get_account).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition YfoN:=match YdMH with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition lookup_table_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t v,reached lookup en setter u ->
Yd81 field ->YDl u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),t) ->
memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbJR.

Module QcF0.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbu Qdb.
Import QZX Q56 Qaac QZW QZ QbNV QaC Qbps Qkg QtI QbL Qbd.
Import Qci Q7C.
Import QbK Qs1 Qb9u Qbze QbGv QbJR Qc2 QbY Qab.
Lemma YgsV {F} k sh f args tail(s t:state 64 F):
evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let ready:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args tail)s tail ready /\evaluate(tail,ready)=(None,last) /\t=YcP s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate];destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Ent:QJ.entry_call s f args b ls rt)by(exists vs;auto).
do 6 eexists;split;[exact Ent|split;[exact R|split;[eapply continuation_run;eassumption|split;[exact E|reflexivity]]]].
Qed.
End QcF0.

Module QbXI.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbu Qdb.
Import QZX Q56 Qaac QZW QZ QbNV QaC Qbps Qkg QtI QbL Qbd.
Import Qci Q7C.
Import QbK Qs1 Qb9u QbGv QbJR Qc2 QbY Qab.
Import QcF0 Qbze Qbzd QbtE Qbzc QAz Qd5 Q8S QaP QbH.
Lemma YdH6 {F} g x y(s t:state 64 F):
evaluate(If g x y,s)=(None,t) ->
(child_run(If g x y)s x s /\evaluate(x,s)=(None,t)) \/ (child_run(If g x y)s y s /\evaluate(y,s)=(None,t)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| | ]|]eqn:E;try discriminate.
pose proof(branch_run g x y s w E)as Edge;destruct(negb _)in Edge|-*;auto.
Qed.
End QbXI.

Module Qbzs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Ast.
Import Qauh Q6m Quu QQ QdQ QcE QaX.
Import QbST.
Import QbJQ QSK QaeE Qbu Qci QbXI Qc2 QaB Qa8 Qbl.
Definition Ycxy(fixed:bool):prog 64:=if fixed then YLT(strlit "tx_fixed_bytes")[loc "arr";loc "k";panLang.Const(n2w 20)]
else YLT(strlit "tx_to_item")[loc "arr";loc "k"].
Definition YbBp:=panLang.Store(increment(strlit "tx")(n2w 152))(loc "w"):prog 64.
Definition YakZ(p:prog 64):=match p with Seq(If _(panLang.Call _ f _) (panLang.Call _ g _))_=>bool_decide(f=strlit "tx_fixed_bytes") &&bool_decide(g=strlit "tx_to_item")|_=>false end.
Definition recipient_guard:=match prefix_target YakZ[]YDz with Some(Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Definition Yajj:=If recipient_guard(Ycxy true)(Ycxy false).
Definition YasV:=match prefix_target YakZ[]YDz with Some(Seq _(Seq _ q))=>q|_=>panLang.Skip end.


Local Opaque evaluate Yi guestAst YasV.
Lemma Yly3:FLOOKUP Yi(strlit "tx_to_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yh guestFn_tx_to_item,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfMH {F}(s t:state 64 F) (fixed:bool)tx arr j count lo hi(tab:word 64):
mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->
YuW s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Ycxy fixed,s)=(None,t) ->
Ya t(strlit "tx")tx /\exists key,Ya t(strlit "w")key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M Tx A K Rows J End;destruct fixed;intro Run;
destruct(YapK _ _ _ _ Run)as(vs & pc & ls & sh & val & z & Args & L & Body & ->);
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as <-.
all: split;[apply Yav;[discriminate|exact Tx]|].
- unfold lookup_code in L;rewrite(proj1 M),YbrM in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(YfMI en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_intror(conj eq_refl eq_refl))Body)as(key & -> & Range).
exists key;exact(conj(YaS _ _ _)Range).
- unfold lookup_code in L.
rewrite(proj1 M),Yly3 in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(YfMI en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_introl eq_refl)Body)as(key & -> & Range).
exists key;exact(conj(YaS _ _ _)Range).
Qed.
End Qbzs.

Module QcsI.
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

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.

Import QaeE QadN Qafq.
Import Q53 Qaks.
Import QaL Q38.
Import QcgD Qm6.
Import QcVG QbR0 QaP.
Import Qb8Y.
Lemma YhtB {F} (s t:state 64 F)tx hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(YbS4,s)=(None,t) ->
forall a,w2n a+8<=w2n tx+208 ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbS7,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YemJ(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame & p & n & ws & -> & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdBi _ _ _ _ _ Tb Pair Body)as(_ & _ & _ & Clean).
change(memory last a=memory s a);rewrite(Clean a);try(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame(Yij a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Theorem YjSf {F}(s t:state 64 F)tx hp fp sp a:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(YIB,s)=(None,t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YIB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as <-;exists hp;auto 8 using N.le_refl. }
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:QsL.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YcWj _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YP _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(Yd6S bound last _ _ _ _ Mb Pm O Tb Fit Body)
as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Grow & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(YhtB bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_ & H & H' & _);lia.
Qed.
Lemma Yfvn {F}(s t:state 64 F)auth tx a hp fp sp:
mapped s ->Ya s(strlit "tx")tx ->YaL s hp fp sp ->YbK hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->
evaluate((if auth:bool then Y9p else YY5),s)=(None,t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,208<=i<400 ->a<>(tx+n2w i)%w)by(intros i R Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
destruct auth.
- destruct(Yd51 s t(strlit "t")(n2w 4)YdEa Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YcH3 s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(Yd51 s t(strlit "t")(n2w 3)(match YY5 with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YcI3 s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem YinT {F}(s t:state 64 F)tx hp fp sp a rv:
mapped s ->Ya s(strlit "tx")tx ->YaL s hp fp sp ->YbK hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->
evaluate(Seq YIB after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaB YIB after_access s t rv eq_refl Run)as(u & Acc & Rest).
destruct(YjSf s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1 & P1 & O1 & G1 & E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YIB eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YP _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaB YY5(Seq Y9p Ya9D)u t rv eq_refl Rest)as(v & Blob & R2).
destruct(Yfvn u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2 & P2 & O2 & G2 & E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YY5 eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YP _ u v _ Blob Mu)as Mv.
destruct(YaB Y9p Ya9D v t rv eq_refl R2)as(z & Auth & Sign).
destruct(Yfvn v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3 & P3 & O3 & G3 & E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")Y9p eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(Yby8 z t tx rv a ltac:(intros d R Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_ & E4).
now rewrite E4,E3,E2,E1.
Qed.
End QcsI.

Module QbXJ.
Import QbU.
Import Qab.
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

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qdv.
Import QaK0 QiZ Qci QO4 QaDg Qc7 Qfe QaP.
Import alignment.
Import QbR1 Qbzs QcsI Qb8Y Qe7 QaZ Qbz Qkg.
Import QarL Qh7 QmX Qafq.
Section Region.
Variable floor:N.
Hypothesis bound:floor<=400.
Definition Yas3 {F}(se:senv)(p:prog 64):=forall(s t:state 64 F)tx hp fp sp,
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s tx_key tx ->
sok se s ->w2n tx+400<=w2n hp ->evaluate(p,s)=(None,t) ->YaL t hp fp sp /\
forall a,w2n tx+floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Local Lemma prefix_read se {F} p:Ylk no_reads p=true ->@Yas3 F se p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Yf6 _(@YgZ F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaL;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store se {F} off e n:vsize se e=Some n ->off+8*n<=floor ->@Yas3 F se(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Size Room s t tx hp fp sp M P O T So Lim E;split;[unfold YaL;rewrite(proj2(Ybi _ _ _ _ E));exact P|].
intros a After Before;change(evaluate(Store(increment tx_key(n2w off))e,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybc _ _ _ _ T)in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];cbn[ValWord]in E.
destruct(mem_stores(tx+n2w off)%w(flatten v)(memaddrs s)(memory s))as[m|]eqn:Write;[injection E as <-|discriminate].
eapply YBi;[apply YeN6|exact Write].
intros d D Eq;apply(f_equal w2n)in Eq;rewrite(Yaik se s e v n So V Size)in D;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma YkdT se {F} off key i:sget se key=Some(Comb[One;One]) ->
(i=0 \/i=1) ->off+8<=floor ->
@Yas3 F se(Store(increment tx_key(n2w off))(RField i(Var Local key))).
Proof.
intros Name I Off s t tx hp fp sp M P O T S Room E.
destruct(S _ _ Name)as(val & V & Sh);destruct(QbD.YKh val Sh)as(x & y & ->).
assert(Read:exists w,eval s(RField i(Var Local key))=Some(ValWord w)).
{ destruct I as[->| ->];cbn[eval];rewrite V;[exists x|exists y];reflexivity. }
destruct Read as(w & W);destruct(YbE s t _ _ _ _(Ybc _ _ _ _ T)W E)as(_ & _ & Keep).
split;[unfold YaL;rewrite(proj2(Ybi _ _ _ _ E));exact P|].
intros cell Lo Hi;apply Keep;intro Eq;subst cell;rewrite Yq in Lo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_seq se {F} p q:QaP.framed tx_key p=true ->
@Yas3 F se p ->@Yas3 F se q ->@Yas3 F se(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya3 _ _ _ _ E)as(u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu & Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybl _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YP _ _ _ _ Part M)Pu O Tu(sok_SP se s u A(YEb(p,s)None u Part(or_introl eq_refl)))Room End)as(Pt & Ct).
split;[exact Pt|intros a Low High;rewrite(Ct a Low High);apply Cu;assumption].
Qed.
Local Lemma prefix_decl se {F} key sh e p:key<>tx_key ->@Yas3 F((key,sh)::se)p ->@Yas3 F se(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;pose proof E as Raw;destruct(YdH _ _ _ _ _ _ E)as(v & u & V & Run & ->).
assert(Sh:shape_of v=sh)by(rewrite evaluate_eqn in Raw;cbn[evaluate_body]in Raw;rewrite V in Raw;destruct(bool_decide _)eqn:B in Raw;[apply bool_decide_spec in B;congruence|discriminate]).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact(YDD _ _ _ _ _ A Sh)|exact Room|exact Run].
Qed.
Local Lemma prefix_if se {F} e p q:@Yas3 F se p ->@Yas3 F se q ->@Yas3 F se(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call se {F} key f args:@frame_call F f ->
@Yas3 F se(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low High;apply Below;destruct O as(_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind se {F} key shape f args q:key<>tx_key ->@frame_call F f ->
@Yas3 F((key,shape)::se)q ->@Yas3 F se(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T S Room E.
destruct(Yg6n _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Sh & Body & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm & _ & Q & (_ & _ & Below) & _).
set(z:=set_var key val(set_locals(locals s)mid))in *.
assert(Tz:Ya z tx_key tx)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
assert(Sz:sok((key,shape)::se)z)by(unfold z;apply YDD;[exact S|exact Sh]).
destruct(IH z last tx hp fp sp Mm Q O Tz Sz Room Body)as(Pt & Keep).
split;[exact Pt|intros a Lo Hi;change(memory last a=memory s a);rewrite(Keep a Lo Hi);apply Below;destruct O as(_ & H & H' & _);lia].
Qed.
End Region.
Definition Yg7X {F}:=@Yas3 400 F.

Theorem YhZy {F}:@Yg7X F[] (before_mark YakZ YSW).
Proof.
unfold Yg7X;cbv[YSW YatN YY1 YaMt Ybax prefix_target Yfy YakZ YDz Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;discriminate]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;first[match goal with |-(_<=_)%N=>lia end|exact(@Yc7T F)|exact(@YcAn F)]].
Qed.
Theorem YhZm {F}:@Yas3 208 F[] (before_mark YawL YSW).
Proof.
cbv[YSW YatN YY1 YaMt Ybax prefix_target Yfy YawL YDz Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|
apply YkdT;[lia|reflexivity|solve[left;reflexivity|right;reflexivity]|lia]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;[lia|first[exact(@Yc7T F)|exact(@YcAn F)|exact(@YbZf F)|exact(@YcDP F)]]|
apply prefix_bind;[lia|discriminate|exact(@YcKc F)|]].
Qed.

Definition Yd9E:=match YY1 with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Theorem YhZB {F}:@Yas3 208 F[] (before_mark(Yfy "lst")Yd9E).
Proof.
cbv[Yd9E YY1 YaMt Ybax prefix_target Yfy YDz Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;first[match goal with |-(_<=_)%N=>lia end|exact(@YaOc F)]].
Qed.

Import Quu.
Theorem YkuD {F}(s t:state 64 F)tx arr n hp fp sp lo hi:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s tx_key tx ->
w2n tx+400<=w2n arr ->w2n arr+n*16<=w2n hp ->YuW s arr n lo hi ->
caller_path YakZ(Seq Yajj(Seq YbBp YasV))t YSW s ->
YuW t arr n lo hi.
Proof.
intros M P O Tx Base End Rows Path;destruct(YfW _ _ _ _ _ Path)as(z & Run & Same).
destruct(YhZy s z tx hp fp sp M P O Tx ltac:(intros x sh Bad;discriminate)ltac:(lia)Run)as(_ & Keep).
assert(Word:forall j k,j<n ->k=0 \/ k=8 ->memory t(arr+n2w(j*16+k))%w=memory s(arr+n2w(j*16+k))%w).
{ intros j k J K;rewrite <-(f_equal(fun d=>fst d(arr+n2w(j*16+k))%w)Same:memory z(arr+n2w(j*16+k))%w=memory t(arr+n2w(j*16+k))%w).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
intros j J;destruct(Rows j J)as(p & l & (Pointer & Size) & Bounds);exists p,l;split;[|exact Bounds].
unfold descriptor;rewrite(proj2(Yzr arr j 8)),(proj1(Yzr arr j 8)).
rewrite(Word j 8 J(or_intror eq_refl));replace(j*16)with(j*16+0)by lia;rewrite(Word j 0 J(or_introl eq_refl)),N.add_0_r.
rewrite <-(proj1(Yzr arr j 8)),<-(proj2(Yzr arr j 8));auto.
Qed.
End QbXJ.

Module QbC0.
Import Qab.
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

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qdv.
Import QaK0 QiZ Qci QO4 QaDg Qc7 Qfe QaP.
Import alignment.
Import QbR1 Qbzs QcsI Qb8Y Qe7 QaZ Qbz Qkg.
Definition YaxU(lo:N) {F} (pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
evaluate(pr,s)=(None,t) ->YaL t hp fp sp /\
forall a,w2n a+8<=w2n tx+lo ->memory t a=memory s a.
Local Lemma prefix_read(lo:N) {F} p:Ylk no_reads p=true ->@YaxU lo F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Yf6 _(@YgZ F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaL;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store(lo:N) {F} off e:lo<=off<400 ->
@YaxU lo F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold YaL;rewrite(proj2(Ybi _ _ _ _ E));exact P|].
intros a Low;eapply(Ysh s t _ _(tx+n2w off)%w(w2n tx+lo)M(Ybc _ _ _ _ T));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Local Lemma prefix_seq(lo:N) {F} p q:QaP.framed tx_key p=true ->
@YaxU lo F p ->@YaxU lo F q ->@YaxU lo F(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya3 _ _ _ _ E)as(u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu & Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybl _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YP _ _ _ _ Part M)Pu O Tu A Room End)as(Pt & Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Local Lemma prefix_decl(lo:N) {F} key sh e p:key<>tx_key ->@YaxU lo F p ->@YaxU lo F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Run & ->).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact A|exact Room|exact Run].
Qed.
Local Lemma prefix_if(lo:N) {F} e p q:@YaxU lo F p ->@YaxU lo F q ->@YaxU lo F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call(lo:N) {F} key f args:lo<=400 ->@frame_call F f ->
@YaxU lo F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Small Pure s t tx hp fp sp M P O T A Room E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as(_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind(lo:N) {F} key shape f args q:lo<=400 ->key<>tx_key ->@frame_call F f ->@YaxU lo F q ->
@YaxU lo F(DecCall key shape f args q).
Proof.
intros Small Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid))in *.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body)as(Pt & Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as(_ & H & H' & _);lia].
Qed.
Local Example recipient_to_access:
prefix_target YawL[strlit "tx"]YasV=Some(Seq YIB after_access).
Proof. reflexivity. Qed.
Theorem Yh0i {F}:@YaxU 160 F(before_mark YawL YasV).
Proof.
cbv[YasV YakZ prefix_target YDz Yh guestFn_decode_transaction_rlp body before_mark YawL].
repeat first[apply prefix_read;reflexivity|apply prefix_store;split;vm_compute;discriminate || reflexivity|
apply prefix_seq;[reflexivity| |]|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|exact(@YcAn F)]|
apply prefix_bind;[lia|discriminate|exact(@YcKc F)|]].
Qed.

Theorem YgOV {F}(s t:state 64 F)tx hp fp sp ret:
mapped s ->Ya s(strlit "tx")tx ->aligned 3 tx ->YaL s hp fp sp ->YbK hp fp sp ->
w2n tx+400<=w2n hp ->evaluate(YasV,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tx+160 ->memory t cell=memory s cell.
Proof.
intros M Tx Al P O Fit Run.
destruct(YgP _ _ _ _ recipient_to_access _ _ _ _ _(reached_root _ s)Run)as(u & fin & Path & Site & Names & Rest).
destruct(YrI _ _ _ _ _ Path _ _ Rest)as(exit & Exit & Same).
rewrite Run in Exit;injection Exit as <-.
destruct(YfW _ _ _ _ _ Path)as(z & Prefix & End).
destruct(Yh0i s z tx hp fp sp M P O Tx Al Fit Prefix)as(Pz & Keep).
assert(Gu:globals z=globals u)by exact(f_equal snd End).
assert(Pu:YaL u hp fp sp)by(unfold YaL;rewrite <-Gu;exact Pz).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Names by(left;reflexivity);exact Tx).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
intros cell Low;pose proof(YinT u fin tx hp fp sp cell ret Mu Tu Pu O Fit ltac:(lia)Rest)as Tail.
rewrite(f_equal(fun d=>fst d cell)Same:memory t cell=memory fin cell),Tail,<-(f_equal(fun d=>fst d cell)End:memory z cell=memory u cell);exact(Keep cell Low).
Qed.
End QbC0.

Module Qb29.
Import Qaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Ast.
Import Qauh Q6m Quu QQ QdQ QcE QaX.
Import QbST.
Import QbJQ QSK QaeE Qbu Qci QbXI Qc2 QaB Qa8 Qbl.
Import Qbzs QbC0 QbR1 Qm6 Qab Qe7 Qdv Qbt QaL Q9K.
Import alignment.
Local Opaque evaluate Yi guestAst YasV.
Local Lemma Ykzv {F}:@YalF F Yajj.
Proof. unfold Yajj;apply region_if;unfold Ycxy,YLT;apply YeYt;[apply YbZf|apply YcDP]. Qed.
Local Example returns_tx:Yabu(strlit "tx")YasV=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykzw {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):
mapped b ->evaluate(Seq Yajj(Seq YbBp YasV),b)=(Some(panSem.Return ret),fin) ->
Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->
YuW b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->
YaL b hp fp sp ->YbK hp fp sp ->w2n tx+400<=w2n hp ->
exists key,ret=ValWord tx /\Yj fin tx 152=panSem.Word key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaB Yajj _ b fin ret eq_refl Exec)as(c & Read & Rest).
destruct(YaB YbBp _ c fin ret eq_refl Rest)as(after & Put & Tail).
destruct(Ykzv b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc & _).
assert(Q:Ya c(strlit "tx")tx /\exists key,Ya c(strlit "w")key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab)).
{ destruct(YdH6 _ _ _ _ _ Read)as[(_ & E)|(_ & E)];[exact(YfMH b c true tx arr j count lo hi tab Mb Tx A K Rows J End E)|exact(YfMH b c false tx arr j count lo hi tab Mb Tx A K Rows J End E)]. }
destruct Q as(T & key & W & Bounds).
destruct(YbE c after _(loc "w")_ key(Ybc c _ tx(n2w 152)T)W Put)as(_ & Cell & _).
destruct(Ybi _ _ _ _ Put)as(L & G).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite L;exact T).
assert(Pa:YaL after hp fp sp)by(unfold YaL;rewrite G;exact Pc).
exists key;split;[eapply(YaKp _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yj;exact(eq_trans(YgOV after fin tx hp fp sp ret(YP _ _ _ _ Put(YP _ _ _ _ Read Mb))
Ta Al Pa O Fit Tail(tx+n2w 152)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))Cell).
Qed.
End Qb29.

Module Qb3a.
Import Qbd.
Import Qdb.
Import alignment.
Import QtI Qbz QaZ.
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

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qbzs Qb29 QbJQ Quu.
Import QbN QaP QbXI QZ.
Definition Ycbb {F}(s:state 64 F)key(bounds:option(N*N)):=match bounds with
|None=>True|Some(lo,hi)=>exists w,Ya s key w /\lo<=w2n w<=hi end.
Definition Ybgg key pre(p:prog 64)post:=forall F(s t:state 64 F),Ycbb s key pre ->
evaluate(p,s)=(None,t) ->Ycbb t key post.
Definition YgdG(x y:option(N*N)):=match x,y with
|Some(l,h),Some(l',h')=>Some(N.min l l',N.max h h')|_,_=>None end.
Lemma Yjh8 {F}(s:state 64 F)key x y:
Ycbb s key x \/Ycbb s key y ->Ycbb s key(YgdG x y).
Proof. destruct x as[[l h]|],y as[[m n]|];cbn;auto;intros[(w & K & B)|(w & K & B)];exists w;split;[exact K|lia|exact K|lia]. Qed.
Lemma Yjh6 key pre p:QaP.framed key p=true ->Ybgg key pre p pre.
Proof. intros Check F s t B Run;destruct pre as[[lo hi]|];[|exact Logic.I].
destruct B as(w & K & H);exists w;split;[unfold Ya;rewrite(QaP.Ybl _ _ Check _ _ _ Run Logic.I);exact K|exact H]. Qed.
Lemma Yjid key pre n:Ybgg key pre(Assign Local key(Const(n2w n))) (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))).
Proof. intros F s t _ Run;destruct(YcU _ _ _ _ Run)as(v & [= <-] & ->);exists(n2w n);split;[apply YaS|lia]. Qed.
Lemma Yjh1 key lo hi n:hi+n<dimword 64 ->Ybgg key(Some(lo,hi)) (Assign Local key(increment key(n2w n)))(Some(lo+n,hi+n)).
Proof. intros Fit F s t(w & K & B)Run;destruct(YcU _ _ _ _ Run)as(v & E & ->);rewrite(Ybc _ _ _ _ K)in E;injection E as <-.
exists(w+n2w n)%w;split;[apply YaS|rewrite Yq by lia;lia]. Qed.
Lemma Yjib key lo mid hi p q:Ybgg key lo p mid ->Ybgg key mid q hi ->Ybgg key lo(Seq p q)hi.
Proof. intros L R F s t H Run;destruct(Ya3 _ _ _ _ Run)as(u & X & Y);exact(R F u t(L F s u H X)Y). Qed.
Lemma Yjh7 key lo a b g p q:Ybgg key lo p a ->Ybgg key lo q b ->Ybgg key lo(If g p q)(YgdG a b).
Proof. intros L R F s t H Run;apply Yjh8;destruct(YdH6 _ _ _ _ _ Run)as[(_ & E)|(_ & E)];[left;exact(L F s t H E)|right;exact(R F s t H E)]. Qed.
Definition Ya5r key pre mark p target post:=forall F(s t:state 64 F),Ycbb s key pre ->
caller_path mark target t p s ->Ycbb t key post.
Lemma Yjh5 key b mark p:mark p=true ->Ya5r key b mark p p b.
Proof. intros Mark F s t B P;inversion P;subst;congruence. Qed.
Lemma Yjic key pre mid post mark target p q:mark(Seq p q)=false ->Ybgg key pre p mid ->
Ya5r key mid mark q target post ->Ya5r key pre mark(Seq p q)target post.
Proof. intros No L R F s t B P;inversion P;subst;try congruence;eapply R;[eapply L;eassumption|eassumption]. Qed.
Lemma Yjh3 key pre post mark target name sh e q:mark(Dec name sh e q)=false ->key<>name ->
Ya5r key pre mark q target post ->Ya5r key pre mark(Dec name sh e q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w & K & B);exists w;split;[apply Yav;[congruence|exact K]|exact B]. Qed.
Lemma Yjh2 key pre post mark target n sh q:mark(Dec key sh(Const(n2w n))q)=false ->
Ya5r key(Some(w2n(n2w n:word 64),w2n(n2w n:word 64)))mark q target post ->
Ya5r key pre mark(Dec key sh(Const(n2w n))q)target post.
Proof. intros No IH F s t B P;inversion P;subst;try congruence;match goal with H:eval _(Const _) = Some _|-_=>injection H as <- end;eapply IH;[|eassumption].
exists(n2w n);split;[apply YaS|lia]. Qed.
Lemma Yjh4 key pre post mark target name sh f args q:mark(DecCall name sh f args q)=false ->key<>name ->
Ya5r key pre mark q target post ->Ya5r key pre mark(DecCall name sh f args q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w & K & B);exists w;split;[apply Yav;[congruence|exact K]|exact B]. Qed.
Local Ltac solve_interval_step:=
first[apply Yjh6;reflexivity|apply Yjid|apply Yjh1;vm_compute;reflexivity|
eapply Yjib;[solve_interval_step|solve_interval_step]|eapply Yjh7;[solve_interval_step|solve_interval_step]].
Local Ltac solve_interval_path:=
first[apply Yjh5;reflexivity|eapply Yjic;[reflexivity|solve_interval_step|solve_interval_path]|
eapply Yjh3;[reflexivity|discriminate|solve_interval_path]|eapply Yjh2;[reflexivity|solve_interval_path]|
eapply Yjh4;[reflexivity|discriminate|solve_interval_path]].
Theorem YkBu:
exists b,Ya5r(strlit "k")None YakZ YSW
(Seq Yajj(Seq YbBp YasV))b /\ b=Some(3,5).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
Theorem YkBo:
exists b,Ya5r(strlit "nfields")None(Yfy "lst")YY1 YatN b /\ b=Some(9,14).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
End Qb3a.

Module Qavy.
Import Qfe QZ.
Import QboV QbXJ.
Import Qb3a.
Import Qbd.
Import Qdb.
Import alignment.
Import QtI Qbz QaZ.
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

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qbzs Qb29 QbJQ Quu.
Import QaCw QbXI QbN QaY.
Definition YfUk:=match prefix_target(Ya3x "nfields")[]YY1 with Some q=>q|None=>Skip end.
Definition field_choice:=match YfUk with Dec _ _ _(Seq c _)=>c|_=>Skip end.
Definition YdtS {F}(s:state 64 F)lo hi:=exists flag addr size tail,
FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord tail]) /\
lo<=w2n addr /\w2n addr+w2n size=hi.
Definition YiTP es:=Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")es:prog 64.
Lemma YgMz {F}(s t:state 64 F)p len es:
mapped s ->w2n p+w2n len<dimword 64 ->extra.OPT_MMAP(eval s)es=Some[ValWord p;ValWord len] ->
evaluate(YiTP es,s)=(None,t) ->YdtS t(w2n p)(w2n p+w2n len).
Proof.
intros M End Args Run;destruct(YqM _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & A & Look & Body & ->).
rewrite Args in A;injection A as <-;rewrite(proj1 M)in Look.
destruct(YcRD _ _ _(YcSc p len pc ls sh(dec_clock s)mid v M Look Body)End)as(f & a & n & -> & Lo & Hi).
exists f,a,n,len;split;[cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Theorem YiCs {F}(s t:state 64 F)p len:
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
0<w2n len ->w2n p+w2n len<dimword 64 ->evaluate(field_choice,s)=(None,t) ->
YdtS t(w2n p)(w2n p+w2n len).
Proof.
intros M P Len Positive End Run;destruct(YdH6 _ _ _ _ _ Run)as[(_ & Typed)|(_ & Untyped)].
- destruct(Ya3 _ _ _ _ Typed)as(u & Read & Rest).
assert(Add:w2n(p+n2w 1)%w=w2n p+1)by(apply Yq;lia).
assert(Sub:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
set(es:=[increment(strlit "p")(n2w 1);Op asm.Sub[Var Local(strlit "len");Const(n2w 1)]]:list(exp 64)).
assert(Args:extra.OPT_MMAP(eval s)es=Some[ValWord(p+n2w 1)%w;ValWord(len-n2w 1)%w]).
{ unfold es;cbn[extra.OPT_MMAP];rewrite(Ybc _ _ _ _ P);cbn[eval extra.OPT_MMAP];rewrite Len;reflexivity. }
destruct(YgMz s u _ _ es M ltac:(rewrite Add,Sub;lia)Args Read)as(f & a & n & z & Top & Low & High).
lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(QaP.Ybl(strlit "top")q eq_refl _ _ _ Rest Logic.I)as Frame end.
exists f,a,n,z;split;[rewrite Frame;exact Top|rewrite Add in Low,High;rewrite Sub in High;lia].
- destruct(YdH6 _ _ _ _ _ Untyped)as[(_ & Read)|(_ & Bad)].
+ exact(YgMz s t p len[Var Local(strlit "p");Var Local(strlit "len")]M End ltac:(cbn[extra.OPT_MMAP eval];rewrite P,Len;reflexivity)Read).
+ rewrite evaluate_eqn in Bad;cbn[evaluate_body eval]in Bad;repeat match type of Bad with context[match ?x with _=>_ end]=>destruct x in Bad end;discriminate.
Qed.
Local Definition Yd9p:=match YfUk with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Lemma YchW {F} mark tgt(t:state 64 F)p s keys:
caller_path mark tgt t p s ->prefix_target mark keys p=Some tgt ->YAr keys s t.
Proof.
intros Path;induction Path as[Hit|k sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|k sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];intros Check name InName;[reflexivity|..].
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st st v B name InName).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(_ && _)%bool eqn:B in Check;[|discriminate].
apply andb_true_iff in B as(_ & All);rewrite forallb_forall in All;rewrite(IH Check name InName);exact(QaP.Ybl name a(All name InName)_ _ _ Step Logic.I).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st mid v B name InName).
Qed.
Local Example top_slot_path:prefix_target(Yfy "lst")[strlit "top"]Yd9p=Some YatN.
Proof. reflexivity. Qed.
Definition top_at(pr:prog 64):=forall F(s b:state 64 F)p len,
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
0<w2n len ->w2n p+w2n len<dimword 64 ->caller_path(Yfy "lst")YatN b pr s ->
YdtS b(w2n p)(w2n p+w2n len).
Local Lemma Yh1I:top_at(Seq field_choice Yd9p).
Proof.
intros F s b p len M P Len Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(field_choice,s)=(None,?u),Tail:caller_path _ _ _ Yd9p ?u|-_=>
destruct(YiCs s u p len M P Len Pos End Run)as(f & a & n & tail & Top & Bounds);
exists f,a,n,tail;split;[rewrite(YchW _ _ _ _ _ _ Tail top_slot_path(strlit "top")(or_introl eq_refl));exact Top|exact Bounds]end.
Qed.
Local Lemma Ylzs p q:QaP.framed(strlit "p")p=true ->QaP.framed(strlit "len")p=true ->top_at q ->top_at(Seq p q).
Proof.
intros PP LL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(p,s)=(None,?u),Tail:caller_path _ _ _ q ?u|-_=>
apply(Next F u b addr len(YP _ _ _ _ Run M));[unfold Ya;rewrite(QaP.Ybl _ _ PP _ _ _ Run Logic.I);exact P|unfold Ya;rewrite(QaP.Ybl _ _ LL _ _ _ Run Logic.I);exact L|exact Pos|exact End|exact Tail]end.
Qed.
Local Lemma Yfex k sh e q:k<>strlit "p" ->k<>strlit "len" ->top_at q ->top_at(Dec k sh e q).
Proof.
intros NP NL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Tail:caller_path _ _ _ q(set_var k ?v s)|-_=>exact(Next F(set_var k v s)b addr len M(Yav s k v _ _ NP P)(Yav s k v _ _ NL L)Pos End Tail)end.
Qed.
Theorem YiCt:top_at YY1.
Proof.
cbv[YY1 YaMt Ybax prefix_target Yfy YDz Yh guestFn_decode_transaction_rlp body].
repeat first[exact Yh1I|apply Ylzs;[reflexivity|reflexivity|]|apply Yfex;[discriminate|discriminate|]].
Qed.
End Qavy.

Module Qagk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qnf Q93 Qcr Qcw Qd9 Qa3 QdP QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QLQ QaM Qtr Qavy Qam Qao Qqw.
Definition YbsT(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "authority")|_=>false end.
Definition Ybcg(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Definition Yayo(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual(Var Local k)_)_ _) (Seq(If _ _ _)_) =>bool_decide(k=strlit "cid_ok")|_=>false end.
Definition YbCq:=match Ygk with While _(Dec _ _ _(Dec _ _ _ b))=>b|_=>Skip end.
Definition YYI:=List.hd Skip(List.filter Yayo(subs YbCq)).
Definition YB0:=match YYI with Seq q _=>q|_=>Skip end.
Definition YapG:exp 64:=Cmp asm.NotEqual(Var Local(strlit "authority"))(panLang.Const(n2w 0)).
Definition YiC:=match YYI with Seq _(Seq(If _ b _)_)=>b|_=>Skip end.
Definition YbnF:=match YYI with Seq _(Seq _ b)=>b|_=>Skip end.
Example selection_shapes:
inside_mark YbsT Ybcg Ygk=true /\
List.filter YbsT(subs Ygk)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YbCq] /\
first_mark_before_call Yayo(strlit "htab_set")YbCq=Some YYI /\
prefix_target Yayo[strlit "authority"]YbCq=Some YYI /\
YYI=Seq YB0(Seq(If YapG YiC Skip)YbnF) /\
allcalls(strlit "htab_set")YB0=[] /\allcalls(strlit "htab_set")YbnF=[] /\
keeps_local(strlit "authority")YiC &&nobind(strlit "authority")YiC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yg3G {F} root(head u:state 64 F)q args key:
inside_mark YbsT Ybcg root=true ->
List.filter YbsT(subs root)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YbCq] ->
lreach root head q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->
exists before chosen,lreach root head YYI before /\
Ya before(strlit "authority")(n2w 0) /\evaluate(YB0,before)=(None,chosen) /\
Ya chosen(strlit "authority")key /\key<>n2w 0 /\lreach YiC chosen q u.
Proof.
intros Inside Names Site Here Key;destruct selection_shapes as(_ & _ & Prefix & Slots & Shape & NoSelect & NoBump & Keep).
assert(Mark:Ybcg q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(YZI _ _ _ _ _ _ Inside Site Mark)as(node & s & I & Scope & Path).
assert(List.In node(List.filter YbsT(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & [= <-] & Rest)];[contradiction|].
destruct(YBI _ _ _ _ _ _ _ _ Prefix Rest Here)as(before & P & Tail).
pose proof(YchW _ _ _ _ _ _ P Slots(strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
assert(At:lreach root head YYI before).
{ eapply Yqt;[exact Scope|];eapply Yqt;[eapply lrs;[apply lr0|apply l_dec;reflexivity]|exact(YEt _ _ _ _ _ P)]. }
rewrite Shape in Tail;destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Left|(chosen & E & Next)]];[contradiction| |].
{ pose proof(Yfo _ _ _ _ _ _ Left Here)as Bad;rewrite NoSelect in Bad;contradiction. }
destruct(lreach_seq _ _ _ _ _ Next)as[(-> & _)|[Gate|(s1 & _ & Wrong)]];[contradiction| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Wrong Here)as Bad;rewrite NoBump in Bad;contradiction. }
destruct(Yar0 _ _ _ _ _ _ Gate)as[(-> & _)|(w & Test & Body)];[contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Take.
2:{ pose proof(Yfo _ _ _ _ _ _ Body Here)as Bad;contradiction. }
assert(Actual:Ya chosen(strlit "authority")key)by(unfold Ya in *;rewrite(YiQ _ _ _ _ _ Keep Body)in Key;exact Key).
exists before,chosen;split;[exact At|split;[exact Z|split;[exact E|split;[exact Actual|split;[|exact Body]]]]].
intros ->;cbn[YapG eval]in Test;rewrite Actual in Test;injection Test as <-;discriminate Take.
Qed.

Theorem Yk5J {F}(head u:state 64 F)q args key:
lreach Ygk head q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->
exists before chosen,lreach Ygk head YYI before /\
Ya before(strlit "authority")(n2w 0) /\evaluate(YB0,before)=(None,chosen) /\
Ya chosen(strlit "authority")key /\key<>n2w 0 /\lreach YiC chosen q u.
Proof.
exact(Yg3G Ygk head u q args key(proj1 selection_shapes)(proj1(proj2 selection_shapes))).
Qed.
End Qagk.

Module QXd.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qnf Q93 Qcr Qcw Qd9 Qa3 QdP QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QLQ QaM Qtr Qavy Qam Qao Qqw.

Import Qagk QaC QaY Qiu QTF Qol Qro QT QQ Qab QN QZ Qac QaiF QYx QbT Qaq.
Import SourceSemantics Parameters.
Definition Ycat(p:prog 64):=match p with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition Ye5W(p:prog 64):=match p with If _ b _=>b|_=>Skip end.
Definition Yb4s:=Ye5W YB0.
Definition Ymj:=Ye5W Yb4s.
Definition YaDz:=match Ymj with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YPL:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "rec")]:prog 64.
Definition Y46:=match Ye5W YaDz with Seq _ q=>q|_=>Skip end.
Definition YbS3:=match Y46 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ytu:exp 64:=Var Local(strlit "auth").
Example selection_ast:
YB0=If(Ycat YB0)Yb4s Skip /\
Yb4s=If(Ycat Yb4s)Ymj Skip /\
Ymj=DecCall(strlit "rec")One(strlit "recover_authority")[Ytu]YaDz /\
YaDz=If(Ycat YaDz)(Seq YPL Y46)Skip /\
Y46=DecCall(strlit "ok")One(strlit "validate_authorization_checks")[Ytu;Var Local(strlit "rec")]YbS3 /\
YbS3=If(Ycat YbS3)(Assign Local(strlit "authority")(Var Local(strlit "rec")))Skip.
Proof. repeat split;reflexivity. Qed.

Lemma YaTN {F} g body(s t:state 64 F):
evaluate(If g body Skip,s)=(None,t) ->s<>t ->lchild(If g body Skip)s body s /\evaluate(body,s)=(None,t).
Proof.
intros E D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as Eq;contradiction.
Qed.

Import Qcu QqG QbO QcA Qax Qlb Qf1 QfC QcI QaS Qdg QiB.
Definition YgnB(p:prog 64):=YjK[]p &&YhO p &&excludes_site YlV Yl9 p.
Example selection_floors:YgnB YaDz=true /\YgnB YiC=true /\
forallb(YaE Ybcg writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ye5U {F}(s t:state 64 F)key:
mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YB0,s)=(None,t) ->
Ya t(strlit "authority")key ->key<>n2w 0 ->
exists ls z,lreach YB0 s Ymj s /\
QJ.entry_call s(strlit "recover_authority")[Ytu]YkB ls One /\
evaluate(YkB,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord key)),z) /\
forall low,YaG low(globals z) ->YaG low(globals t).
Proof.
intros M Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & D & E & G).
assert(Diff:s<>t)by(intros <-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
rewrite A in Run;destruct(YaTN _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(YaTN _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach YB0 s Ymj s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YIA _ _ _ _ _ s t Capture)as Tick.
destruct(Yhj _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YkB,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as -> _ ->|discriminate].
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Save;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Recover)(proj1 M))as CodeZ.
unfold Ya in Chosen;rewrite YbtR in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite D in Tail;destruct(YaTN _ _ _ _ Tail Diff2)as(_ & Sequence).
destruct(YKe _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall k,FLOOKUP(locals check)k=FLOOKUP(locals mid)k).
{ intro k;exact(YeV k(YPL,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
rewrite E in Checked;destruct(Yhj _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & _ & _ & _ & Accept & ->).
rewrite YbtR in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(YaTN _ _ _ _ Accept Diff3)as(_ & Assign).
destruct(YanP _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
exists ls,z;split;[exact Path|split;[exists vs;auto|split;[exact Recover|]]].
intros low Init;apply(YWE YaDz mid _ low None CodeZ eq_refl eq_refl eq_refl Init Save Logic.I).
Qed.

Import QaN QG Qty QiB Qf9 Qdw QcA Qax Qc5 QaW Qaa Qae Qad.
Definition YdP0(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")|_=>false end.
Example recovery_caller_sources:
forallb(YaE YdP0 writer_family)(functions guestAst)=true /\
forallb(YaE YdP0 Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yg5m {F}(start head u:state 64 F)q args key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->
lreach Ygk head q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->
exists before ls z,lreach Ygk head Ymj before /\
QJ.entry_call before(strlit "recover_authority")[Ytu]YkB ls One /\
evaluate(YkB,set_locals ls(dec_clock before))=(Some(panSem.Return(ValWord key)),z) /\
clock u<=clock z /\Yo before key /\sourceBase<=w2n key /\aligned 3 key /\
Yo z(Yaa key(n2w 24)) /\w2n key+24<=w2n(Yaa key(n2w 24))<=w2n Yy /\
(forall a,Yct key 20 a ->YA key 24 a) /\YaG(w2n key+24)(globals u).
Proof.
intros M Base Global Site Here Key.
destruct(Yk5J head u q args key Site Here Key)as(before & chosen & Visit & Zero & E & Selected & Nz & Suffix).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Visit)))as Mb.
destruct(Ye5U before chosen key Mb Zero E Selected Nz)as(ls & z & Path & En & Recover & Floor).
assert(Caller:lreach Ygk head Ymj before).
{ refine(Yqt _ _ _ _ _ _ _ Path);rewrite(proj1(proj2(proj2(proj2(proj2 selection_shapes)))))in Visit.
exact(lrs _ _ _ _ _ _ Visit(l_seql _ _ _)). }
pose proof(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Caller))as At.
assert(HereRec:YJ Ymj(strlit "recover_authority")[Ytu])by(split;reflexivity).
pose proof(YbQ _ _ _ _ _ _ _ _ _ At HereRec En)as GlobalRec.
destruct(YAX YdP0(proj1 recovery_caller_sources)(proj2 recovery_caller_sources)
eq_refl eq_refl eq_refl start before Ymj M Base eq_refl At)as(hp & H & Low & Cap & Al).
assert(NZ:ValWord key<>ValWord(n2w 0))by(intro Bad;injection Bad as Eq;contradiction).
destruct(YbRc(set_locals ls(dec_clock before))z hp _ Mb H Al Cap Recover NZ)as(Val & Top & Size).
injection Val as <-.
destruct(Yd0z start _ z _ M Base GlobalRec Recover NZ)as(gate & k & _ & Val & _ & _ & _ & _ & _ & Cover).
injection Val as <-.
assert(After:YaG(w2n key+24)(globals chosen))by(apply Floor;exists(Yaa key(n2w 24));auto).
assert(Mc:mapped chosen)by(exact(YP _ _ _ _ E Mb)).
assert(HereSet:Ybcg q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
assert(AtSetter:YaG(w2n key+24)(globals u)).
{ refine(Ym0 YiC chosen(w2n key+24) (proj1 Mc)_ Ybcg(proj2(proj2 selection_floors))eq_refl eq_refl After q u(Yac _ _ _ _ Suffix)HereSet).
intros p y xs VisitReset Reset;pose proof(YaT _ _(proj1 permanent_sponge_checks)YiC chosen p y(proj1 Mc)eq_refl VisitReset)as Off.
destruct p;cbn[YJ]in Reset;try contradiction;destruct Reset as[-> _];discriminate Off. }
exists before,ls,z;split;[exact Caller|split;[exact En|split;[exact Recover|split;[|exact(conj H(conj Low(conj Al(conj Top(conj Size(conj Cover AtSetter))))))] ]]].
pose proof(YaH _ _ _ _(Yac _ _ _ _ Suffix))as T.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)HereRec En)as R.
pose proof(YaN _ _ _ _ R)as Time;rewrite E,Recover in Time;cbn[snd]in Time;lia.
Qed.




Theorem YkAr {F}(head before:state 64 F)initial key:
mapped head ->Yo head initial ->w2n initial<=w2n Yy ->
lreach Ygk head Ymj before ->Yo before key ->w2n initial<=w2n key.
Proof.
intros M H Cap Path Ptr.
assert(Floor:YjF(Ykk(w2n initial))head)by(exists initial;exact(conj H(conj(N.le_refl _)Cap))).
assert(Seen:YjF(Ykk(w2n initial))before).
{ refine(Ym0 Ygk head(w2n initial) (proj1 M)_ YdP0(proj1 recovery_caller_sources)
eq_refl eq_refl Floor Ymj before(Yac _ _ _ _ Path)eq_refl).
intros p y xs Visit Reset;pose proof(YaT _ _(proj1 permanent_sponge_checks)Ygk head p y(proj1 M)eq_refl Visit)as Off.
destruct p;cbn[YJ]in Reset;try contradiction;destruct Reset as[-> _];discriminate Off. }
destruct Seen as(h & P & Bound & _);unfold Yo in Ptr;rewrite Ptr in P;injection P as <-;exact Bound.
Qed.
End QXd.

Module QasV.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qiu QDi QbI Qar Qbx QcV Qa4 Qaq Qdk Qad Qae QZ.
Open Scope N_scope.

Import QYx QaiF QT QU QJ Qfv QQ QG Qaf Qab QbT.

Import QadC Qfp Qzv.


Import QaoE Qajs QLQ Qagx Qagk QXd Q6t Qaty Qis Qa3 Q93 Qcr Ql1 QdP Qh3 Qao Qaa Qd1 Qtl QaV.
Definition YbnE(p:prog 64):=match p with While _ _=>true|_=>false end.
Example direct_loop_checks:inside_mark YbnE Ybcg Yjc=true /\
List.filter YbnE(subs Yjc)=[Ygk].
Proof. vm_compute;split;reflexivity. Qed.




Import QbW Qcb.
Theorem YfP3 {F}(start gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yjc gate ->
w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
YJ site(strlit "htab_set")xs ->
forall u body ls rt out t,lreach Yjc gate site u ->Yh0 u written second ->
QJ.entry_call u(strlit "htab_set")xs body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->
(forall tab key,Ya(set_locals ls(dec_clock u))(strlit "t")tab ->Ya u(strlit "authority")key ->Ywy u tab<=w2n key) ->
Yh0 t written second /\forall peer,(peer=written \/peer=second) ->
~Ya(set_locals ls(dec_clock u))(strlit "t")peer ->Ywy t peer=Ywy u peer.
Proof.
intros M Base Root Order W S Here u body ls rt out t Lex Pair Enter Run Good Bounds.
assert(Mark:Ybcg site=true)by(destruct site;try contradiction;destruct Here as[-> _];reflexivity).
destruct(YZI YbnE Ybcg Yjc gate u site(proj1 direct_loop_checks)Lex Mark)
as(loop & head & On & Prior & Path).
assert(In:List.In loop(List.filter YbnE(subs Yjc)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact On]).
rewrite(proj2 direct_loop_checks)in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prior))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
destruct pair_local_scope as(_ & Wk & Sk).
assert(Wh:Ya head(strlit "written")written)by(unfold Ya;rewrite(YiQ _ _ _ _ _ Wk Prior);exact W).
assert(Sh:Ya head(strlit "set_for")second)by(unfold Ya;rewrite(YiQ _ _ _ _ _ Sk Prior);exact S).
destruct(YfNz head u site xs body ls rt written second Mh Wh Sh Path Here Enter)
as(-> & tab & key & Choice & Auth & Tab & Key & V).
set(e:=set_locals ls(dec_clock u))in *.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mu.
destruct(Yayr e t out(proj1 Mu)Run Good)as(rv & ->).
destruct(Yg5m start head u site xs key M Base Global Path Here Auth)
as(before & rl & z & _ & _ & _ & _ & _ & Low & _ & _ & _ & Query & ceil & Ptr & High & _).
pose proof(Bounds tab key Tab Auth)as End.
pose proof(YvM u written second ceil Pair Ptr)as Below.
destruct Pair as(hp & a & d & H & A & Cap & Group).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
set(X:=Yr7 Yl3 written).
assert(Gr:YdC e hp X[auth_row written a;auth_row second d]).
{ apply(YwA u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as WrittenBase.
change(sourceBase<=w2n written)in WrittenBase.
assert(Fits:forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);change(w2n Yl3)with 88;change sourceBase with 2701131776 in WrittenBase;lia. }
assert(KeyLow:88<=w2n key)by(change sourceBase with 2701131776 in Low;lia).
assert(Ne:written<>second)by(intros Eq;rewrite Eq in Order;lia).
assert(Stable:forall r top,Yay u hp r ->Yay t top r ->
Ywy t(Yv r)=Ywy u(Yv r)).
{ intros r top Old New;unfold Ywy;rewrite(Yqh _ _ _(YaO _ _ _ Old)),
(Yqh _ _ _(YaO _ _ _ New));reflexivity. }
destruct Choice as[->| ->].
- pose proof(YfrT e hp(auth_row written a)key(proj1(proj1 Gr _(or_introl eq_refl)))End)as Apart.
destruct(YdWF e t hp X(auth_row written a)(auth_row second d)key(n2w 1)rv Gr Ne Fits KeyLow High eq_refl Apart Query
H A Cap Mu Tab Key V Run)as(top & a' & Top & Al & Size & New & _).
split;[exists top,a',d;exact(conj Top(conj Al(conj(proj2 Size)New)))|].
intros peer[->| ->]Other;[contradiction|].
exact(Stable _ top(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- pose proof(YfrT e hp(auth_row second d)key(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))End)as Apart.
destruct(YdWF e t hp X(auth_row second d)(auth_row written a)key(n2w 1)rv(YdvQ e hp X _ _ Gr)
ltac:(change(second<>written);congruence)Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top & d' & Top & Al & Size & New & _).
split;[exists top,a,d';exact(conj Top(conj Al(conj(proj2 Size)(YdvQ t top X _ _ New))))|].
intros peer[->| ->]Other;[|contradiction].
exact(Stable _ top(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.
End QasV.

Module QagN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Import lemmas.
Import QarM QaR Qbm Qa9 QaI QaO QaT QaA Qaqq Qm7 Qpp QtS Qcr.

Definition YbWm {F}(s:state 64 F)written second a d:=
exists bs tx msg fence first owns buf,YZ s bs tx msg fence first owns /\
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) /\w2n buf+52<=w2n tx /\w2n buf+52<=w2n written /\
owns buf 52 /\forall peer,List.In peer[auth_row written a;auth_row second d] ->forall c k,
YV peer c k ->exists base n,owns base n /\w2n base<=w2n c /\w2n c+k<=w2n base+n.

Theorem Yeit {F}(s t:state 64 F)hp written second a d rv:
let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YdC s hp(Yr7 Yl3 written)pair ->YbWm s written second a d ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
exists top,Yo t top /\aligned 3 top /\w2n top<=w2n Yy /\YdC t top(Yr7 Yl3 written)pair.
Proof.
intros pair M Order H A Cap Group(bs & tx & msg & fence & first & owns & buf & Tables & Sk & Gap & Old & Buf & Cover)Run.
destruct Tables as(h & os & fs & ws & Hp & _ & _ & _ & Room & _ & _ & _ & _ & Ts & _ & Tx & _ & Rows & _).
unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec Tx I)as(pre & target & post & Where & (Slot & _)).
assert(T:List.In target((os++fs)++ws)).
{ apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left. }
destruct(proj1 Rows target T)as(Ready & Away).
destruct(YaM6 s t hp tx buf target rv M H A Cap Sk Gap ltac:(pose proof(w2n_lt fence);lia)Ts Slot Ready
(fun c k Seg=>Away buf 52 c k Buf Seg)Run)as((top & Top & Al & Size) & _ & Keep).
exists top;split;[exact Top|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YwA s t hp top _ pair Group(proj1 Size)D B).
intros row c k cell In Seg Inside;pose proof(proj1(proj1 Group row In))as R.
pose proof(proj1(Yc1 s hp row c k R Seg))as Low.
destruct R as(Base & Width & Wide & Contents).
destruct(YgU s hp _ _ _ _ Contents Base Wide c k Seg)as(L & Len & Hi).
destruct(Cover row In c k Seg)as(base & n & O & Lo & End).
apply(Keep c k cell L Len Hi);[right;destruct In as[<-|[<-|[]]];cbn[auth_row Yv]in Low;lia| |exact Inside].
intros x m Part;destruct(Away base n x m O Part);[left|right];lia.
Qed.

Theorem YfE5 {F}(s t:state 64 F)hp written second a d rv:
let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YdC s hp(Yr7 Yl3 written)pair ->YbWm s written second a d ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Yh0 t written second.
Proof.
intros pair M Order H A Cap Gr Catalog Run.
destruct(Yeit s t hp written second a d rv M Order H A Cap Gr Catalog Run)
as(top & Pt & Al & Size & New);exists top,a,d;auto.
Qed.


Import Qis Qa3 Qab Qaa Qao.
Definition Ycxl {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,Yo u hp ->YdC u hp(Yr7 Yl3 written)
[auth_row written a;auth_row second d] ->YbWm(set_locals ls(dec_clock u))written second a d.
Theorem Yh5x {F} root(gate:state 64 F)site xs written second:
mapped gate ->w2n written<=w2n second ->Ycxl root gate site xs written second ->
Yha root gate(fun t=>Yh0 t written second)site(strlit "get_code")xs.
Proof.
intros M Order Catalog u b ls rt out t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=Yh guestFn_get_code)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mu)in L;exfalso.
exact(Yhw(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L e t err(proj1 Mu)Run). }
destruct Ret as(v & ->);destruct Pair as(hp & a & d & H & A & Cap & Gr).
specialize(Catalog u _ ls rt Path Enter hp a d H Gr).
apply(YfE5 e t hp written second a d v Mu Order H A Cap);[|exact Catalog|exact Run].
apply(YwA u e hp hp _ _ Gr ltac:(lia)eq_refl eq_refl);reflexivity.
Qed.
End QagN.

Module QasM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Theorem Yhnz {F}(s t:state 64 F)child warm hp written second a b out:
let pair := [auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yj s child 168=Word(Yv warm) ->
Ybb s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YdC s hp(Yr7 Yl3 written)pair ->
(forall row,List.In row pair ->Yat(YV row)warm) ->
evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yaf out ->
exists top,Yo t top /\aligned 3 top /\w2n top<=w2n Yy /\
YdC t top(Yr7 Yl3 written)pair.
Proof.
intros pair M Ev Slot Ready H Al Lim Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err _ _ Run)as(label & e & u & At & -> & _).
pose proof(Ydx5 Y4a Yos dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaT _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v & ->).
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaB _ _ s t v Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(body & ls & rt & rv & z & En & Body & Eu).
destruct(Ydi s(strlit "htab_set")_ body ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
assert(Etr:tab=Yv warm).
{ pose proof(YbJr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.

assert(Ready2:Ybb e2 hp warm).
{ destruct Ready as(Base & Width & Wide & Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s e2 hp hp _ _ _(table_lanes warm)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity. }
destruct(YF6(w2n hp)e2 z _ Me2(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Body Logic.I)as(top & Pt & Size).
destruct(YYJ e2 z _ Me2(ex_intro _ hp(conj H Al))Body Logic.I)as(h & P & At);rewrite Pt in P;injection P as <-.
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).

exists top;split;[unfold Yo;rewrite Gt;exact Pt|split;[exact At|split;[exact(proj2 Size)|]]].
apply(YwA s t hp top _ pair Group(proj1 Size)Dmt Bmt).
intros row base n cell In Seg Inside;destruct(proj1(proj1 Group row In))as(Base & Width & Wide & Contents).
destruct(YgU s hp _ _ _ _ Contents Base Wide base n Seg)as(L & Len & Hi).
assert(Apart:Yat(fun c k=>c=base /\k=n)warm)by(intros c k x m(-> & ->)Part;exact(Peers row In _ _ _ _ Seg Part)).
rewrite Mt;exact(YjU e2 z hp warm kw vw rv Ready2 H Lim Me2 Ht Hk Hv Body
base n cell L Len Hi(proj1(YeZ _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.

Theorem warm_peer_frame {F}(s t:state 64 F)child warm hp written second a b out:
let pair := [auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yj s child 168=Word(Yv warm) ->
Ybb s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YdC s hp(Yr7 Yl3 written)pair ->
(forall row,List.In row pair ->Yat(YV row)warm) ->
evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yaf out ->
Yh0 t written second.
Proof.
intros pair M Active Slot Ready H A Cap Gr Peers Run Good.
destruct(Yhnz s t child warm hp written second a b out M Active Slot Ready H A Cap Gr Peers Run Good)
as(top & Pt & Al & Max & Preserved).
exists top,a,b;exact(conj Pt(conj Al(conj Max Preserved))).
Qed.
End QasM.

Module QaAm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD3 Ql7 Qb2 QQc QaM Qbu Qci Qag Qa3 Qd9 QdP Qao QJ.
Open Scope N_scope.
Import QaU.

Import Qch QEY.
Lemma Ygnr {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->Yi6 mark p=true.
Proof.
intros Edge Seen;destruct Edge;cbn[Yi6];try exact Seen;try solve[apply Bool.orb_true_iff;auto].
destruct(negb _)in Seen;apply Bool.orb_true_iff;auto.
Qed.
Theorem lexical_parent {F} mark parent root(s:state 64 F)q u:
mark root=false ->forallb parent(collect_sites(Yi6 mark)root)=true ->
lreach root s q u ->mark q=true ->
exists p v,lreach root s p v /\lchild p v q u /\parent p=true.
Proof.
intros Off Parents Visit On;inversion Visit as[|p v q0 u0 Before Edge];subst;[congruence|].
exists p,v;split;[exact Before|split;[exact Edge|]].
rewrite forallb_forall in Parents.
apply Parents;apply(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ Before).
exact(Ygnr _ _ _ _ _ Edge On).
Qed.
End QaAm.

Module Qaxu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QaAm QcN Qa0U QbL QaU.
Definition address_key(create:bool):=if create then strlit "ct" else strlit "sender".
Definition YhxL(create:bool):=if create then strlit "compute_contract_address" else strlit "recover_sender_with_chain_id".










Definition address_mark create(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=YhxL create)|_=>false end.




Local Lemma YdXw {F} mark root(s:state 64 F)q u parent:
mark root=false ->collect_sites(Yi6 mark)root=[parent] ->
lreach root s q u ->mark q=true ->exists v,lreach root s parent v /\lchild parent v q u.
Proof.
intros Off Only At Seen.
destruct(lexical_parent mark(fun p=>true)root s q u Off ltac:(rewrite Only;reflexivity)At Seen)as(p & v & Before & E & _).
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ Before(Ygnr _ _ _ _ _ E Seen))as Member.
rewrite Only in Member;destruct Member as[<-|[]];eauto.
Qed.
End Qaxu.

Module Qay6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qnf Q93 Qcr Qcw Qd9 Qa3 QdP QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QLQ QaM Qtr Qavy Qam Qao Qqw.

Import Qagk QaC QaY Qiu QTF Qol Qro QT QQ Qab QN QZ Qac QaiF QYx QbT Qaq.
Import SourceSemantics Parameters.
Import QbG QXd Q6t Qaxu Qch QaU QEY QaAm.
Definition Yd4E(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Definition Yfib(p:prog 64):=match p with Seq a _=>Yd4E a|_=>false end.
Definition warm_test(p:prog 64):=match p with If _ a _=>Yfib a|_=>false end.






Import Qc5 Qaa QG Qad Qae QlG QEc.
End Qay6.

Module QanF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Theorem YlJr {F}(s t:state 64 F)child warm hp key written second a b out:
let pair := [auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yj s child 168=Word(Yv warm) ->Ya s(strlit "addr")key ->
YaM s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yas warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->
Yat(fun c k=>c=key /\k=24)warm ->
YdC s hp(Yr7 Yl3 written)pair ->
(forall row,List.In row pair ->Yat(YV row)warm) ->
evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yaf out ->
exists stop moved,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv moved=Yv warm /\YaM t stop moved /\
YdC t stop(Yr7 Yl3 written)pair /\
(forall row,List.In row pair ->Yat(YV row)moved).
Proof.
intros pair M Ev Slot K Tr H Al Lim Width Ak End Apart Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err _ _ Run)as(label & e & u & At & -> & _).
pose proof(Ydx5 Y4a Yos dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaT _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v & ->).
destruct(YfhL s t child warm hp key v M Ev Slot K Tr H Al Lim Width Ak End Apart Run)
as(stop & moved & Top & Al' & Span & Addr & _ & _ & Row & Move & Keep & Dom & Byte).
assert(Bounds:forall r,List.In r pair ->forall base n,YV r base n ->
88<=w2n base /\24<=n /\w2n base+n<=w2n hp).
{ intros r In;destruct(proj1(proj1 Group r In))as(Base & _ & Wide & Contents).
exact(YgU s hp _ _ _ _ Contents Base Wide). }
exists stop,moved;split;[exact Top|split;[exact Al'|split;[exact Span|split;[exact Addr|split;[exact Row|split]]]]].
- apply(YwA s t hp stop _ pair Group(proj1 Span)Dom Byte).
intros r base n cell In Seg Inside;destruct(Bounds r In _ _ Seg)as(L & Size & Hi).
apply(Keep _ _ _ L Size Hi);[intros c k x m(-> & ->)Part;exact(Peers r In _ _ _ _ Seg Part)|exact Inside].
- intros r In;apply Move;[exact(Peers r In)|intros c k Seg;exact(proj2(proj2(Bounds r In c k Seg)))].
Qed.
End QanF.

Module Qcih.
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
Import QsF Qbt Qi9 QLi Qch Qbi QQ.
Import QaEX QfT Qal7 Qac QcR.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>YcdE a|_=>false end.
Definition Yd4F(f:funname):=bool_decide(f=strlit "warm_address").
Definition YlJy(p:prog 64):=match p with DecCall _ _ f _ _=>Yd4F f|_=>false end.
Local Abbreviation warm_body:=(Yh guestFn_warm_address).
Example warm_entry_origins:Ypz YcdE warm_body /\YAm warm_body_mark Yl2 Yd4F /\
forallb(YaE YlJy(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qcih.

Module Qao1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qay6 Qaur QanF QEc Qcd QNi QY QcV.
Import Qcih QaEX QbB Qch QaU QbU QfT Qak Qk2 Qe0 Qbh5 QlZ QlG QcT QaG Qc5.
Definition YaSF {F}(en:state 64 F):=forall site u xs b ls rt,
reached Ycy en site u ->YJ site(strlit "warm_address")xs ->
QJ.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u)in
exists hp child warm,Yo e hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yj e child 168=Word(Yv warm) /\
Ybb e hp warm /\
(forall gate written second a d,lreach Ycy en Yjc gate ->lreach Yjc gate site u ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
YdC u hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
forall row,List.In row[auth_row written a;auth_row second d] ->Yat(YV row)warm).

 
Definition Yfh4(p:prog 64):=match p with
|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ev")&&bool_decide(off=n2w 168)
|_=>false end.
Example warm_setter_parent:Ypz Yfh4(Yh guestFn_warm_address).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YkEY {F}(start en st:state 64 F)site key value b ls rt:
mapped start ->reached QG.entry_call start Ycy en ->YaSF en ->
reached Ycy en site st ->YJ site(strlit "htab_set")[Ya7(strlit "ev")168;key;value] ->
QJ.entry_call st(strlit "htab_set")[Ya7(strlit "ev")168;key;value]b ls rt ->
exists hp row,YKf(set_locals ls(dec_clock st))hp row.
Proof.
intros M Root Rows At Here Enter;pose proof(YN _ _(proj1 M)_ _ Root)as Ce.
assert(Mark:Yfh4 site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct warm_setter_parent as((D & P) & Only & _).
destruct(Ygb _ _ _ D P Ycy en st site Ce eq_refl eq_refl At Mark)
as(q & s & R & Edge & [Match|(f & args & loc & sh & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _(proj1 M) (Yn _ _ _ _ _ _ Root R)Match)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(child_run(Seq(panLang.Call(Some(None,None))(strlit "htab_set")(Ynp warm_addresses))(panLang.Return(Const(n2w 0))))s site st)in Edge.
inversion Edge;subst;try discriminate Mark.
destruct warm_entry_origins as(_ & (Db & Pb) & _).
destruct(Ygb _ _ _ Db Pb Ycy en st(Yh guestFn_warm_address)Ce eq_refl eq_refl R eq_refl)
as(caller & u & Visit & _ & [Bad|(f & args & loc & sh & Name & Call & In & Est)]);[discriminate Bad|].
unfold Yd4F in Name;apply bool_decide_spec in Name;subst f.
destruct(Rows _ _ _ _ _ _ Visit Call In)as(hp & child & row & H & Max & Ev & Slot & Ready & _).
subst st;set(x:=set_locals loc(dec_clock u))in *.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root R))as Mx.
destruct(Ydi x _ _ b ls rt _ _ _ 0%nat(strlit "t")(Ya7(strlit "ev")168)(proj1 Mx)Enter YbfU eq_refl eq_refl)
as(tab & _ & Rd & T).
pose proof(YbJr x _ child 168 tab Ev Rd)as WordAt;rewrite Slot in WordAt;injection WordAt as <-.
exists hp,row;split;[exact Mx|split;[exact T|split;[exact H|split;[exact Max|]]]].
destruct Ready as(Base & Width & Wide & Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh x(set_locals ls(dec_clock x))hp hp _ _ _(table_lanes row)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity.
Qed.

Import Qbnk Qaqq QaR QaT QaO QaI QaA.
End Qao1.

Module QaAS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Inductive recovery_buffer:=signing_buffer|hash_buffer|point_buffer|address_buffer.
Definition Ycg2 which:=strlit(match which with signing_buffer=>"buf"|hash_buffer=>"h"|point_buffer=>"pt"|address_buffer=>"addr" end).
Definition YcJW which:N:=match which with signing_buffer=>128|hash_buffer=>32|point_buffer=>64|address_buffer=>24 end.
Definition YdhD(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Definition YdkN which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=Ycg2 which)&&bool_decide(f=strlit "alloc")|_=>false end.
Definition YbAI which(p:prog 64):=match p with
|StoreByte _ _=>match which with signing_buffer=>true|_=>false end
|Call _ f _|DecCall _ _ f _ _=>match which with
|signing_buffer=>existsb(fun n=>bool_decide(f=strlit n))["rlp_put_u256";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header"]
|hash_buffer=>bool_decide(f=strlit "keccak256")
|point_buffer=>bool_decide(f=strlit "secp256k1_recover")
|address_buffer=>bool_decide(f=strlit "memcpy")end
|_=>false end.
Definition buffer_tail which:=match List.find(YdkN which)(subs YkB)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Ye5M which:=DecCall(Ycg2 which)One(strlit "alloc")[panLang.Const(n2w(YcJW which))](buffer_tail which).
Example buffer_checks which:
inside_mark(YdkN which)(YbAI which)YkB=true /\
filter(YdkN which)(subs YkB)=[Ye5M which] /\
keeps_local(Ycg2 which)(buffer_tail which)&&nobind(Ycg2 which)(buffer_tail which)=true /\
YbAI which(Ye5M which)=false.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Example alloc_floor_checks:YBT YkB=true /\
forallb(YaE YdhD Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ycyj {F} which(en u:state 64 F)q low:
code en=Yi ->YaG low(globals en) ->
lreach YkB en q u ->YbAI which q=true ->
exists buf,Ya u(Ycg2 which)buf /\ low<=w2n buf /\ w2n buf+YcJW which<=w2n Yy.
Proof.
intros C Floor Lex Use;destruct(buffer_checks which)as(Inside & Sites & Safe & Off).
destruct(YZI _ _ _ _ _ _ Inside Lex Use)as(bind & pre & Mark & Visit & Tail).
assert(I:In bind(filter(YdkN which)(subs YkB)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[-> _]|(b & ls & rt & val & z & Entry & Run & _ & _ & Rest)];[change(YbAI which(Ye5M which)=true)in Use;congruence|].
destruct(Yo8 YdhD YkB en pre _ low(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)
Floor(Yac _ _ _ _ Visit)eq_refl)as(hp & H & Low & Cap).
pose proof(YcV _ _ _ _ C Visit)as Cp.
destruct(YpR pre _ _ b ls rt _ _ _[ValWord(n2w(YcJW which))]Cp Yet Entry eq_refl)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdK st z(n2w(YcJW which))val Cp eq_refl Run)as(base & V & Room & Limit & -> & _)end.
change(Yo pre base)in V;unfold Yo in V;rewrite H in V;injection V as <-.
exists hp;split;[unfold Ya;rewrite(YiQ _ _ _ _ _ Safe Rest);apply Yni|].
specialize(Room Cap);assert(Fit:YcJW which<dimword 64)by(destruct which;vm_compute;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.


Import Q4s QlG QbU.
Theorem YkAu {F}(en u:state 64 F)q xs b ls rt cell:
code en=Yi ->YaG(w2n cell+8)(globals en) ->
lreach YkB en q u ->YJ q(strlit "memcpy")xs ->
QJ.entry_call u(strlit "memcpy")xs b ls rt ->
YeI b(set_locals ls(dec_clock u))cell.
Proof.
intros C Floor Lex Here Entry.
assert(Use:YbAI address_buffer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(Ycyj address_buffer en u q _ C Floor Lex Use)as(dst & D & Low & Cap).
pose proof(Yfo _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "addr");Op asm.Add[Var Local(strlit "h");Const(n2w 12)];Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(YcV _ _ _ _ C Lex)as Cu.
destruct(Ydi u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry Fn eq_refl eq_refl)as(w & -> & Ew & W).
destruct(Ydi u _ _ _ _ _ _ _ _ 2%nat _ _ Cu Entry Fn eq_refl eq_refl)as(n & _ & Ev & Nw).
change(Ya u(strlit "addr")w)in Ew;change(Ya u(strlit "addr")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as <-.
change(Some(ValWord(n2w 20))=Some(ValWord n))in Ev;injection Ev as <-.
apply(Yb3B _ dst 20 cell W Nw);[vm_compute;reflexivity| |now left].
change(w2n dst+24<=w2n Yy)in Cap;pose proof(w2n_lt Yy);lia.
Qed.
End QaAS.

Module QatX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Import Qjv Qpq QG QcS Qan Qaj Qjr QbY Qlb Qf1.
Definition YbT6(p:prog 64):=match p with
|Call _ f _=>bool_decide(f=strlit "keccak256")
|DecCall k _ f _ _=>bool_decide(f=strlit "keccak256")||(bool_decide(k=strlit "written")&&bool_decide(f=strlit "htab_new"))
|_=>false end.
Lemma YhFi:forallb(YaE YbT6 YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhFv:forallb(YaE YbT6 QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8y {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YbT6 YIr a=true ->YbT6 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ YhFi _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YcH2 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YbT6 p=true ->reached QG.entry_call s p u ->YaG(w2n YF)(globals u) /\YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8y Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8y Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8y YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
split;[|exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3)].
refine(Ym0 YC9 c(w2n YF)Cc _ YbT6 YhFv Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.

Import QaAS QlG Qw3 Qff Qee QaL QaV Qj6 QtS Qpp Qaiz.
Definition YgPA(xs:list(exp 64)):=match nth_error xs 2 with
|Some(Var Local k)=>bool_decide(k=strlit "h")|_=>false end.
Example recovery_hash_output_check:forallb YgPA(allcalls(strlit "keccak256")YkB)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkAz {F}(start en u t:state 64 F)q xs b ls rt out cell:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkB en ->
YaG(w2n cell+8)(globals en) ->w2n YF<=w2n cell ->
lreach YkB en q u ->YJ q(strlit "keccak256")xs ->
QJ.entry_call u(strlit "keccak256")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros M Base Root Floor Above Lex Here Entry Run Flow.
pose proof(YN _ _(proj1 M)_ _ Root)as Ce.
pose proof(YcV _ _ _ _ Ce Lex)as C.
assert(Use:YbAI hash_buffer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
assert(Mark:YbT6 q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(Ycyj hash_buffer en u q _ Ce Floor Lex Use)as(dst & D & Low & Cap).
destruct(proj2(YcH2 start u q M Base Mark
(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Lex))))as(St & Pad & Al & Ap & Sr & Pr).
pose proof(proj1(forallb_forall _ _)recovery_hash_output_check xs(Yfo _ _ _ _ _ _ Lex Here))as Arg.
assert(Third:nth_error xs 2=Some(Var Local(strlit "h"))).
{ clear -Arg;unfold YgPA in Arg;destruct(nth_error xs 2)as[e|];try discriminate Arg;destruct e;try discriminate Arg.
lazymatch goal with |- Some(Var ?sc _)=_=>destruct sc end;try discriminate Arg;apply bool_decide_spec in Arg;congruence. }
pose proof Entry as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite C in Look;exfalso.
exact(YmM 6 _ Qaiz.hash_avoids_evm_error _ _ _ _ Look(set_locals ls(dec_clock u))t err C Run). }
destruct(Ydi u _ _ _ _ _ _ _ _ 2%nat _ _ C Entry k_decls eq_refl Third)as(w & -> & Ew & W).
change(Ya u(strlit "h")w)in Ew;change(Ya u(strlit "h")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as <-.
destruct(Qadn.entry3 u _ _ _ _ _ _ _ _ _ _ C k_decls Av Entry)as(ptr & nw & hash & _ & _ & Loc).
set(e:=set_locals ls(dec_clock u))in *.
assert(Nw:Ya e(strlit "n")(n2w(w2n nw)))by(unfold e;rewrite n2w_w2n,Loc;reflexivity).
change(w2n dst+32<=w2n Yy)in Cap.
refine(Yazs e t Yc3 Yc2 dst(w2n nw)rv C St Pad W Nw
(w2n_lt _)Al Ap ltac:(pose proof(w2n_lt YF);lia)ltac:(pose proof(w2n_lt YF);lia)
ltac:(pose proof(w2n_lt Yy);lia)Run(Yij cell(memory u cell))_ eq_refl).
unfold YxZ,Yh8,YnM;repeat split;intros x Cell Over;change(x=cell)in Cell;subst x;lia.
Qed.
End QatX.

Module QcYt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qax Ql5 QaU QN QT QU QG QJ Qh7 Qpj QvK Qhn Qyq QQ Qab Qaa Qao Qcr QtW QawN QAq Qa3 Qah9 Qap Qae Qaf.
Open Scope N_scope.
Definition YakJ:=Yh guestFn_u256_mulmod.
Definition division_boundary(f:funname):=bool_decide(f=strlit "divmnu").
Definition YeTA:=map strlit["u256_to_digits";"u256_mul_full";"u256_mod";"udivmod";"u256_divmod";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"mul64x64";"nlz32";"trap_with";"u256_lt";"u256_limb";"u256_is_zero";"u256_sub"].
Definition Yb68 f:=existsb(fun k=>bool_decide(k=f))YeTA.
Definition YeTx:=fcheck division_boundary wreq1 spT Yb68 statT.
Definition YgG3 f:=division_boundary f || Yb68 f.
Definition YdNC(p:prog 64):=match p with
|Store de _=>match Yi5 de with Some _=>true|_=>false end
|StoreByte _ _=>true
|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")
|_=>false end.
Example product_checked:
chk division_boundary wreq1 spT Yb68 statT[] [] []YakJ=true /\
forallb YeTx YeTA=true /\ root_keeps YakJ=true /\
excludes_site YdNC YgG3 YakJ=true /\
forallb(YaE YdNC YgG3)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example product_division_route:route_root_ok YakJ YcOP YaGR QAq.scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkhW {F}(start en s:state 64 F)p xs:
mapped start ->reached QG.entry_call start YakJ en ->okG scratchStart statT en ->
reached YakJ en p s ->YJ p(strlit "divmnu")xs ->
p=YVP /\xs=division_args /\exists mm n,Ya s(strlit "mm")mm /\Ya s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros M Origin Rooms At Here.
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(proj1 Me)as C.
assert(Sel:YaGR p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YaGR];apply bool_decide_spec;reflexivity).
pose proof(Yc9 YaGR _ _ _ _ C At Sel)as I.
assert(G:YeS YaGR YakJ=[YVP])by(exact(proj1 dv_sites_eq)).
rewrite G in I;destruct I as[<-|[]];split;[reflexivity|split;[destruct Here as[_ <-];reflexivity|]].
destruct(recover_route_at _ _ _ _ _ _ _(proj1 div_route_ok)product_division_route C At)as(scan & R & Route).
destruct(Yfq4 true en scan C R)as(buf & k & _ & K & K16).
pose proof(Yfq5 true start en scan(proj1 M)Origin R)as Nz.
refine(YfRH YakJ en scan s k C(path_mapped _ _ _ _ Me R)R _ K K16 Nz Route).
intros ws W;pose proof(okG_reached scratchStart YakJ en C ltac:(vm_compute;reflexivity)Rooms _ _ R(strlit "u256_ws")640 ws(or_introl eq_refl)W);
change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QcYt.

Module Qdrn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import list.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QcYt QHh Qcr QAq QtW QU QN QT QJ Qh7 Qpj Qx7 Ql5 Qr5 QCY QvK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YixQ {F}(s u:state 64 F)bd ls rt de dv dst v mm n:
code s=Yi ->okG scratchStart statT s ->Ya s(strlit "mm")mm ->Ya s(strlit "n")n ->
1<=w2n n<=8 ->w2n n<=w2n mm ->w2n mm<=16 ->
(forall x span a,In(x,span)[(local_arg "q",128);(local_arg "r",64)] ->eval s x=Some(ValWord a) ->w2n a+span<=scratchStart) ->
QJ.entry_call s(strlit "divmnu")division_args bd ls rt ->
reached bd(set_locals ls(dec_clock s))(Store de dv)u ->Yi5 de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=scratchStart.
Proof.
intros Cs G Hmm Hn N18 Nm M16 Rooms En Rs K D V.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct En as(vs & Args & L & Cl).
unfold division_args in Args;cbn[List.map QAq.local_arg extra.OPT_MMAP eval]in Args.
unfold Ya in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r"))as[vr|]eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u"))as[vu|]eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v"))as[vv|]eqn:Vv;[|discriminate Args].
injection Args as <-.
assert(Dd:FLOOKUP Yi(strlit "divmnu")=Some(Yajt,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite Cs in L;destruct(Y8x _ _ _ _ Dd _ _ _ _ L)as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st)in * end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY |++ ZIP(MAP fst Yajt,[vq;vr;vu;ValWord mm;vv;ValWord n]))x)by reflexivity.
assert(O:okH scratchStart dv_env e).
{ intros x c p0[Eq|[Eq|[]]]Lx;injection Eq as <- <-;rewrite Le in Lx;cbn[Yajt List.map list.MAP list.ZIP]in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm))by(rewrite Le;cbn[Yajt List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n))by(rewrite Le;cbn[Yajt List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as <-;injection Lb as <-;exact Nm. }
exact(YfRF e u scratchStart de dv dst v Cs ltac:(vm_compute;reflexivity)O Oi Rl So G Rs K D V).
Qed.
End Qdrn.

Module Qdro.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnp QIF Qpj Qh7 QpR QiM QG QhZ Qwm Qau QoM Qax Qbi QJ Qaf Qao QN QT QQ Qab Qae Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yc2H(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_mulmod")|_=>false end.
Example product_after_setup:forallb(YaE Yc2H YN5)(functions guestAst)=true /\
init_spine Yc2H YN5 14 YoD=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ykh5 input ctxt s0 k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p s ->Yc2H p=true ->
okG scratchStart statT s.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
pose proof(YfMu _ _ D)as Init.
destruct(Ya5 _ _ _ _ Site)as[(<- & <-)|(body & main & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & Time);unfold lookup_code in Lookup;
rewrite(proj1 M),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]end.
destruct product_after_setup as(Closed & Scan).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(YahO Yc2H YN5 14 YoD main p s
Closed(proj1 M)Scan Mark Within)as(ready & Boot & At).
pose proof(YgW9 main ready M Base Init Boot)as Rooms.
pose proof(YP _ _ _ _ Boot(M:mapped main))as Ready.
exact(okG_reached(w2n Yy)YBU ready(proj1 Ready)(proj2(proj2 portable_precompiles_after_startup))Rooms p s At).
Qed.
End Qdro.

Module Qdrp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam QcYt Qdrn Qdro Qh7 QvK Qhn QAq QtW Q42 Qpj Qax QG Qao QJ Qaf Qaa QQ Qab QN QT QU Qagq QbU Q3q Ql5 Qwt QLN Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi fcheck.
Theorem Ykh8 {F}(start en:state 64 F)addr:
mapped start ->reached QG.entry_call start YakJ en ->okG scratchStart statT en ->
scratchStart<=w2n addr ->YeI YakJ en addr.
Proof.
intros M Origin Rooms High.
pose proof(YN _ _(proj1 M)_ _ Origin)as C.
destruct product_checked as(Root & All & Stable & Ex & Cl).
assert(HG:forall p s,reached YakJ en p s ->okG scratchStart statT s)by(exact(okG_reached scratchStart YakJ en C Stable Rooms)).
assert(Fall:forall f,Yb68 f=true ->YeTx f=true).
{ intros f Good;unfold Yb68 in Good;apply existsb_exists in Good as(k & K & Eq);
apply bool_decide_spec in Eq;subst k;exact((proj1(forallb_forall YeTx YeTA))All f K). }
assert(Empty:okH scratchStart[]en)by(intros x c a[]).
assert(Shapes:sok[]en)by(intros x sh G;discriminate G).
assert(Stop:forall p s,reached YakJ en p s ->YdNC p=false)by(intros;eapply YaT;eassumption).
assert(Alloc:forall y sh args tl s,reached YakJ en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s At;pose proof(Stop _ _ At)as Bad;discriminate Bad. }
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
apply Y9C;intros q u Visit;pose proof(Stop _ _ Visit)as No;destruct q;try exact Logic.I.
2:{ discriminate No. }
intros dst v Dest Value.
cbn[YdNC]in No;destruct(Yi5 e)eqn:Off;[discriminate No|].
assert(Bound:w2n dst+8*LENGTH(flatten v)<=scratchStart).
{ destruct(reached_split division_boundary YakJ en _ _ Visit)as[(b0 & u0 & A)|(b0 & u0 & p & st & f & xs & b & ls & rt & A & Here & W & Entry & Path)].
- exact(Y67 division_boundary wreq1 spT Yb68 statT scratchStart YakJ en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ _ u dst v A Off Dest Value).
- unfold division_boundary in W;apply bool_decide_spec in W;subst f.
pose proof(Yjv _ _ _ _ _ _ _ A)as At;pose proof(YN _ _ C _ _ At)as Cs.
destruct(YkhW start en st p xs M Origin Rooms At Here)as(-> & -> & mm & n & Hmm & Hn & N18 & Nm & M16).
destruct(YcGF division_boundary wreq1 spT Yb68 statT scratchStart YakJ en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ st _ _ A Here eq_refl)as(rs & Req & Ranges).
rewrite divmnu_req in Req;injection Req as <-.
exact(YixQ st u b ls rt _ _ dst v mm n Cs(HG _ _ At)Hmm Hn N18 Nm M16 Ranges Entry Path Off Dest Value). }
rewrite LENGTH_length in Bound;apply YaCJ;[lia|right;lia].
Qed.
Local Transparent Yi.
Theorem YjdC input ctxt s0 k p st xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p st ->YJ p(strlit "u256_mulmod")xs ->
QJ.entry_call st(strlit "u256_mulmod")xs b ls rt ->scratchStart<=w2n addr ->
YeI b(set_locals ls(dec_clock st))addr.
Proof.
intros D start At Here Entry High.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mark:Yc2H p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Ykh5 input ctxt s0 k p st D At Mark)as Rooms.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(YakJ,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Entry as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Fn Look)as ->.
exact(Ykh8 start _ addr M(YQa _ _ _ _ _ _ _ _ _ At Here Entry _ _(reached_root _ _))Rooms High).
Qed.
End Qdrp.

Module Qdrq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaf Q42 Qaa Qao QN QT QU Qh7 QvK Qhn QaAC QIm Qax Ql5 QJ QbU Qzo QlG Qah9 Qa3 QZ.
Open Scope N_scope.
Definition Yik4:=["alloc";"bit_length64";"bswap64";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"secp256k1_decompress_r";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_sub"].
Definition Ydqr:=map strlit Yik4.
Definition YdzU f:=existsb(fun k=>bool_decide(k=f))Ydqr.
Definition Yemj f:=bool_decide(f=strlit "u256_mulmod") || bool_decide(f=strlit "u256_to_be32").
Definition Ydqt f(xs:list(exp 64)):=if bool_decide(f=strlit "u256_mulmod")then Some[]else wreq1 f xs.
Definition Yemk f:=gspec f.
Definition YbFc:=Yh guestFn_secp256k1_recover.
Definition YfLQ:=fcheck Yemj Ydqt Yemk YdzU[].
Definition Yik1:=Ydqr++map strlit["u256_to_be32";"st_be32";"st_be64";"u256_mulmod";"u256_mul_full";"u256_to_digits";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"mul64x64";"nlz32";"u256_divmod";"u256_mod";"udivmod"].
Definition Yemi f:=existsb(fun k=>bool_decide(k=f))Yik1.
Definition ev_store(p:prog 64):=match p with Store de _=>match Yi5 de with Some _=>true|_=>false end|_=>false end.
Example curve_rooms_checked:
chk Yemj Ydqt Yemk YdzU[] [] [(strlit "out",64)] []YbFc=true /\
forallb YfLQ Ydqr=true /\
excludes_site ev_store Yemi YbFc=true /\forallb(YaE ev_store Yemi)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yik6 {F}(en:state 64 F)addr:=forall p s xs b ls rt,
reached YbFc en p s ->YJ p(strlit "u256_mulmod")xs ->QJ.entry_call s(strlit "u256_mulmod")xs b ls rt ->
YeI b(set_locals ls(dec_clock s))addr.
Local Opaque fcheck Yi guestAst.
Theorem Yik9 {F}(en:state 64 F)out addr:code en=Yi ->
Ya en(strlit "out")out ->w2n out+64<=scratchStart ->scratchStart<=w2n addr ->
(forall y sh xs tl s,reached YbFc en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
Yik6 en addr ->YeI YbFc en addr.
Proof.
intros C O Room High Alloc Mul;destruct curve_rooms_checked as(Root & All & Ex & Cl).
apply(YfCe Yemj Ydqt Yemk YdzU YbFc en[(strlit "out",64)]addr C Root).
- intros f Good. unfold YdzU in Good. apply existsb_exists in Good as(k & K & Eq). apply bool_decide_spec in Eq;subst k. exact((proj1(forallb_forall YfLQ Ydqr))All f K).
- intros x c p[Eq|[]]V;injection Eq as <- <-;unfold Ya in O;rewrite O in V;injection V as <-;exact Room.
- exact Alloc.
- intros de dv u At;pose proof(YaT ev_store Yemi Cl _ _ _ _ C Ex At)as No;cbn[ev_store]in No;destruct(Yi5 de);[discriminate No|reflexivity].
- intros b0 u p s f xs b ls rt A Here W Enter(rs & Req & Ranges).
pose proof(Yjv _ _ _ _ _ _ _ A)as At;pose proof(YN _ _ C _ _ At)as Cs.
apply orb_true_iff in W as[W|W];apply bool_decide_spec in W;subst f;[exact(Mul p s xs b ls rt At Here Enter)|].
destruct xs as[|a[|d[|extra tl]]];cbn[Ydqt wreq1]in Req;try discriminate Req.
injection Req as <-.
assert(Fn:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
destruct(Ydi s _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(w & _ & Ew & _).
exact(YlEX s _ b ls rt addr Cs Enter d w eq_refl Ew(Ranges d 32 w(or_introl eq_refl)Ew)High).
- exact High.
Qed.
End Qdrq.

Module QaCm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Definition no_byte p:=match p:prog 64 with StoreByte _ _=>false|_=>true end.
Lemma YjMO {F}(en u:state 64 F)root de dv:lreach root en(StoreByte de dv)u ->forallb no_byte(subs root)=true ->False.
Proof. intros L Check;pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad. Qed.
Ltac byte_next P L:=
let P' :=fresh "P" in let L':=fresh "L" in
lazymatch type of L with
|lreach(DecCall _ _ _ _ _)_ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & ? & ? & ? & ? & _ & _ & _ & P' & L')];[discriminate Bad|]
|lreach(Dec _ _ _ _)_ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & _ & P' & L')];[discriminate Bad|]
|lreach(Seq _ _)_ _ _=>destruct(tseq _ _ _ _ _ _ _ P L)as[[Bad _]|[Left|(? & _ & P' & L')]];
[discriminate Bad|exfalso;exact(YjMO _ _ _ _ _ Left eq_refl)|]
end;clear P L;rename P' into P;rename L' into L.
Lemma YdEd {F}(s z:state 64 F)xs b ls rt val:code s=Yi ->
QJ.entry_call s(strlit "rlp_list_header_len")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists n,1<=n<=9 /\val=ValWord(n2w n).
Proof.
intros C E Run;pose proof(Qso.entry_sok s _ xs b ls rt C E)as Sh.
destruct(Sh(strlit "payload_len")One ltac:(vm_compute;reflexivity))as(v & Lv & Sv).
destruct(Ya0a _ Sv)as[len ->].
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
pose proof E as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(Ycro(set_locals ls(dec_clock s))z len val C Lv Run).
Qed.
Theorem YjbL input ctxt s0 k en u de dv dst addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YJo en ->lreach YJo en(StoreByte de dv)u ->
eval u de=Some(ValWord dst) ->scratchStart<=w2n addr ->addr<>byte_align dst.
Proof.
intros D start Origin L Dest High.
assert(C:code en=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
pose proof(lreach_sub _ _ _ _ L)as Full.
pose proof(Qa3.lr0 YJo en)as P.
unfold YJo,Yh in L;cbn[guestFn_recover_authority body]in L.
match type of L with lreach ?bd _ _ _=>change(lreach YJo en bd en)in P end.
do 11 byte_next P L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b & ls & rt & val & z & Entry & Alloc & Sh & Got & Tail)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(pre:=st)in * end.
pose proof(YcV _ _ _ _ C P)as Cp.
destruct(YaBO input ctxt s0 k _ _ _ _ pre D(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ P)))
as(hp & Ptr & Low & Ceiling & Al).
destruct(YpR pre _ _ b ls rt _ _ _[ValWord(n2w 128)]Cp Yet Entry eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z(n2w 128)val Cp eq_refl Alloc)
as(base & Hp & Room & Limit & -> & _)end.
change(Yo pre base)in Hp;unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 128:word 64))with 128 in Room.
set(sbuf:=set_var(strlit "buf")_ _)in Got,Tail.
assert(Buf:Ya sbuf(strlit "buf")hp)by(unfold Ya;apply Yni).
clear P L;rename Tail into L.
lazymatch type of L with lreach ?rest _ _ _=>pose proof(Qa3.lr0 rest sbuf)as P end.
repeat lazymatch type of L with
|lreach(DecCall _ _(strlit "rlp_list_header_len")_ _)_ _ _=>fail
|_=>byte_next P L end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(hd & env & sh & v & last & E & Run & _ & Ph & Lh)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(prior:=st)in * end.
assert(B:Ya prior(strlit "buf")hp)by(unfold Ya;lazymatch type of P with lreach ?root ?e _ _=>rewrite(YiQ(strlit "buf")root e _ _ eq_refl P)end;exact Buf).
pose proof(YcV _ _ _ _(YcV _ _ _ _ C Got)P)as Ch.
destruct(YdEd prior last _ hd env sh v Ch E Run)as(n & Bound & ->).
set(after:=set_var(strlit "hl")_ _)in Ph,Lh.
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Lh)as[[Bad _]|(ptr & Eval & Ps & Rest)];[discriminate Bad|].
assert(Hb:Ya after(strlit "buf")hp)by(unfold Ya,after;rewrite Ylx by discriminate;exact B).
assert(Hn:Ya after(strlit "hl")(n2w n))by(unfold Ya;apply Yni).
cbn[eval extra.OPT_MMAP]in Eval;rewrite Hb,Hn in Eval;cbn in Eval;injection Eval as <-.
lazymatch type of Rest with lreach _ ?st _ _=>set(at_start:=st)in * end.
lazymatch type of Rest with lreach ?root ?e _ _=>pose proof(YiQ(strlit "start")root e _ _ eq_refl Rest)as Keep end.
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs YJo)))by(apply filter_In;split;[exact Full|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op Galette.cakeml.compiler.encoders.asm.asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as <- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Keep in Dest;unfold at_start in Dest;rewrite Yni in Dest;cbn in Dest;injection Dest as <-.

intro Eq;subst addr.
match type of High with _<=w2n(byte_align ?x)=>pose proof(YaMF x)as Align end.
change(w2n Yy)with scratchStart in Limit.
change(dimword 64)with 18446744073709551616 in *.
change scratchStart with 2952790016 in *.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Add:w2n(hp+n2w 10)%w=w2n hp+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n(hp+n2w 10-n2w n)%w=w2n hp+10-n)by(rewrite YbzM by(rewrite Add,Nval;lia);rewrite Add,Nval;reflexivity).
assert(Bv:w2n(hp+n2w 10-n2w n-n2w 1)%w=w2n hp+10-n-1).
{ rewrite YbzM by(change(w2n(n2w 1:word 64))with 1;lia);rewrite A;reflexivity. }
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)in Align,High by reflexivity.
rewrite Bv in Align;lia.
Qed.
End QaCm.

Module QcF1.
Import alist.
Import Qh7 QbD.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qc2 QU QN QT QSK QSJ QMr Qfk QCs QbN QdP Qd9.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YfLM {F} (s z t:state 64 F)buf p k:
Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->
evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->
Ya t(strlit "buf")buf /\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros B P A;split;[|exact(proj1(YaS8 s z t p k P A))].
destruct(YcU _ _ _ _ A)as(v & _ & ->).
unfold Ya;rewrite Ysw,Ylx by discriminate;exact B.
Qed.

Lemma Yd8S {F} (s u t:state 64 F)buf p src:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->
w2n p+56<=dimword 64 ->
evaluate(YLT(strlit "rlp_encode_bytes")[loc "p";src;panLang.Const(n2w 20)],s)=(None,u) ->
evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=21 /\Ya t(strlit "buf")buf /\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YapK _ _ _ _ E)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ya9A entry z p(n2w 20)val C D N ltac:(change(20<=55);lia)Fit Run)as(k & Bound & -> & _).
exists k;split;[exact Bound|eapply YfLM;eassumption].
Qed.

Lemma YjNE {F} (s u t:state 64 F)buf p src:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->
w2n p+9<=dimword 64 ->
evaluate(YLT(strlit "rlp_encode_word")[loc "p";src],s)=(None,u) ->
evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9 /\Ya t(strlit "buf")buf /\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YapK _ _ _ _ E)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Acc in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Acc as(_ & Rel);apply bool_decide_spec in Rel.
assert(Sh:shape_of sv=One)by(exact(eq_sym(YaxX _ _ 1%nat _ _ Rel eq_refl eq_refl))).
destruct(Ye4 _ Sh)as(w & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaZw entry z p w val C D W Fit Run)as(k & Bound & -> & _).
exists k;split;[exact Bound|eapply YfLM;eassumption].
Qed.
End QcF1.

Module QaEc.

Import lemmas.
Import extra.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaCm QDK Qao QCz QcF1 Qa3 QdP Qc2 QSK QSJ QU QgM QZ QDo Qd9 QN QT Qab QQ Qah9 Qzo Qadn.
Import finite_map.
Open Scope N_scope.
Local Opaque evaluate Yi.

Ltac next_hash_seq P R Here result :=
let Left:=fresh "Left" in let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(? & result & P' & R')]];
[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Left Here)as Impossible;exact Impossible|];
clear P R;rename P' into P;rename R' into R.

Theorem Yi0I {F}(en u:state 64 F)q args:
code en=Yi ->
(forall y sh xs tl s,lreach YJo en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach YJo en q u ->YJ q(strlit "keccak256")args ->
(exists payload,Ya u(strlit "payload")payload /\w2n payload<=63) /\
(exists h,Ya u(strlit "hl")(n2w h) /\1<=h<=9).
Proof.
intros C HA R Here.
pose proof(Qa3.lr0 YJo en)as P.
unfold YJo,Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach YJo en bd en)in P end.
do 14 adv P R Here.
next_hash_seq P R Here Init.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes.
destruct(YdOG en _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_ & buf & p & off & B & Pc & Fit & Offset & Small).
pose proof(YcV _ _ _ _ C P)as Cb.
next_hash_seq P R Here CallB.
next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit.
destruct(Yd8S _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k & K & B1 & P1).
pose proof(YcV _ _ _ _ C P)as Cw.
next_hash_seq P R Here CallW.
next_hash_seq P R Here AdvW.
assert(S1:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YjNE _ _ _ buf _ _ Cw B1 P1 ltac:(change(dimword 64)with 18446744073709551616;lia)CallW AdvW)as(j & J & B2 & P2).
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(payloadv & V & PP & RR)];[notsite Here|].
destruct(Ycca _ _ _ _ V)as(p2 & b10 & Ep & Eb & ->).
destruct(YHu _ _ _ _ Eb)as(bufv & ten & Ebuf & Eten & Sum);injection Sum as ->.
cbn[eval]in Ep,Ebuf,Eten;rewrite P2 in Ep;rewrite B2 in Ebuf;injection Ep as <-;injection Ebuf as <-;injection Eten as <-.
split.
2:{ destruct(tdec _ _ _ _ _ _ _ _ _ _ PP RR)as[(-> & _)|(hdr & hls & hrt & hv & hz & He & Hr & _ & HP & HR)];[notsite Here|].
destruct(YdEd _ hz _ hdr hls hrt hv(YcV _ _ _ _ C PP)He Hr)as(h & Bound & ->).
exists h;split;[|exact Bound]. unfold Ya.
lazymatch type of HR with lreach ?root ?s _ _=>rewrite(YiQ(strlit "hl")root s _ _ eq_refl HR)end;apply Yr9. }
eexists;split.
- unfold Ya;lazymatch type of RR with lreach ?root ?s _ _=>rewrite(YiQ(strlit "payload")root s _ _ eq_refl RR)end;apply Yni.
- assert(S2:w2n(p+n2w k+n2w j)%w=w2n(p+n2w k)%w+j)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B10:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite YbzM by lia;lia.
Qed.

Theorem YhFd {F}(en u:state 64 F)q args a n out:
code en=Yi ->
(forall y sh xs tl s,lreach YJo en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach YJo en q u ->YJ q(strlit "keccak256")args ->
extra.OPT_MMAP(eval u)args=Some[ValWord a;ValWord n;ValWord out] ->w2n n<=73.
Proof.
intros C HA R Here Av.
destruct(Yi0I en u q args C HA R Here)as[(pay & Pay & S) (h & Hl & H)].
pose proof(Yfo _ _ _ _ _ _ R Here)as I.
change(In args[[Op asm.Sub[loc "start";panLang.Const(n2w 1)];
Op asm.Add[loc "payload";loc "hl";panLang.Const(n2w 1)];loc "h"];
[loc "pt";panLang.Const(n2w 64);loc "h"]])in I.
destruct I as[<-|[<-|[]]];destruct(mmap3 _ _ _ _ _ _ _ Av)as(_ & Len & _).
- cbn[eval loc extra.OPT_MMAP]in Len;rewrite Pay,Hl in Len;injection Len as <-.
change(w2n(pay+(n2w h+(n2w 1+n2w 0)))%w<=73).
rewrite(proj1 WORD_ADD_0).
assert(B:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Yq;change(dimword 64)with 18446744073709551616 in *;
rewrite ?Yq,?B;try lia;change(dimword 64)with 18446744073709551616;lia.
- cbn[eval]in Len;injection Len as <-;vm_compute;discriminate.
Qed.
End QaEc.

Module Qb9W.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaEc QaCm QcF1 QCz QDK Qao Qa3 QdP QU QgM QZ QDo Qd9 QN QT Qzo Qadn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycfs {F}(en:state 64 F):=forall y sh xs tl s,
lreach YJo en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.

Ltac to_address C HA R Here P buf p off B Pc Fit Offset OffBound :=
lazymatch type of R with lreach YJo ?en _ _=>pose proof(Qa3.lr0 YJo en)as P end;
unfold YJo,Yh in R;cbn[guestFn_recover_authority body]in R;
lazymatch type of R with lreach ?bd ?en _ _=>change(lreach YJo en bd en)in P end;
do 14 adv P R Here;
let Init:=fresh in next_hash_seq P R Here Init;
let Bytes:=fresh in pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes;
destruct(YdOG _ _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_ & buf & p & off & B & Pc & Fit & Offset & Small).

Theorem nonce_destination {F}(en st:state 64 F)q xs dst nonce:
code en=Yi ->Ycfs en ->lreach YJo en q st ->YJ q(strlit "rlp_encode_word")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(YcV _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(Yd8S _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k & K & _ & P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YGB in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;
destruct(eval _ _)in Av;[injection Av as <- _|discriminate Av].
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yi1R {F}(en st:state 64 F)q xs dst payload:
code en=Yi ->Ycfs en ->lreach YJo en q st ->YJ q(strlit "rlp_encode_list_header")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord payload] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
lazymatch type of R with lreach ?root ?e _ _=>pose proof(Qa3.lr0 root e)as Loc end.
do 4(let I:=fresh in next_hash_seq Loc R Here I).
destruct(tdecl _ _ _ _ _ _ _ _ _ Loc R)as[(-> & _)|(pay & _ & Pp & Rp)];[notsite Here|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pp Rp)as[(-> & _)|(hd & env & sh & hv & hz & Entry & Run & _ & Ph & Rh)];[notsite Here|].
destruct(YdEd _ hz _ hd env sh hv(YcV _ _ _ _(YcV _ _ _ _ C P)Pp)Entry Run)as(h & Bound & ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Rh)as[(-> & _)|(ptr & Value & Ps & Rest)];[notsite Here|].
lazymatch type of Ph with lreach ?root ?e _ ?prior=>assert(Bh:Ya prior(strlit "buf")buf)
by(unfold Ya;rewrite(YiQ(strlit "buf")root e _ _ eq_refl Ph);exact B)end.
destruct(Ycca _ _ _ _ Value)as(b10 & hword & E10 & Eh & ->).
destruct(YHu _ _ _ _ E10)as(bv & ten & Eb & Et & Sum);injection Sum as ->.
cbn[eval]in Eb,Et,Eh;rewrite Bh in Eb;rewrite Yr9 in Eh;injection Eb as <-;injection Et as <-;injection Eh as <-.
destruct(tseq _ _ _ _ _ _ _ Ps Rest)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YGB in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP eval]in Av;rewrite Yni in Av;destruct(FLOOKUP _ _)in Av;[injection Av as <- _|discriminate Av].
change scratchStart with 2952790016 in Fit|-*.
assert(HeaderWidth:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(BufferOffset:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite YbzM by lia;lia.
Qed.
End Qb9W.

Module QaFh.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qdrp Qdrq QaEc Qb9W QG QLN QN QT QJ Qaf Qaa Qao Qae Qa3 QCz QDK Qd9 QdP QU Qwt QlG QbU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YkAD {F}(en st:state 64 F)q xs b ls rt:
code en=Yi ->Ycfs en ->lreach YJo en q st ->
YJ q(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
b=YbFc /\exists out,Ya(set_locals ls(dec_clock st))(strlit "out")out /\w2n out+64<=scratchStart.
Proof.
intros C HA R Here Entry;pose proof(YcV _ _ _ _ C R)as Cs.
pose proof(Qa3.lr0 YJo en)as P.
unfold YJo,Yh in R;cbn[guestFn_recover_authority body]in R.
lazymatch type of R with lreach ?bd _ _ _=>change(lreach YJo en bd en)in P end.
repeat lazymatch type of R with
|lreach(DecCall(strlit "pt")_ _ _ _)_ _ _=>fail
|lreach(Seq _ _)_ _ _=>let E:=fresh in next_hash_seq P R Here E
|_=>adv P R Here end.
destruct(HA _ _ _ _ _ P)as(hp & Ptr & Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(ba & la & ra & av & az & Ea & Alloc & _ & P1 & R1)];[notsite Here|].
pose proof(YcV _ _ _ _ C P)as Ca.
destruct(YpR _ _ _ ba la ra _ _ _[ValWord(n2w 64)]Ca Yet Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(YdK s0 az(n2w 64)av Ca
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base & Hp & Room & Limit & -> & _)end.
change(w2n Yy)with scratchStart in Room,Limit;
lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 64:word 64))with 64 in Room.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & ->)|(bb & lb & rb & vb & zb & _ & _ & _ & _ & Rest)].
2:{ pose proof(Yfo _ _ _ _ _ _ Rest Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_ <-].
assert(Fn:FLOOKUP Yi(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(YbFc,One)))by(vm_compute;reflexivity).
destruct(Ydi _ _ _ b ls rt _ _ _ 4%nat _ _ Cs Entry Fn eq_refl eq_refl)as(out & -> & E & Out).
cbn[eval]in E;rewrite Yr9 in E;injection E as <-;split;[reflexivity|exists hp;split;[exact Out|lia]].
Qed.
Theorem YjcD input ctxt s0 k en st p xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YJo en ->code en=Yi ->Ycfs en ->
lreach YJo en p st ->YJ p(strlit "secp256k1_recover")xs ->
QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
scratchStart<=w2n addr ->YeI b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C HA Lex Here Entry High.
destruct(YkAD en st p xs b ls rt C HA Lex Here Entry)as(-> & out & O & Room).
refine(Yik9 _ out addr _ O Room High _ _).
- exact(YcV _ _ _ _ C Lex).
- intros y sh args tl u Alloc.
pose proof(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))as At.
pose proof(YQa _ _ _ _ _ _ _ _ _ At Here Entry _ _ Alloc)as Site.
destruct(YaBO input ctxt s0 k _ _ _ _ u D Site)as(hp & Ptr & _ & Low & _);exists hp;auto.
- intros mp ms mx mb ml mr Within Call Enter.
pose proof(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))as At.
exact(YjdC input ctxt s0 k mp ms mx mb ml mr addr D
(YQa _ _ _ _ _ _ _ _ _ At Here Entry _ _ Within)Call Enter High).
Qed.
End QaFh.

Module Qdrr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qam Qc2 QtR QN QT QU Qafy Qagq QbU Qcr QDK QCz Qa3 Qi8 QDo Qao QJ QdP Qd9 QgM QQ QXa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma scalar_store {F}(en st:state 64 F)out de dv d:
code en=Yi ->Ya en(strlit "out")out ->lreach YaRv en(StoreByte de dv)st ->
eval st de=Some(ValWord d) ->w2n out+32<=dimword 64 ->w2n d<w2n out+32.
Proof.
intros C O L Dest Fit.
assert(Os:Ya st(strlit "out")out)by(unfold Ya;rewrite(YiQ(strlit "out")YaRv en _ _ eq_refl L);exact O).
pose proof(Qa3.lr0 YaRv en)as P.
unfold YaRv,Yh in L;cbn[guestFn_u256_to_be_min body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b & ls & rt & val & z & Entry & Run & _ & P1 & R1)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(Yd3j(set_locals ls(dec_clock en))z val C Run)as(n & -> & Small).
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[[Bad _]|(i0 & _ & P2 & R2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ P2 R2)as[[Bad _]|[Left|(w & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qcr.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(Ygmw _ _ _ _ _ Left)as(head & Wi & [[Bad _]|(g & G & Nz & _ & Body)]);[discriminate Bad|].
assert(Ln:Ya head(strlit "len")n).
{ unfold Ya;rewrite(Yfi3 _ YbPj _ _(strlit "len")eq_refl Wi);rewrite Ysw by discriminate;apply Yr9. }
cbn[eval]in G;rewrite Ln in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[idx]| |]|]eqn:I in G;try discriminate G.
injection G as <-;cbn[asm.word_cmp]in Nz;destruct(word_lo idx n)eqn:Less;[|contradiction Nz;reflexivity].
apply WORD_LO in Less.
lazymatch type of Body with lreach ?p ?s _ _=>pose proof(Qa3.lr0 p s)as B end.
destruct(tdecl _ _ _ _ _ _ _ _ _ B Body)as[[Bad _]|(pos & _ & B1 & L1)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ B1 L1)as[[Bad _]|(hd & env & sh & v & last & _ & _ & _ & B2 & L2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ B2 L2)as[[Bad _]|[Leaf|(s3 & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qcr.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_first _ _ _ _ Leaf)as[(Eq & ->)|(p & s & Edge & _)];[injection Eq as -> ->|inversion Edge].
destruct(YHu _ _ _ _ Dest)as(a & j & Ea & Ej & Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Os in Ea;injection Ea as <-;rewrite Ylx,Ysw in Ej by discriminate;
change(FLOOKUP(locals head)(strlit "i")=Some(ValWord j))in Ej;rewrite I in Ej;injection Ej as <-.
rewrite wadd;lia.
Qed.
Theorem Yao2 {F}(en:state 64 F)out addr:
code en=Yi ->Ya en(strlit "out")out ->w2n out+32<=w2n addr ->YeI YaRv en addr.
Proof.
intros C O After;apply Y9C;intros q st Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YaRv)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qcr.lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+ intros d Dest;pose proof(scalar_store en st out _ _ d C O L Dest ltac:(pose proof(w2n_lt addr);lia)).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n d/8*8)in Eq;lia.
- assert(Check:forallb(checked_writer_sites(fun _=>false)(fun _ _=>true)5 p)(callees YaRv)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check f(YI6 _ _ _ _(Qcr.lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YaMV(fun _=>false)(fun _ _=>true)YaRv en addr C ltac:(intros;discriminate)
5 p s f xs b ls rt(Yac _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End Qdrr.

Module Qdrs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QMr Qagq QaY QZ QbU QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YlbC {F}(en:state 64 F)dst len addr:
Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->w2n len<=55 ->
w2n dst<w2n addr ->YKq addr(Yh guestFn_rlp_write_header)en.
Proof.
intros D Len Small After.
unfold Yh;cbn[guestFn_rlp_write_header body];apply Y4m.
- apply Yc7G.
+ apply Y4m.
* apply YYE;[|intros q t Step;inversion Step].
intros actual Dest;cbn[eval]in Dest;rewrite D in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;
change(w2n addr=w2n dst/8*8)in Eq;lia.
* intros;apply YYE;[exact Logic.I|intros q t Step;inversion Step].
+ apply YYE;[exact Logic.I|intros q t Step;inversion Step].
- intros u E;exfalso.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55 <? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(Ya3 _ _ _ _ E)as(z & _ & Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
Qed.
End Qdrs.

Module QaDu.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcr Qc2 QMr Qdrs QN QT QU QJ Qao Qa3 QdP QgM QDK Qd9 QZ Qadn QbU Qagq Qvl Qafy Qah9.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Yfyq {F}(s:state 64 F)dst len b ls rt:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
entry_call s(strlit "rlp_write_header")[loc "dst";panLang.Const(n2w 128);loc "n"]b ls rt ->
b=Yh guestFn_rlp_write_header /\Ya(set_locals ls(dec_clock s))(strlit "dst")dst /\
Ya(set_locals ls(dec_clock s))(strlit "n")len.
Proof.
intros C D N Entry.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
destruct(YpR s _ _ b ls rt _ _ _[ValWord dst;ValWord(n2w 128);ValWord len]C Fn Entry
ltac:(cbn[OPT_MMAP eval loc];rewrite D,N;reflexivity))as(-> & ->).
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem Yg6L {F}(en:state 64 F)dst len addr:
code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->
w2n len<=55 ->w2n dst+1+w2n len<=w2n addr ->YeI YLl en addr.
Proof.
intros C D N Small Room.
assert(Keep:forall p s,lreach YLl en p s ->
Ya s(strlit "dst")dst /\Ya s(strlit "n")len).
{ intros p s R;split;unfold Ya;[rewrite(YiQ(strlit "dst")YLl en p s eq_refl R);exact D|
rewrite(YiQ(strlit "n")YLl en p s eq_refl R);exact N]. }
apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- pose proof(lreach_sub _ _ _ _ L)as Sub;destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YLl)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ Sub)as Bad;discriminate Bad.
+ assert(I:In(StoreByte e e0)(filter(fun x=>match x with StoreByte _ _=>true|_=>false end)(subs YLl)))
by(apply filter_In;auto).
change(In(StoreByte e e0)[StoreByte(loc "dst")(loc "b")])in I;destruct I as[Eq|[]];injection Eq as <- <-.
intros d E;cbn[eval loc]in E;rewrite(proj1(Keep _ _ L))in E;injection E as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
- pose proof(Qa3.lr0 YLl en)as P.
unfold YLl,Yh in Lex;cbn[guestFn_rlp_encode_bytes body]in Lex.
destruct(tseq _ _ _ _ _ _ _ P Lex)as[(-> & _)|[Left|(m & _ & Pm & Rm)]];[notsite Here| |].
{ pose proof(YI6 _ _ _ _(lreach_sub _ _ _ _ Left)Here)as Bad;exact(False_ind _ Bad). }
destruct(Keep _ _ Pm)as(Dm & Nm);pose proof(YcV _ _ _ _ C Pm)as Cm.
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pm Rm)as[(-> & ->)|(hd & env & sh & v & z & He & Run & _ & Pb & Rb)].
+ destruct Here as[<- <-];destruct(Yfyq m dst len b ls rt Cm Dm Nm Entry)as(-> & Db & Nb).
exact(YlbC _ dst len addr Db Nb Small ltac:(lia)_ _ Path).
+ destruct(Yfyq m dst len hd env sh Cm Dm Nm He)as(-> & Dh & Nh).
destruct(Yg6Q _ z dst len v Dh Nh Small Run)as(-> & _).
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Left|(w & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(YI6 _ _ _ _(lreach_sub _ _ _ _ Right)Here)as Bad;exact(False_ind _ Bad). }
apply YGB in Left;destruct Left as(-> & ->);destruct Here as[<- <-].
pose proof Entry as(vs & Av & _).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(Qadn.entry3 _ _ _ _ _ _ _ vs b ls rt(YcV _ _ _ _ C Pb)Fn Av Entry)as(d & src & n & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ad & _ & An).
destruct(YHu _ _ _ _ Ad)as(a & h & Ea & Eh & Sum);injection Sum as ->.
cbn[eval]in Ea,Eh,An;rewrite Ylx in Ea,An by discriminate;rewrite Dm in Ea;rewrite Nm in An;rewrite Yr9 in Eh;injection Ea as <-;injection An as <-;injection Eh as <-.
lazymatch type of Path with reached _ ?s0 _ _=>set(copy:=s0)in * end.
assert(Dc:Ya copy(strlit "dst")(dst+n2w 1)%w)by(unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:Ya copy(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(w2n_lt addr)as Limit.
pose proof(YaCp copy _(w2n len)addr Dc Nc ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(rewrite Yq by lia;lia))as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QaDu.

Module QaE3.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QCz Qdrr QaDu QMr QtR QlG Qc2 QN QT QU Qafy Qagq QbU Qcr QDK Qa3 Qao QJ QdP Qd9 Qae Qat Qam QXa Qadn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ya7A:=Yh guestFn_rlp_put_u256.
Definition YgI9 {F}(en:state 64 F):=forall y sh xs tl s,lreach Ya7A en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma YklG {F}(en st:state 64 F)dst addr q f xs b ls rt:
code en=Yi ->Ya en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->
YgI9 en ->lreach Ya7A en q st ->YJ q f xs ->QJ.entry_call st f xs b ls rt ->
(f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes") -> YeI b(set_locals ls(dec_clock st))addr.
Proof.
intros C D Fit High HA L Here Enter Kind.
pose proof(YcV _ _ _ _ C L)as Cs.
assert(Ds:Ya st(strlit "dst")dst)by(unfold Ya;rewrite(YiQ(strlit "dst")Ya7A en _ _ eq_refl L);exact D).
pose proof(Qa3.lr0 Ya7A en)as P.
unfold Ya7A,Yh in L;cbn[guestFn_rlp_put_u256 body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[(-> & _)|(bm & lm & rm & mv & mz & _ & _ & _ & P1 & R1)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
destruct(HA _ _ _ _ _ P1)as(hp & Ptr & Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & _)|(ba & la & ra & av & az & Ea & Alloc & _ & P2 & R2)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
pose proof(YcV _ _ _ _ C P1)as Ca.
destruct(YpR _ _ _ ba la ra _ _ _[ValWord(n2w 32)]Ca Yet Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(YdK s0 az(n2w 32)av Ca
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base & Hp & Room & Limit & -> & _)end.
change(w2n Yy)with scratchStart in Room,Limit;
lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 32:word 64))with 32 in Room.
assert(Fn:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(YaRv,One)))by(vm_compute;reflexivity).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & ->)|(bt & lt0 & rt0 & nv & nz & Et & Run & _ & P3 & R3)].
- destruct Here as[<- <-];destruct(Ydi _ _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(out & -> & E & Out).
cbn[eval]in E;rewrite Yr9 in E;injection E as <-.
apply(Yao2 _ hp addr);[exact Cs|exact Out|lia].
- pose proof(YcV _ _ _ _ C P2)as Ct;pose proof Et as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Ct Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s0)=_=>destruct(Yhic s0 nz nv Ct Run)as(n & -> & Small)end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> & ->)|(bb & lb & rb & vb & zb & _ & _ & _ & _ & Rest)].
2:{ pose proof(YI6 _ _ _ _(Qcr.lreach_sub _ _ _ _ Rest)Here)as Bad;destruct Kind as[->| ->];cbn in Bad;destruct Bad as[Bad|[]];discriminate Bad. }
destruct Here as[<- <-];pose proof Enter as(vs2 & Av2 & _).
assert(Fb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
destruct(Qadn.entry3 _ _ _ _ _ _ _ vs2 b ls rt Cs Fb Av2 Enter)as(d & src & k & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av2)as(Ed & _ & Ek).
cbn[eval]in Ed,Ek;rewrite Ds in Ed;rewrite Yr9 in Ek;injection Ed as <-;injection Ek as <-.
apply(Yg6L _ dst n addr);[exact Cs| | |lia|lia];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YklQ {F}(en:state 64 F)dst addr:code en=Yi ->Ya en(strlit "dst")dst ->
w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->YgI9 en ->YeI Ya7A en addr.
Proof.
intros C D Fit High HA;apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- assert(Check:forallb(fun x=>match x with Store _ _|StoreByte _ _=>false|_=>true end)(subs Ya7A)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qcr.lreach_sub _ _ _ _ L))as Ok;destruct q;try exact Logic.I;discriminate Ok.
- assert(Check:forallb(fun f=>bool_decide(f=strlit "u256_to_be_min") || bool_decide(f=strlit "rlp_encode_bytes") ||
checked_writer_sites(fun _=>false)(fun _ _=>true)6 p f)(callees Ya7A)=true)by(vm_compute;reflexivity).
pose proof((proj1(forallb_forall _ _))Check f(YI6 _ _ _ _(Qcr.lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:YeI b(set_locals ls(dec_clock s))addr).
{ destruct Mark as[Kind|Read].
- apply(YklG en s dst addr p f xs b ls rt C D Fit High HA Lex Here Entry);destruct Kind as[K|K];apply bool_decide_spec in K;auto.
- exact(YaMV(fun _=>false)(fun _ _=>true)Ya7A en addr C ltac:(intros;discriminate)
6 p s f xs b ls rt(Yac _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QaE3.

Module Qdrt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qakt Qagq QJ Qbi QU QT QN QaY Qzp QbN QA2 QdP QgM QZ QbU QDo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac plain:=apply YYE;[exact Logic.I|intros child child_state Edge0;inversion Edge0].

Lemma YjjL {F}(s:state 64 F)dst i size addr:
Ya s(strlit "dst")dst ->Ya s YauF i ->0<w2n i<=size ->
w2n dst+size<=w2n addr ->YKq addr Ya2h s.
Proof.
intros D I Range After;apply Y4m;[plain|];intros mid Down.
destruct(YcU _ _ _ _ Down)as(v & V & ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as <-.
apply Y4m;[|intros;plain].
apply YYE;[|intros child child_state Edge0;inversion Edge0];intros d E.
destruct(YHu _ _ _ _ E)as(a & j & Ea & Ej & Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Ysw in Ea by discriminate;rewrite D in Ea;rewrite Yni in Ej;injection Ea as <-;injection Ej as <-.
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YbzM;change(w2n(n2w 1:word 64))with 1;lia).
assert(B:w2n(dst+(i-n2w 1))%w<w2n addr)by(rewrite wadd;pose proof(w2n_lt addr);lia).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;
change(w2n addr=w2n(dst+(i-n2w 1))%w/8*8)in Eq;lia.
Qed.

Lemma loop_writes {F} dst size addr:
w2n dst+size<=w2n addr ->forall(s:state 64 F)i,
Ya s(strlit "dst")dst ->Ya s YauF i ->w2n i<=size ->
YKq addr(While(positive_guard YauF)Ya2h)s.
Proof.
intros After s i;remember(w2n i)as rank eqn:Rank;revert s i Rank.
induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s i -> D I Bound q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
assert(Go:forall w,eval s(positive_guard YauF)=Some(ValWord w) ->w<>n2w 0 ->0<w2n i).
{ intros w G NZ;destruct(Ybv8 _ _ _ G NZ)as(j & J & Pos);unfold Ya in J;rewrite I in J;injection J as <-;exact Pos. }
inversion Edge;subst.
- exact(YjjL(dec_clock s)dst i size addr D I(conj(Go _ ltac:(eassumption)ltac:(eassumption))Bound)After _ _ More).
- assert(Pos:0<w2n i)by(eapply Go;eassumption).
match goal with Run:evaluate(Ya2h,dec_clock s)=(?r,?mid),Allowed:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(Ya2h,dec_clock s)=(None,mid))by(destruct Allowed as[->| ->];[exact Run|pose proof(YY6 Ya2h eq_refl _ _ _ Run);contradiction])end.
destruct(Yftx(dec_clock s)u dst i size D I(conj Pos Bound)ltac:(pose proof(w2n_lt addr);lia)Done)as(Du & Iu & _).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YbzM;change(w2n(n2w 1:word 64))with 1;lia).
exact(IH(w2n(i-n2w 1)%w)ltac:(rewrite Pred;lia)_ _ eq_refl Du Iu ltac:(lia)_ _ More).
Qed.

Theorem YhHE {F}(s:state 64 F)dst len addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+w2n len<=w2n addr ->
YKq addr(Yh guestFn_rlp_put_be)s.
Proof.
intros D N After q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
unfold Yh in Edge;cbn[guestFn_rlp_put_be body]in Edge;inversion Edge;subst.
match goal with V:eval s _=Some _ |- _=>cbn[eval]in V;rewrite N in V;injection V as <- end.
lazymatch type of More with reached(Seq ?l ?r) ?st _ _=>refine(Y4m addr l r st _ _ q t More)end.
apply(loop_writes dst(w2n len)addr After _ len);[unfold Ya;rewrite Ysw by discriminate;exact D|apply Yni|lia].
intros;plain.
Qed.
End Qdrt.

Module Qdru.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qc2 Qdrt Qfk Qakt QCs Qagq QJ Qbi QN QT QU QZ QdP QaY QbU Qadn Qd9 QdB QXa Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac plain_leaf:=apply YYE;[exact Logic.I|intros edge_p edge_s edge;inversion edge].

Lemma YgFb {F}(s:state 64 F)dst addr val:
Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YKq addr(StoreByte(loc "dst")val)s.
Proof.
intros D After;apply YYE;[|intros q t Edge;inversion Edge].
intros d E;cbn[eval loc]in E;rewrite D in E;injection E as <-;intro Eq;apply(f_equal w2n)in Eq;
unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
Qed.
Lemma Yf4E {F}(s:state 64 F)dst addr guard v tail:
Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YKq addr tail s ->
YKq addr(Seq(If guard(Seq(StoreByte(loc "dst")v)(panLang.Return(panLang.Const(n2w 1))))Skip)tail)s.
Proof.
intros D After Rest;apply Y4m.
- apply Yc7G;[apply Y4m;[exact(YgFb s dst addr v D After)|intros;plain_leaf]|plain_leaf].
- intros u E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _).
+ destruct(Ya3 _ _ _ _ E)as(z & _ & Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
+ rewrite evaluate_eqn in E;injection E as <-;exact Rest.
Qed.
Lemma Yldc {F} prefix key(s:state 64 F)dst len addr:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w len) ->
len<=8 ->w2n dst+9<=w2n addr ->YKq addr(YdXJ prefix key)s.
Proof.
intros C D Ll Bound After;apply Y4m;[apply(YgFb _ dst _ _ D);lia|].
intros u Write;pose proof(YaEA _ _ _ _ Write)as Lu.
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Lu;exact D).
assert(Lu':Ya u(strlit "ll")(n2w len))by(unfold Ya;rewrite Lu;exact Ll).
apply Y4m;[|intros;plain_leaf].
intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(body & state0 & Edge & More)];[exact Logic.I|].
unfold YbMO in Edge;inversion Edge;subst.
match goal with Entry:entry_call u _ _ _ _ _ |- _=>pose proof Entry as(vs & Av & _);
assert(Fn:FLOOKUP Yi(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_rlp_put_be,One)))by(vm_compute;reflexivity);
destruct(Qadn.entry3 u _ _ _ _ _ _ vs _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Write)C)Fn Av Entry)as(d & v & n & -> & -> & ->)end.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed & _ & En);rewrite(Ybc _ _ _ _ Du)in Ed;injection Ed as <-.
change(eval u(loc "ll")=Some(ValWord(n2w len)))in Lu';rewrite Lu' in En;injection En as <-.
lazymatch type of More with reached _ ?s0 _ _=>set(en:=s0)in * end.
refine(YhHE en(dst+n2w 1)%w(n2w len)addr _ _ _ _ _ More).
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- pose proof(w2n_lt addr);rewrite Yq by lia;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.

Lemma Ygn7 {F} prefix key(s:state 64 F)dst w addr:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s key w ->w2n dst+9<=w2n addr ->
YKq addr(Ycsr prefix key)s.
Proof.
intros C D W After q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(body & state0 & Edge & More)];[exact Logic.I|].
unfold Ycsr in Edge;inversion Edge;subst.
- match goal with Entry:entry_call s _ _ ?pc ?ls ?rt |- _=>
pose proof(YaMV(fun _=>false)(fun _ _=>true)
(Ycsr prefix key)s addr C ltac:(intros;discriminate)2
(Ycsr prefix key)s _ _ pc ls rt(reached_root _ _)(conj eq_refl eq_refl)eq_refl Entry)as Safe end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 Safe _ _ _ d v More)|exact(fun d=>proj2 Safe _ _ _ d More)].
- assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call s _ _ ?pc ?ls ?rt,Run:evaluate(?pc,_)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YpR s _ _ pc ls rt _ _ _[ValWord w]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite W;reflexivity))as(-> & ->);
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yc6P en z w v
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Run)as(n & -> & Small)end;
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C)end.
lazymatch type of More with reached _ ?st _ _=>refine(Yldc prefix key st dst n addr Cz _ _ Small After q t More)end.
+ unfold Ya;rewrite Ylx by discriminate;exact D.
+ unfold Ya;apply Yr9.
Qed.
Theorem YlRf {F}(en:state 64 F)dst w addr:
code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "w")w ->w2n dst+9<=w2n addr ->
YeI Y4M en addr.
Proof.
intros C D W After;apply Y9C;do 2(apply(Yf4E en dst addr);[exact D|lia|]).
exact(Ygn7(Op asm.Add[panLang.Const(n2w 128);loc "ll"])(strlit "w")en dst w addr C D W After).
Qed.
Theorem header_writes {F}(en:state 64 F)dst n addr:
code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "n")n ->w2n dst+9<=w2n addr ->
YeI(Yh guestFn_rlp_write_header)en addr.
Proof.
intros C D N After;apply Y9C;apply(Yf4E en dst addr);[exact D|lia|].
exact(Ygn7(Op asm.Add[loc "base";panLang.Const(n2w 55);loc "ll"])(strlit "n")en dst n addr C D N After).
Qed.
End Qdru.

Module QaDv.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qdru Qb9W QCs QCz Qa3 Qao QJ Qbi Qagq QbU Qzo Qd9 QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac param_word:=unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.

Lemma Yjuu {F}(en:state 64 F)dst n addr:
code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "payload_len")n ->
w2n dst+9<=w2n addr ->YeI(Yh guestFn_rlp_encode_list_header)en addr.
Proof.
intros C D N Room;apply Y9C;intros q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(body & x & Edge & More)];[exact Logic.I|].
unfold Yh in Edge;cbn[guestFn_rlp_encode_list_header panLang.body]in Edge;inversion Edge;subst.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call en _ _ ?pc ?ls ?rt |- _=>destruct(YpR en _ _ pc ls rt _ _ _
[ValWord dst;ValWord(n2w 192);ValWord n]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite D,N;reflexivity))as(-> & ->)end.
lazymatch type of More with reached _ ?s0 _ _=>pose proof(header_writes s0 dst n addr C ltac:(param_word)ltac:(param_word)Room)as S end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v More)|exact(fun d=>proj2 S _ _ _ d More)].
Qed.
Theorem YkAB {F}(en st:state 64 F)p f xs b ls rt addr:
code en=Yi ->Ycfs en ->lreach YJo en p st ->YJ p f xs ->
QJ.entry_call st f xs b ls rt ->(f=strlit "rlp_encode_word" \/f=strlit "rlp_encode_list_header") ->
scratchStart<=w2n addr ->YeI b(set_locals ls(dec_clock st))addr.
Proof.
intros C HA Lex Here Entry Kind High;pose proof(YcV _ _ _ _ C Lex)as Cs;pose proof Entry as(vs & Av & _).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
destruct(Qzo.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & w & -> & -> & ->).
pose proof(nonce_destination en st p xs dst w C HA Lex Here Av).
apply(YlRf _ dst w addr);[exact Cs|param_word|param_word|lia].
- assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(Qzo.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & n & -> & -> & ->).
pose proof(Yi1R en st p xs dst n C HA Lex Here Av).
apply(Yjuu _ dst n addr);[exact Cs|param_word|param_word|lia].
Qed.
End QaDv.

Module Qad6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.

Import alist.

Import QaFh Qwt QaE3 QlG QaDv QaDu QMr QaCm QaEc QaCl QaEC Qavw Qays.
Example recovery_calls_checked:forall p,forallb(fun f=>
bool_decide(f=strlit "secp256k1_recover") || bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") || bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes") || bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "memcpy") ||
checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)(callees YJo)=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Lemma YkAq {F}(en st:state 64 F)p xs b ls rt addr:
code en=Yi ->lreach YJo en p st ->YJ p(strlit "rlp_encode_bytes")xs ->
QJ.entry_call st(strlit "rlp_encode_bytes")xs b ls rt ->
rlp_only st(strlit "rlp_encode_bytes")xs ->scratchStart<=w2n addr ->
YeI b(set_locals ls(dec_clock st))addr.
Proof.
intros C Lex Here Entry Room High.
pose proof(Yfo _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]];pose proof Entry as(vs & Av & _).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
pose proof(YcV _ _ _ _ C Lex)as Cs.
destruct(Qadn.entry3 st _ _ _ _ _ _ vs b ls rt Cs Fn Av Entry)as(dst & src & n & -> & -> & ->).
pose proof(Room eq_refl dst src n Av)as Bound.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(_ & _ & Len);cbn[eval]in Len;injection Len as <-.
apply(Yg6L _ dst(n2w 20)addr);[exact Cs| | | |].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change(20<=55);lia.
- lia.
Qed.
Lemma YkAG input ctxt s0 k en st p xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YJo en ->code en=Yi ->lreach YJo en p st ->
YJ p(strlit "rlp_put_u256")xs ->QJ.entry_call st(strlit "rlp_put_u256")xs b ls rt ->
YeUN st(strlit "rlp_put_u256")xs ->scratchStart<=w2n addr ->YeI b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C Lex Here Entry Room High.
pose proof(Yfo _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 0)])]])in I.
destruct I as[<-|[]];pose proof(YcV _ _ _ _ C Lex)as Cs.
assert(Fn:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Ya7A,One)))by(vm_compute;reflexivity).
destruct(Ydi st _ _ b ls rt _ _ _ 0%nat _ _ Cs Entry Fn eq_refl eq_refl)as(dst & -> & E & Dst).
pose proof Entry as(vs & Av & _);cbn[OPT_MMAP]in Av;rewrite E in Av;destruct(eval st _)as[v|]eqn:V in Av;[injection Av as <-|discriminate Av].
assert(Bound:w2n dst+41<=scratchStart)by(apply(Room eq_refl dst v);cbn[OPT_MMAP];rewrite E,V;reflexivity).
apply(YklQ _ dst addr);[exact Cs|exact Dst|exact Bound|exact High|].
intros y sh args tl u Alloc.
assert(At:reached QG.entry_call start p st)by(exact(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))).
pose proof(YQa _ _ _ _ _ _ _ _ _ At Here Entry _ _(Yac _ _ _ _ Alloc))as Site.
destruct(YaBO input ctxt s0 k _ _ _ _ u D Site)as(hp & Ptr & _ & Low & _);exists hp;auto.
Qed.
Theorem YdAU input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YJo en ->scratchStart<=w2n addr ->
YeI YJo en addr.
Proof.
intros D start Origin High.
assert(C:code en=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
assert(HA:forall y sh args tl u,lreach YJo en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=scratchStart).
{ intros y sh args tl at_alloc Alloc.
destruct(YaBO input ctxt s0 k y sh args tl at_alloc D
(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Alloc)))as(hp & Ptr & _ & Bound & _).
exists hp;auto. }
apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & st & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YJo)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+ intros dst Dest;exact(YjbL input ctxt s0 k en u _ _ dst addr D Origin L Dest High).
- pose proof((proj1(forallb_forall _ _))(recovery_calls_checked p)f(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:YeI b(set_locals ls(dec_clock st))addr).
{ destruct Mark as[[[[[[Writer|Put]|Measured]|Bytes]|Hash]|Copy]|Read].
- apply bool_decide_spec in Writer;subst f;exact(YjcD input ctxt s0 k en st p xs b ls rt addr D Origin C HA Lex Here Entry High).
- apply bool_decide_spec in Put;subst f;exact(YkAG input ctxt s0 k en st p xs b ls rt addr D Origin C Lex Here Entry
(proj2(proj2(YeVq en p st _ xs C HA Lex Here)))High).
- apply(YkAB en st p f xs b ls rt addr C HA Lex Here Entry);[destruct Measured as[M|M];apply bool_decide_spec in M;auto|exact High].
- apply bool_decide_spec in Bytes;subst f;exact(YkAq en st p xs b ls rt addr C Lex Here Entry
(YgKr en st p xs C HA Lex Here)High).
- apply bool_decide_spec in Hash;subst f;pose proof Entry as(vs & Av & _).
destruct(Qadn.entry3 st _ _ _ _ _ xs vs b ls rt(YcV _ _ _ _ C Lex)k_decls Av Entry)as(a & n & out & -> & _ & _).
refine(YeAH input ctxt s0 k p st xs b ls rt addr D
(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))Entry _ n out Av eq_refl eq_refl _ _ High).
+ pose proof(YhFd en st p xs a n out C HA Lex Here Av);change(dimword 64)with 18446744073709551616;lia.
+ destruct(YeVq en p st _ xs C HA Lex Here)as(_ & (Hash & _) & _);exact(Hash eq_refl _ _ _ Av).
- apply bool_decide_spec in Copy;subst f.
destruct(YeVq en p st _ xs C HA Lex Here)as(Bulk & _).
exact(YdOY st xs b ls rt addr(YcV _ _ _ _ C Lex)Entry Bulk High).
- exact(YaMV(fun _=>false)(fun _ _=>true)YJo en addr C ltac:(intros;discriminate)
12 p st f xs b ls rt(Yac _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qad6.

Module QaCH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.

Import QaAS QaCm.
Definition YdyO(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(k=strlit "hl")&&bool_decide(f=strlit "rlp_list_header_len")|_=>false end.
Definition YdyY(p:prog 64):=match p with StoreByte _ _=>true|Call _ f _=>bool_decide(f=strlit "rlp_encode_list_header")|_=>false end.
Definition YcSI:=match List.find YdyO(subs YkB)with
|Some(DecCall _ _ _ _(Dec _ _ _ tail))=>tail|_=>Skip end.
Definition Yhah:exp 64:=Op asm.Sub[Op asm.Add[Var Local(strlit "buf");Const(n2w 10)];Var Local(strlit "hl")].
Definition Ybli:=Dec(strlit "start")One Yhah YcSI.
Definition Ycq5:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local(strlit "payload")]Ybli.
Example header_position_checks:
inside_mark YdyO YdyY YkB=true /\
filter YdyO(subs YkB)=[Ycq5] /\
keeps_local(strlit "buf")YcSI&&nobind(strlit "buf")YcSI=true /\
keeps_local(strlit "start")YcSI&&nobind(strlit "start")YcSI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YgPC {F}(en u:state 64 F)q low:
code en=Yi ->YaG low(globals en) ->lreach YkB en q u ->YdyY q=true ->
exists ptr,Ya u(strlit "start")ptr /\ low+1<=w2n ptr /\ w2n ptr+9<=w2n Yy.
Proof.
intros C Floor Lex Use.
assert(Sign:YbAI signing_buffer q=true).
{ clear -Use;destruct q;try discriminate Use;try reflexivity.
cbn[YdyY]in Use;apply bool_decide_spec in Use;subst;reflexivity. }
destruct(Ycyj signing_buffer en u q low C Floor Lex Sign)as(buf & Buf & Lo & Hi).
destruct header_position_checks as(Inside & Sites & SafeBuf & SafePtr).
destruct(YZI _ _ _ _ _ _ Inside Lex Use)as(bind & pre & Mark & Visit & Tail).
assert(I:In bind(filter YdyO(subs YkB)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[-> _]|(b & ls & rt & val & z & Entry & Run & _ & P & Rest)];[discriminate Use|].
destruct(YdEd pre z _ b ls rt val(YcV _ _ _ _ C Visit)Entry Run)as(n & Size & ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ P Rest)as[[-> _]|(ptr & Value & _ & Body)];[discriminate Use|].
pose proof(YiQ _ _ _ _ _ SafeBuf Body)as Bk.
change(Ya u(strlit "buf")buf)in Buf;unfold Ya in Buf;rewrite Bk in Buf.
cbn[set_var set_locals locals]in Buf;rewrite !FLOOKUP_UPDATE in Buf.
change(FLOOKUP(locals pre)(strlit "buf")=Some(ValWord buf))in Buf.
cbn[Yhah eval extra.OPT_MMAP set_var set_locals locals]in Value;rewrite !FLOOKUP_UPDATE in Value.
cbn in Value;rewrite Buf in Value;injection Value as <-.
eexists;split;[unfold Ya;rewrite(YiQ _ _ _ _ _ SafePtr Body);apply Yni|].
change(w2n buf+128<=w2n Yy)in Hi.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;pose proof(w2n_lt Yy);lia).
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)by reflexivity.
rewrite YbzM by lia;lia.
Qed.

Theorem YkAs {F}(en u:state 64 F)de dv dst cell:
code en=Yi ->YaG(w2n cell+8)(globals en) ->
lreach YkB en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->cell<>byte_align dst.
Proof.
intros C Floor Lex Dest.
destruct(YgPC en u _ _ C Floor Lex eq_refl)as(ptr & Start & Low & High).
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs YkB)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Lex)|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as <- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Start in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n cell=w2n(ptr-n2w 1)%w/8*8)in Eq;rewrite YbzM in Eq by(change(w2n(n2w 1:word 64))with 1;lia).
change(w2n(n2w 1:word 64))with 1 in Eq;lia.
Qed.
End QaCH.

Module QaDw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Import Qjv Qpq QG QcS Qan Qaj Qjr QbY Qlb Qf1.
Import Qd1 Qis Qqw Qag QaV Qbr Qad6 QaCH QaAS QatX Qyg Qbw.

Definition YeYb(q:prog 64):=Ysa q || match q with StoreByte _ _=>true|_=>false end.
Definition YdQB f:=bool_decide(f=strlit "secp256k1_recover") ||
bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||
bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes").
Example recovery_control_checked:YeM YeYb(fun _=>true)YkB=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgPI {F}(start en:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkB en ->
YaG(w2n cell+8)(globals en) ->w2n YF<=w2n cell ->
(forall q f xs u b ls rt out t,YdQB f=true ->lreach YkB en q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell) ->
forall out t,evaluate(YkB,en)=(out,t) ->YaU out ->memory t cell=memory en cell.
Proof.
intros M Base Root Floor Above Pending out t Run Flow.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
set(P:=fun u:state 64 F=>memory u cell=memory en cell).
assert(Move:forall x y:state 64 F,Yx y=Yx x ->P x ->P y).
{ intros x y Eq H;injection Eq as Mem _;unfold P in *;now rewrite Mem. }
refine(Yawx YkB en P Move YeYb(fun _=>true)_ _ _ recovery_control_checked
en out t ltac:(constructor)eq_refl Run Flow).
- intros q Leaf;unfold YeYb in Leaf;apply Bool.orb_true_iff in Leaf as[N|B].
+ exact(ProofBatch0063.Qis.YcYJ _ _ P Move C q N).
+ destruct q;try discriminate B;intros u result v Lex Old Eval _.
assert(S:YeI(StoreByte e e0)u cell).
{ split;intros a val s dst;intro H.
- intros R;exfalso;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(? & ? & Bad & _)];inversion Bad.
- destruct(Ya5 _ _ _ _ H)as[(Eq & ->)|(p & st & Bad & _)];[injection Eq as <- <-|inversion Bad].
exact(YkAs en _ _ _ dst cell C Floor Lex). }
exact(eq_trans(proj1(YcA5 _ _ _ S) (StoreByte e e0)eq_refl _ _ _(reached_root _ _)Eval)Old).
- intros q f xs _ Here u b ls rt result v Lex Old Enter Ev Good.
refine(eq_trans _ Old).
pose proof((proj1(forallb_forall _ _))(recovery_calls_checked q)f
(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
change(YdQB f || bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "memcpy") ||
checked_writer_sites(fun _=>false)(fun _ _=>true)12 q f=true)in Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(Cu:code u=Yi)by exact(YcV _ _ _ _ C Lex).
assert(Cell:YeI b(set_locals ls(dec_clock u))cell ->memory v cell=memory u cell).
{ intros[Ws Bs];refine(YcLy b(set_locals ls(dec_clock u))cell 0 Cu _(b,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Enter)_ v Ev(N.le_0_l _)).
split;[intros a val st dst vv R _;exact(Ws _ _ _ _ _ R)|intros a val st dst R _;exact(Bs _ _ _ _ R)]. }
destruct Mark as[[[Rest|Hash]|Copy]|Read].
+ exact(Pending _ _ _ _ _ _ _ _ _ Rest Lex Here Enter Ev Good).
+ apply bool_decide_spec in Hash;subst f;exact(YkAz _ _ _ _ _ _ _ _ _ _ _ M Base Root Floor Above Lex Here Enter Ev Good).
+ apply bool_decide_spec in Copy;subst f;apply Cell;exact(YkAu _ _ _ _ _ _ _ _ C Floor Lex Here Enter).
+ apply Cell;exact(YaMV(fun _=>false)(fun _ _=>true)YkB en cell C ltac:(intros;discriminate)
12 q u f xs b ls rt(Yac _ _ _ _ Lex)Here Read Enter).
Qed.
End QaDw.

Module QaDx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.

Import QaAS QaCm.
Import alist.
Import QaCH Qbrj QtS Qj6 QaV Qbc QaDv.
Definition Yi2E(p:prog 64):=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "rlp_encode_list_header"))|_=>true end.
Example header_site_forms:forallb Yi2E(subs YkB)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgPB {F}(en u t:state 64 F)q xs b ls rt out cell:
code en=Yi ->YaG(w2n cell+8)(globals en) ->
lreach YkB en q u ->YJ q(strlit "rlp_encode_list_header")xs ->
QJ.entry_call u(strlit "rlp_encode_list_header")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(YcV _ _ _ _ C Lex)as Cu.
pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(YmM 6(strlit "rlp_encode_list_header")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:YdyY q=true).
{ pose proof(proj1(forallb_forall _ _)header_site_forms q(lreach_sub _ _ _ _ Lex))as Form.
clear -Here Form;destruct q;try contradiction;destruct Here as[-> _];[reflexivity|discriminate Form]. }
destruct(YgPC en u q _ C Floor Lex Use)as(ptr & Start & Low & High).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(Qzo.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & n & -> & -> & ->).
pose proof(Yfo _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "start");Var Local(strlit "payload")]])in I.
destruct I as[<-|[]];cbn[OPT_MMAP eval]in Av;rewrite Start in Av;destruct(FLOOKUP _ _)in Av;[injection Av as <- _|discriminate Av].
lazymatch type of Run with evaluate(_,?s)=_=>destruct(Ygjn s t ptr n rv Cu
ltac:(param_word)ltac:(param_word)ltac:(pose proof(w2n_lt Yy);lia)Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End QaDx.

Module QaDy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.

Import QaAS QaCm.
Import alist.
Import QaCH Qbrj QtS Qj6 QaV Qbc QaDv.
Import Qb9W QMr QCs Qadn QlG Ql6 QaDu.
Lemma YgPv {F}(en:state 64 F)low:
code en=Yi ->YaG low(globals en) ->Ycfs en.
Proof.
intros C Floor y sh xs tl s At.
destruct(Yo8 YdhD YkB en s(DecCall y sh(strlit "alloc")xs tl)low
(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)Floor(Yac _ _ _ _ At)eq_refl)as(h & H & _ & Cap).
exists h;split;assumption.
Qed.

Theorem YgPw {F}(en u t:state 64 F)q xs b ls rt out cell:
code en=Yi ->YaG(w2n cell+8)(globals en) ->
lreach YkB en q u ->YJ q(strlit "rlp_encode_bytes")xs ->
QJ.entry_call u(strlit "rlp_encode_bytes")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(YcV _ _ _ _ C Lex)as Cu;pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(YmM 8(strlit "rlp_encode_bytes")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:YbAI signing_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(Ycyj signing_buffer en u q _ C Floor Lex Use)as(base & Buf & Low & High).
destruct(YdOG en u q xs C(YgPv _ _ C Floor)Lex Here)as(_ & buf & p & off & B & Pc & Fit & Offset & Small).
change(Ya u(strlit "buf")base)in Buf;unfold Ya in Buf,B;rewrite B in Buf;injection Buf as <-.
pose proof(Yfo _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
destruct(Qadn.entry3 u _ _ _ _ _ _ vs b ls rt Cu Fn Av Enter)as(dst & src & n & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed & _ & Len);cbn[eval]in Len,Ed;rewrite Pc in Ed;injection Ed as <-;injection Len as <-.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(Ya9A s t p(n2w 20)rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change(20<=55);lia)ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End QaDy.

Module QaDP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.

Import QaAS QaCm.
Import alist.
Import QaCH Qbrj QtS Qj6 QaV Qbc QaDv.
Import QMr QCs Qadn QlG Ql6 QaDu.
Import QaDy QcF1 Qb9W QaEc Qfk.
Theorem YkAC {F}(en st:state 64 F)q xs dst nonce low:
code en=Yi ->YaG low(globals en) ->lreach YJo en q st ->YJ q(strlit "rlp_encode_word")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->low<=w2n dst /\ w2n dst+9<=scratchStart.
Proof.
intros C Floor R Here Av;pose proof(YgPv _ _ C Floor)as HA;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as AtBytes.
destruct(Ycyj signing_buffer en _ _ low C Floor AtBytes eq_refl)as(base & Buf & Lo & _).
change(Ycg2 signing_buffer)with(strlit "buf")in Buf;unfold Ya in B,Buf;rewrite B in Buf;injection Buf as <-.
pose proof(YcV _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(Yd8S _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k & K & _ & P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YGB in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;
destruct(eval _ _)in Av;[injection Av as <- _|discriminate Av].
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YgPG {F}(en u t:state 64 F)q xs b ls rt out cell:
code en=Yi ->YaG(w2n cell+8)(globals en) ->
lreach YkB en q u ->YJ q(strlit "rlp_encode_word")xs ->
QJ.entry_call u(strlit "rlp_encode_word")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(YcV _ _ _ _ C Lex)as Cu;pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(YmM 6(strlit "rlp_encode_word")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
destruct(Qzo.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & w & -> & -> & ->).
destruct(YkAC en u _ _ _ _ _ C Floor Lex Here Av)as(Lo & Hi).
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YaZw s t dst w rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change scratchStart with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia)Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);now left.
Qed.
End QaDP.

Module Qdrv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.

Import QaAS QaCm.
Import alist.
Import QaCH Qbrj QtS Qj6 QaV Qbc QaDv.
Import Qb9W QMr QCs Qadn QlG Ql6 QaDu.
Import list.
Import QOM QaL QMr QtR Qfk QaB QbL QdQ.
Lemma YklM {F}(s t:state 64 F)(d hp cell:word 64)ret:code s=Yi ->Ya s(strlit "dst")d ->w2n d+56<=dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
w2n cell+8<=w2n hp ->w2n cell+8<=w2n d ->
evaluate(Yh guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros C D Fit Hp Hl HpLo DLo E;unfold Yh in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n Yy)with 2952790016 in Hl.
 
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs1 & pc1 & ls1 & sh1 & mk & z1 & u1 & Args1 & Look1 & B1 & E1 & ->).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as <-.
assert(Fm:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as <- <- <-|discriminate Look1].
unfold Yh in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp)end.
destruct(Yly _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=Yi)by exact C.
 
destruct(Ya8 _ _ _ _ _ _ _ _ E1)as(vs2 & pc2 & ls2 & sh2 & tv & z2 & u2 & Args2 & Look2 & B2 & E2 & ->).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite C1,Yet in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>
destruct(YdK st z2(n2w 32)tv C1 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)
as(p0 & Hp0 & _ & _ & -> & AllocMem & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=Yi)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
 
destruct(Ya8 _ _ _ _ _ _ _ _ E2)as(vs3 & pc3 & ls3 & sh3 & nv & z3 & u3 & Args3 & Look3 & B3 & E3 & ->).
assert(Lt2:FLOOKUP(locals s2)(strlit "tmp")=Some(ValWord hp))by(unfold s2;exact(Yr9 _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Lt2 in Args3.
destruct(FLOOKUP(locals s2)(strlit "v"))as[vv|]in Args3;[|discriminate Args3];injection Args3 as <-.
assert(Ftb:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look3;rewrite C2,Ftb in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of B3 with evaluate(_,?st)=_=>
destruct(YbPi st z3 hp nv C2 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(change(dimword 64)with 18446744073709551616;lia)B3)as(len & -> & Len & _ & ScalarMem)end.
set(s3:=set_var(strlit "n")_ _)in E3.
assert(C3:code s3=Yi)by(unfold s3;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B3);exact C2).
 
destruct(Ya8 _ _ _ _ _ _ _ _ E3)as(vs4 & pc4 & ls4 & sh4 & wv & z4 & u4 & Args4 & Look4 & B4 & E4 & ->).
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(ValWord d))by(unfold s3,s2,s1;rewrite !Ylx by discriminate;exact D).
assert(Lt3:FLOOKUP(locals s3)(strlit "tmp")=Some(ValWord hp))by(unfold s3;rewrite Ylx by discriminate;exact Lt2).
assert(Ln3:FLOOKUP(locals s3)(strlit "n")=Some(ValWord len))by(unfold s3;exact(Yr9 _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Ld3,Lt3,Ln3 in Args4;injection Args4 as <-.
assert(Frb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look4;rewrite C3,Frb in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- <- <-|discriminate Look4].
lazymatch type of B4 with evaluate(_,?st)=_=>
destruct(Ya9A st z4 d len wv C3
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(lia)Fit B4)as(k & Kb & -> & _ & BytesMem)end.
 
set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>QaB.YaB _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5 & Rel & Ret).
destruct(call_none _ _ _ _ Rel)as(b5 & ls5 & rt5 & v5 & z5 & En5 & Eb5 & ->).
pose proof En5 as(vals & _ & Lookup & _).
assert(C4:code s4=Yi)by(unfold s4;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B4);exact C3).
rewrite C4 in Lookup.
assert(Rm:memory z5 cell=memory s4 cell)by exact(YaRl b5(set_locals ls5(dec_clock s4))
(Yij cell(memory s4 cell))3 C4(strlit "heap_release")vals b5 ls5 rt5 ltac:(vm_compute;reflexivity)Lookup _ _ _(reached_root _ _)Eb5 eq_refl).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _ <-.
change(memory z5 cell=memory s cell);rewrite Rm.
change(memory z4 cell=memory s cell);rewrite(BytesMem cell(or_introl DLo)).
change(memory z3 cell=memory s cell);rewrite(ScalarMem cell(or_introl HpLo)).
change(memory z2 cell=memory s cell);rewrite AllocMem;reflexivity.
Qed.
End Qdrv.

Module QaDQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.

Import QaAS QaCm.
Import alist.
Import QaCH Qbrj QtS Qj6 QaV Qbc QaDv.
Import Qb9W QMr QCs Qadn QlG Ql6 QaDu.
Import list.
Import QOM QaL QMr QtR Qfk QaB QbL QdQ.
Import Qdrv QaE3 QaAS.
Theorem YgPL {F}(e u t:state 64 F)q args b ls rt out cell:
code e=Yi ->YaG(w2n cell+8)(globals e) ->
lreach YkB e q u ->YJ q(strlit "rlp_put_u256")args ->
QJ.entry_call u(strlit "rlp_put_u256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros Ce Floor R Here Entry Run Flow;pose proof(YcV _ _ _ _ Ce R)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Entry as(vs & _ & Look & _);rewrite Cu in Look;exfalso.
exact(YmM 9(strlit "rlp_put_u256")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
unfold YkB in R.
pose proof(Qa3.lr0(Yh guestFn_recover_authority)e)as P.
unfold Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
 
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(b12 & ls12 & rt12 & v12 & z12 & En12 & E12 & Sh12 & P12 & R12)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?st=>set(s11:=st)in * end.
destruct(Yo8 YdhD YkB e s11 _(w2n cell+8) (proj2 alloc_floor_checks)Ce(proj1 alloc_floor_checks)Floor(Yac _ _ _ _ P)eq_refl)as(hp & Hp & Earlier & Hle).
assert(C11:code s11=Yi)by exact(YcV _ _ _ _ Ce P).
destruct(YpR s11 _ _ b12 ls12 rt12 _ _ _[ValWord(n2w 128)]C11 Yet En12 eq_refl)as(-> & ->).
lazymatch type of E12 with evaluate(_,?st)=_=>
destruct(YdK st z12(n2w 128)v12 C11 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)E12)
as(p0 & Hp0 & Room & Lim & -> & _ & Glob)end.
change(FLOOKUP(globals s11)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
change(w2n Yy)with 2952790016 in Room,Lim;change(w2n Yy)with 2952790016 in Hle.
specialize(Room ltac:(lia));change(w2n(n2w 128:word 64))with 128 in Room.
set(q0:=Yaa hp(n2w 128))in Room,Lim,Glob.
set(s12:=set_var(strlit "buf")_ _)in P12,R12.
 
destruct(tdecl _ _ _ _ _ _ _ _ _ P12 R12)as[(-> & _)|(vp & Evp & P13 & R13)];[notsite Here|].
destruct(YHu _ _ _ _ Evp)as(aa & bb & La & Lb & ->).
cbn[eval]in La;unfold s12 in La;rewrite Yr9 in La;injection La as <-;cbn[eval]in Lb;injection Lb as <-.
set(s13:=set_var(strlit "p")_ _)in P13,R13.
assert(C13:code s13=Yi)by exact(YcV _ _ _ _ Ce P13).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> & ->)|(subbody & sublocals & subshape & subvalue & substate & _ & _ & _ & _ & Tail)].
2:{ pose proof(Yfo _ _ _ _ _ _ Tail Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_ <-].
assert(Fn:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Ya7A,One)))by(vm_compute;reflexivity).
destruct(Ydi s13 _ _ b ls rt _ _ _ 0%nat _ _ C13 Entry Fn eq_refl eq_refl)as(dst & -> & E & D).
cbn[eval]in E;unfold s13 in E;rewrite Yni in E;injection E as <-.
assert(Off:w2n(hp+n2w 10)%w=w2n hp+10)by(rewrite wadd;[reflexivity|change(dimword 64)with 18446744073709551616;change(w2n(n2w 10:word 64))with 10;lia]).
refine(YklM(set_locals ls(dec_clock s13))t _ q0 cell rv C13 D _ _ _ _ _ Run).
- change(dimword 64)with 18446744073709551616;lia.
- unfold s13,s12;cbn[set_var set_locals dec_clock set_clock globals];rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- lia.
- lia.
Qed.
End QaDQ.

Module QcF2.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Definition before_digit_output_calls(f:funname):=YFF f ||bool_decide(f=strlit "u256_ws_init").
Definition YbS0(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "written" /\ f=strlit "htab_new")|_=>false end.
Example written_workspace_exclusion:
forallb(YaE YbS0 before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_floor_writers:forallb(YaE YbS0 QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ya2m {F} a b(s dest:state 64 F)p:
code s=Yi ->YbS0(Seq a b)=false ->excludes_site YbS0 before_digit_output_calls a=true ->YbS0 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ written_workspace_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YhFg {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yg3=Some(ValWord(n2w 0)) ->
YbS0 p=true ->reached QG.entry_call s p u ->
exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)Yg3=Some(ValWord ws)) /\YaG(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ya2m Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ya2m Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ya2m YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(Ya2m(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(Ya2m(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(Ya2m Yab2 _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(YW8,a)=(None,e))by(unfold YW8;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YP _ _ _ _ Mem M)as Ma.
destruct(YbnZ _ _ None Ma(Yyi entry a M Base Mem)Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),
(Yapk Yf2 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybta e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[intros q t R;exact(Stable q t(Yn _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(Ym0 after_workspace f(w2n ws+640)Cf _ YbS0 workspace_floor_writers
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yaa ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QcF2.

Module Qamc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Q6G QasV QagN QasM Qao1.
Import QatX QaDw QaDx QaDy QaDP QaDQ QaV QLN Qan Qjr Qf1 Qlb Qpq Qdg QfC QaS Qwt QYx.

Import Qdq QiM QcF2.
Definition YaE4:=DecCall(strlit "written")One(strlit "htab_new")Y9O Yazt.
Theorem Yd6r {F}(start en gate:state 64 F)written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
exists pre,reached QG.entry_call start YaE4 pre /\Yo pre written /\reached YaE4 pre Yjc gate.
Proof.
intros M Base Root Path W;pose proof(lr0 Ycy en)as P.
rewrite written_prefix_shape in Path;rewrite written_prefix_shape in P at 2.
do 3(let T:=fresh in let R:=fresh in destruct(tdecl _ _ _ _ _ _ _ _ _ P Path)as[(T & _)|(? & _ & R & T)];
[discriminate T|clear Path P;rename R into P;rename T into Path]).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P Path)as[(Bad & _)|(b & ls & rt & val & z & Entry & Run & _ & _ & Tail)];[discriminate Bad|].
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P))as At.
lazymatch type of At with reached _ _ _ ?u=>set(pre:=u)in * end.
set(binding:=DecCall(strlit "written")One(strlit "htab_new")Y9O Yazt).
destruct constructor_heap_checks as(Wr & Init & End).
destruct(Ya0j start pre Ya29 binding M Base Wr Init eq_refl eq_refl End eq_refl At)
as(tab & Ptr & Low & High & Align).
pose proof(path_mapped _ _ _ _ M At)as Mp.
destruct(YbCv _ _ _ _(proj1 Mp)Entry)as(-> & K & Cap).
destruct(Y4k(set_locals ls(dec_clock pre))z tab 20 24 4 val Mp Ptr Low High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> & _).
unfold Ya in W;rewrite(YiQ(strlit "written")Yazt _ _ _ ltac:(vm_compute;reflexivity)Tail)in W.
rewrite Yni in W;injection W as <-.
exists pre;split;[exact At|split;[exact Ptr|exact(Yac _ _ _ _ Path)]].
Qed.
End Qamc.

Module QaMj.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 Qs0 QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt Qaf.
Import QhV Qez Qba Qbk QaU Qqz QcG Qby QgF Qdg QcI QcL Qai QjZ Qjm Qd8 Qan Qaw QbR Qas7 Qae QQ Qa8 QaW Qab Qbz QaN Qbi QbP Qaa.
Local Opaque guestAst.
Import Qamc QcF2.
Theorem YlTf {F}(start u:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YaE4 u ->Yo u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached YaE4 u p st ->
FLOOKUP(globals st)YaD=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry YaE4 u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ya2m Yf2 _ entry u YaE4(proj1 M0)eq_refl eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(Ya2m Ymg _ a u YaE4(proj1 Ma)eq_refl eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(Ya2m YmB _ b u YaE4(proj1 Mb)eq_refl eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(Ya2m mpt_ssz_start _ c u YaE4(proj1 Mc)eq_refl eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(Ya2m YBP _ d u YaE4(proj1 Md)eq_refl eq_refl eq_refl T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals e)).
{ destruct(YbI _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcpE(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:YjF(Ykk(w2n buf+64))u).
{ refine(Ym0 YDO e(w2n buf+64)Ce _ YbS0 workspace_floor_writers Marks Writes Floor YaE4 u T5 eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold Yo in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce After(Yn _ _ _ _ _ _ T5 Visit)));exact Word.
Qed.
End QaMj.

Module QaED.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Q6G QasV QagN QasM Qao1.
Import QatX QaDw QaDx QaDy QaDP QaDQ QaV QLN Qan Qjr Qf1 Qlb Qpq Qdg QfC QaS Qwt QYx.

Import Qdq QiM QcF2 Qamc.
Theorem YlTm {F}(start en gate:state 64 F)written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
exists ws,w2n ws+640<=w2n written /\forall p u,reached Yjc gate p u ->FLOOKUP(globals u)Yg3=Some(ValWord ws).
Proof.
intros M Base Root Zero Path W.
destruct(Yd6r start en gate written M Base Root Path W)as(pre & At & Ptr & Rest).
destruct(YhFg start pre YaE4 M Base Zero eq_refl At)as(ws & Keep & top & H & Bound).
change(Yo pre top)in H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exists ws;split;[exact(proj1 Bound)|intros p u R;exact(Keep p u(Yn _ _ _ _ _ _ Rest R))].
Qed.
End QaED.

Module QaEE.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr QZ.
Import QYx QaAS QaDq QaCF.
Theorem YhFf {F}(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YkB s ->YjF(Ykk low)s ->
reached YkB s(Yh guestFn_secp256k1_decompress_r)u ->
exists b,Ya u(strlit "out")b /\low<=w2n b /\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U & Written & Decl & Parents & _).
destruct(Ygb Ydq4(fun _=>false)Ydq3 Decl Parents YkB s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:Ydq1 p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(Yc9 _ _ _ _ _ Cs Site Mk)as In;change(YeS Ydq1 YkB)with[YbdG]in In;destruct In as[<-|[]].
destruct(Yc3I YkB[]Ydq2 YeSa(strlit "pr")96 YbdG YbdG
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b & Hb & L & H).
exists b;split;[exact(YfM5 st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.

Theorem YhFn {F} k(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YkB s ->YjF(Ykk low)s ->
reached YkB s(YaJo k)u ->exists b,Ya u(Ybiq k)b /\low<=w2n b /\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(Yc3I YkB(YcvP k)(Yc1U k)(YeRN k)(Ybiq k)
96(YcvN k)(YaJo k)start s u low U ltac:(destruct k;vm_compute;reflexivity)Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.

Theorem Yfr0 {F}wide(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YkB s ->YjF(Ykk low)s ->
reached YkB s(Yc1T wide)u ->
exists b,Ya u(YgDJ wide)b /\low<=w2n b /\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D & Parents & Sites).
destruct(Ygb(Yb6s wide)(fun _=>false)(fun f=>bool_decide(f=YdMq wide))D Parents YkB s u(Yc1T wide)Cs
ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:Ychx wide p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];cbn[Ychx];apply bool_decide_spec;reflexivity. }
pose proof(Yc9 _ _ _ _ _ Cs Site Mk)as In;assert(SitesHere:YeS(Ychx wide)YkB=(if wide then[YaJo multiply_out]else[YaJo normalize_sum;YaJo normalize_out]))by(destruct wide;vm_compute;reflexivity);rewrite SitesHere in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(YaJo ?k)_=>
destruct(YhFn k start s st low C Root Floor Site)as(b & Hb & L & H);
exists b;split;[exact(YfTY k st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End QaEE.

Module QaEF.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr QZ.
Import QYx QaDq QaCF.
Import QdP Qjb QPx Qjn QaDN QaAS QlG Qcr Qa3 Qcw.
Definition YizB:=Eval vm_compute in grow_preparation 20(source_callees Y0X).
Definition Ydtc f:=existsb(fun k=>bool_decide(k=f))YizB.
Definition YfSG q:=YbgG emit_x q || YbgG emit_y q.
Example curve_emission_checks:
forallb(YaE YfSG Ydtc)(functions guestAst)=true /\
forallb(YaE(fun _=>false)Ydtc)(functions guestAst)=true /\
excludes_site(fun _=>false)Ydtc Y0X=true /\
keeps_local(strlit "out")Y0X&&nobind(strlit "out")Y0X=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yik2 {F}(start e u:state 64 F)low:
code start=Yi ->reached QG.entry_call start Y0X e ->
YcJV e(strlit "out")low 64 ->reached Y0X e YauE u ->YcJV u(strlit "out")low 32.
Proof.
intros C Root(b & B & Lo & Hi)At;pose proof(YN _ _ C _ _ Root)as Ce.
destruct(YdO5 emitter_stage start e u C Root At)as(k & st & args & ls & rt & K & Site & Call & Ent & ->).
destruct curve_emission_checks as(Marks & Closed & Calls & Safe).
destruct K as[<-|[<-|[]]].
all:assert(L:lreach Y0X e _ st)by(exact(YOv YfSG Ydtc _ _ _ _ Marks Closed Calls Ce Site eq_refl)).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;rewrite(YiQ _ _ _ _ _ Safe L);exact B).
- exists b;split;[exact(Ycnh emit_x st args ls rt b(YN _ _ Ce _ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(Ycnh emit_y st args ls rt b(YN _ _ Ce _ _ Site)H Call Ent)|rewrite Yq by(pose proof(w2n_lt Yy);lia);lia].
Qed.
End QaEF.

Module QaEd.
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
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalC QaZ QauX QcG Qdg QcI Qd8 Qct QQ QG.
Import Qayo QRv QDa QbB Qch Qao QaU Qaa Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr QZ.
Import QYx QaAS QaDq QaCF.
Import QaS QaEE QaEF QaDN QEa QDJ QaD9 Qdq QiM QdF QaC4 QAm Qagq Qwt QlG QdP Qom QaV Qj6 QtS Qcr Qa3 Qah9 QCz.

Theorem YgPy {F}(start en u t:state 64 F)q xs b ls rt out cell ws:
mapped start ->reached QG.entry_call start YkB en ->YaG(w2n cell+8)(globals en) ->
w2n ws+640<=w2n cell ->(forall p z,reached YkB en p z ->FLOOKUP(globals z)Yg3=Some(ValWord ws)) ->
lreach YkB en q u ->YJ q(strlit "secp256k1_recover")xs ->
QJ.entry_call u(strlit "secp256k1_recover")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->
Yaf out ->memory t cell=memory u cell.
Proof.
intros M Root Floor Ws Keep Lex Here Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(YcV _ _ _ _ Ce Lex)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Enter as(vs & _ & Look & _);rewrite Cu in Look;exfalso.
exact(Yju 24(strlit "secp256k1_recover")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:YbAI point_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(Ycyj point_buffer en u q _ Ce Floor Lex Use)as(dst & Pt & Low & High).
assert(Fn:FLOOKUP Yi(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Y0X,One)))by(vm_compute;reflexivity).
pose proof(in_map(fun es:list(exp 64)=>nth_error es 4)_ _(Yfo _ _ _ _ _ _ Lex Here))as Arg.
change(In(nth_error xs 4)[Some(Var Local(strlit "pt"))])in Arg;destruct Arg as[Arg|[]].
destruct(Ydi u _ _ b ls rt _ _ _ 4%nat _ _ Cu Enter Fn eq_refl(eq_sym Arg))as(z & -> & Z & Out).
change(Ya u(strlit "pt")z)in Z;change(Ya u(strlit "pt")dst)in Pt.
unfold Ya in Pt,Z;rewrite Pt in Z;injection Z as <-.
set(e:=set_locals ls(dec_clock u))in *.
pose proof(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here Enter _ _(reached_root _ _))as Curve.
pose proof(Yn _ _ _ _ _ _ Root Curve)as Full.
apply(YfLR e t cell rv(path_mapped _ _ _ _ M Full));[| |exact Run].
- intros f vs pc locals target_shape Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YgMe start v z ws cell res M(Yn _ _ _ _ _ _ Full Site)
(Keep _ _(Yn _ _ _ _ _ _ Curve Site))Ws Body).
- pose proof(w2n_lt Yy)as Fit;split;[|split;[|split]];intros st At.
+ destruct(YhFf start en st _(proj1 M)Root Floor
(Yn _ _ _ _ _ _ Curve At))as(p & P & L & H);exists p;split;[exact P|lia].
+ pose proof(Yn _ _ _ _ _ _ Curve At)as Path.
destruct(Yfr0 true start en st _(proj1 M)Root Floor Path)as(p & P & L & H).
destruct(Yo8(Yb6s true)YkB en st mul2(w2n cell+8)
multiplication_entry_observed Ce(proj1 alloc_floor_checks)Floor Path ltac:(vm_compute;reflexivity))as(hp & Hp & Gap & Cap).
exists hp,p;repeat split;try assumption;lia.
+ destruct(Yfr0 false start en st _(proj1 M)Root Floor
(Yn _ _ _ _ _ _ Curve At))as(p & P & L & H);exists p;split;[exact P|lia].
+ destruct(Yik2 start e st(w2n cell+8)(proj1 M)Full(ex_intro _ dst(conj Out(conj Low High)))At)as(p & P & L & H).
exists p;split;[exact P|lia].
Qed.
End QaEd.

Module Qat8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Q6G QasV QagN QasM Qao1.
Import Qdq QaED QaEd QatX QaDw QaDx QaDy QaDP QaDQ QaV QLN Qan Qjr Qf1 Qlb Qpq Qdg QfC QaS Qwt QYx.

Import Qamc.

Theorem YfkJ {F}(start en gate:state 64 F)written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->w2n YF<=w2n written.
Proof.
intros M Base Root Path W.
destruct(Yd6r start en gate written M Base Root Path W)as(pre & At & Ptr & _).
destruct(proj1(YcH2 start pre YaE4 M Base eq_refl At))as(top & H & Bound).
change(Yo pre top)in H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.

Theorem YeX7 {F}(start en gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
lreach Ycy en Yjc gate ->Ya gate(strlit "written")written ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->YJ site(strlit "recover_authority")xs ->
YgPH Yjc gate site xs written second.
Proof.
intros M Base Root Prefix W Zero Here u b ls rt out t hp Path Enter Pair H Run Good cell Low High.
pose proof(YfkJ _ _ _ _ M Base Root Prefix W)as Above.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _(Yqt _ _ _ _ _ _ Prefix Path)))as At.
destruct(YlTm start en gate written M Base Root Zero Prefix W)as(ws & Before & Keep).
pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Enter)as Id.
change(b=YkB)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _ At).
assert(Floor:YaG(w2n cell+8)(globals e)).
{ exists hp;split;[exact H|split;[exact High|]].
destruct Pair as(h & a & d & Ptr & _ & Cap & _);unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr as <-. }
pose proof(YQa _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
eapply(YgPI start e cell M Base Full Floor ltac:(lia)).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+ exact(YgPB e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+ destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
* exact(YgPw e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
* destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(YgPG e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++ exact(YgPL e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++ assert(Id:f=strlit "secp256k1_recover").
{ unfold YdQB in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;refine(YgPy start e pre fin q args body loc ret rr cell ws M Full Floor ltac:(lia)_ Lex Call Entry Eval Flow).
intros p z R;apply(Keep p z);exact(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Enter _ _ R).
- exact Run.
- destruct out as[r|];[exact Good|contradiction].
Qed.
End Qat8.

Module QaHZ.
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
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Import Qaq7 QaMj Qamc Qayy Qm7 QVI Qav Qei QanT Qfo QaV.
Lemma YlP3 {F}(en s:state 64 F)p args:
code en=Yi ->reached query en p s ->YJ p(strlit "key_to_nibbles")args ->args=Ya00.
Proof.
intros C At Here;pose proof(YaT Yawm Ybjo(proj1 Qaq7.lookup_nibble_arguments)
query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yawm]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YNf)|_=>false end)=false)in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.

Theorem YlP5 {F}(en u t:state 64 F)buf ret:
code en=Yi ->w2n buf+64<=dimword 64 ->
(forall p v,reached query en p v ->FLOOKUP(globals v)YNf=Some(ValWord buf)) ->
reached query en nib u ->evaluate(nib,u)=(Some(panSem.Return ret),t) ->
forall a,w2n buf+64<=w2n a ->memory t a=memory u a.
Proof.
intros C Fit Ready At Run.
destruct deploy_nibble_origin as(Decl & Parents & Mark).
destruct(Ygb YdHv(fun _=>false)YeLc Decl Parents query en u nib C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;pose proof(YlP3 en caller site args C Visit Here)as ->.
pose proof(Ready _ _ Visit)as Buffer.
destruct Enter as(vs & A & L & Tick).
change(FLOOKUP(globals caller)YNf=Some(ValWord buf))in Buffer.
cbn[Ya00 extra.OPT_MMAP eval]in A;rewrite Buffer in A;destruct(FLOOKUP(locals caller)(strlit "key_hash32"))as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YbuY entry t buf(n2w 32)ret eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia)ltac:(change(w2n buf+64<=dimword 64);lia)Run)as(_ & Keep)end.
intros a Cell;apply Keep;right;exact Cell.
Qed.

Definition YhqX(f:funname):=bool_decide(f=strlit "decode_account_from_leaf")||bool_decide(f=strlit "keccak256").
Definition YhqQ(f:funname):=YhqX f||YeLc f.
Example witness_mutations_checked:
checked_frame_control YbSZ(frame_call YhqQ 10)Yu9=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfjK {F}(en t:state 64 F)cell buf out:
code en=Yi ->w2n buf+64<=w2n cell ->
(forall p v,reached Yu9 en p v ->FLOOKUP(globals v)YNf=Some(ValWord buf)) ->
YwI Yu9 en(fun v=>holds(Yij cell(memory en cell))(memory v))YhqX ->
evaluate(Yu9,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros C Bound Nib Writers Run Good;destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(Ybo5 Yu9 en(Yij cell(memory en cell))YhqQ 10
Yu9 C _ witness_mutations_checked en t rv(reached_root _ _)Run eq_refl).
intros f vs b ls rt Leaf L u z ret At E Live;apply Bool.orb_true_iff in Leaf as[W|N].
+ exact(Writers f vs b ls rt W L u z ret At E Live).
+ apply bool_decide_spec in N;subst f.
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);rewrite(YlP5 en u z buf ret C ltac:(pose proof(w2n_lt cell);lia)Nib At E cell Bound);exact Live.
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err(Yu9,en)t Run)as(label & e & u & At & -> & _).
pose proof(YaT Y4a Yos dispatch_nonfee_closed Yu9 en(Raise(strlit "EvmErr")e)u C ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.

Import QaJP QatX Qat8 QcI Qdg Qa0 Qan Qjr QaiG QSP QYx Qa3 QrW Q6t.
Definition YcFO {F}(en:state 64 F)cell:=
YwI Yu9 en(fun v=>holds(Yij cell(memory en cell))(memory v))
(fun f=>bool_decide(f=strlit "decode_account_from_leaf")).

Theorem initialized_witness_word {F}(start parent gate en t:state 64 F)written cell out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->
reached Yjc gate Yu9 en ->w2n written<=w2n cell ->YjF(Ykk(w2n cell+8))en ->
YcFO en cell ->evaluate(Yu9,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros M Base Root Prefix W At Low Floor Decoder Run Flow.
destruct(Yd6r start parent gate written M Base Root Prefix W)as(pre & Alloc & Ptr & Rest).
destruct(YlTf start pre written M Base Alloc Ptr)as(buf & Buf & Nib).
pose proof(Yn _ _ _ _ _ _ Rest At)as Query.
pose proof(Yn _ _ _ _ _ _ Alloc Query)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
refine(YfjK en t cell buf out C ltac:(lia)
(fun p u Visit=>Nib _ _(Yn _ _ _ _ _ _ Query Visit))_ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(YhqH en u z(w2n cell+8)ret C Floor _ Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|pose proof(YfkJ _ _ _ _ M Base Root Prefix W);lia|intros v P;exact(proj2(YcH2 start v Qxk.YI0 M Base eq_refl(Yn _ _ _ _ _ _ All P)))].
Qed.
End QaHZ.

Module QaLi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA8 QcG QcI Qdg Qd8.
Lemma Yg80 {F} root mark parent(start wrapper u:state 64 F)q:
Ypz mark parent ->excludes_site(YhI mark(Yi6 mark))(fun _=>true)root=true ->
mark root=false ->reached QG.entry_call start root wrapper ->code start=Yi ->
reached root wrapper q u ->mark q=true ->
exists x,reached root wrapper parent x /\child_run parent x q u.
Proof.
intros((D & P) & Only & _)Good Off Source C At Mark.
destruct(Ygb mark _ _ D P root wrapper u q(YN _ _ C _ _ Source)Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C(Yn _ _ _ _ _ _ Source Visit)Here)as I.
rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YlfX {F} root(start wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=Ya63 name n seq in
Ypz mark seq ->Ypz seqmark bind ->
excludes_site(YhI mark(Yi6 mark))(fun _=>true)root=true ->
excludes_site(YhI seqmark(Yi6 seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaE allocmark Qct.writer_family)(functions guestAst)=true) ->
reached QG.entry_call start root wrapper ->YBT root=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code start=Yi ->YjF(Ykk floor)wrapper ->
reached root wrapper call caller ->
exists dst,Ya caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table Source FloorCheck Neq Diff Fit Cs Floor At.
pose proof(YN _ _ Cs _ _ Source)as C.
destruct(Yg80 root mark seq start wrapper caller call Parent Ex Off Source Cs At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Yg80 root seqmark bind start wrapper mid seq Grand Gex Goff Source Cs Visit Ghit)as(en & Alloc & Step).
destruct(Yo8 allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,Ya63 in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,Yet in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdK st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.


Import Qayy QaxO QBt Qww QBn QajP QbK Qei QaL QCb Q0y Qxi Qa8 QanT Qci.
Theorem YlPg {F}(start en caller:state 64 F)low:
code start=Yi ->reached QG.entry_call start Yu9 en ->
YjF(Ykk low)en ->reached Yu9 en Yvd caller ->
exists dst,Ya caller(strlit "a")dst /\ low<=w2n dst /\ w2n dst+56<=w2n Yy.
Proof.
intros C Source Floor Path;apply(YlfX Yu9 start en caller low Yvd decode_tail
(strlit "a")56 YGl Ybqc YbXk);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|assumption|reflexivity|vm_compute;discriminate].
Qed.

Import QaHZ Qaw Qs1 QajP Qww QCb Qao Qae Qxk Qci Qtg.
Theorem Yhqz {F}(start en:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k YyV ->Yhq start k) ->
reached QG.entry_call start Yu9 en ->YjF(Ykk(w2n cell+8))en ->
(forall v,reached Yu9 en Yvd v ->Y7 v) ->YcFO en cell.
Proof.
intros M B Constants Source Floor Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof(YN _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(Ygb YckF(fun _=>false)YdqX Decl Parents Yu9 en u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
destruct(YlPg start en v _(proj1 M)Source Floor Visit)as(out & A & Low & End).
pose proof(YgOt v args _ ls rt out(YN _ _ C _ _ Visit)A Here Enter)as Out.

pose proof(Arena v Visit)as Arenas.
destruct Arenas as(h & f & sc & P & O).
destruct(Yo8 YGl Yu9 en v Yvd _ decoder_call_allocations C ltac:(vm_compute;reflexivity)Floor Visit eq_refl)as(hp & Heap & Old & Hi).
pose proof(proj1 P)as Ph;rewrite Heap in Ph;injection Ph as <-.

refine(YeMh start v t Yvd args decoder_body ls rt ret cell out M B All Here Enter Constants Out ltac:(lia)
ltac:(pose proof(w2n_lt Yy);lia)_ E).
exists hp,f,sc;split;[exact P|split;[exact O|lia]].
Qed.
End QaLi.

Module QaMk.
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
Import Qao QhG Qba Qqj Qss QtD QhV Qcs QZ Qdv Qbc QaL Qg0.
Import QBK QMN QAc QjH QiO Qah ProtectedGlobal QeM Qam.
Import Qaq7 QaMj Qamc Qayy Qm7 QVI Qav Qei QanT Qfo QaV.
Import QaJP QatX Qat8 Qa0 Qan Qjr QaiG QSP QYx Qa3 QrW Q6t.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Import QA8 QcG QcI Qdg Qd8.
Import alignment.
Import Qao QtD Qtg QCi Qa0 Qw3 Qee Qff QbY Qan QZ QhG QaL Qg0.
Import QBp Qawk QjH Qjr Qah Qdv.
Import Ql7 QFT QCv QaxO Qaq7 QaDk.
Import QaHZ QaJP.
Import Qxk.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Open Scope N_scope.

 
Theorem YlO9 {F}(en t:state 64 F)cell buf out:
code en=Yi ->w2n buf+64<=w2n cell ->w2n YF<=w2n cell ->
(forall p v,reached Yu9 en p v ->FLOOKUP(globals v)YNf=Some(ValWord buf)) ->
YjF(Ykk(w2n cell+8))en ->
(forall v,reached query en YI0 v ->YbY v Yc3 Yc2 YF) ->
YcFO en cell ->
evaluate(Yu9,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Nib Floor Lay Decoder Run Flow.
refine(YfjK en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(YhqH en u z(w2n cell+8)ret C Floor Lay Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|lia].
Qed.
End QaMk.

Module QaNq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbw QN QJ Qaf Qaa QaN QqC QjC QU4 Qdd QqB QdH Qax QiB Qiq Qao Qj5.
Import QVl Qcp Qmc QabH Qfc Qag.
Import Qain QQP.
Open Scope N_scope.

 
Definition YcdX(p:prog 64):bool:=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "ws_get_account_optional")
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")
|_=>false end.
Example witness_call_outside_arena_writers:
forallb(YaE YcdX YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YirG {F}(en st:state 64 F)cap q:
code en=Yi ->YdS cap(globals en) ->
reached YaX en q st ->YcdX q=true ->YdS cap(globals st).
Proof.
intros Code Init To Mq.
assert(Prior:YbnW en cap 0).
{ intros u sh tail At _;exact(YaGC en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached YaX en p s ->
(YpF p /\YdS cap(globals s)) \/excludes_site YcdX YlE p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(YaiG _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(Ydry en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(Yeh YcdX YlE witness_call_outside_arena_writers _ _ _ _ _ _ C Enter(YbnA f In)).
+ right;exact(YDk YcdX YlE witness_call_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(YaT _ _ witness_call_outside_arena_writers _ st _ st(YN _ _ Code _ _ To)Bad(reached_root _ _))as E.
rewrite Mq in E;discriminate E.
Qed.

 
Theorem YlO6 {F}(start after depth st:state 64 F)frame q:
code start=Yi ->reached QG.entry_call start YaX depth ->
Yx depth=Yx after ->opened_child_layout after frame ->
reached YaX depth q st ->YcdX q=true ->
exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame.
Proof.
intros C At Eq(_ & _ & r & Cr & Gap)To Mq.
destruct(YFU start depth C At)as(_ & rec & Name & Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as <-.
destruct(YirG depth st _ q(YN _ _ C _ _ At)Order To Mq)as(fp & sp & Fp & Sp & Range).
exists sp;split;[exact Sp|lia].
Qed.

Import Parameters.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Import QA8 QcG QcI Qdg Qd8.
Import alignment.
Import extra.
Import Qao QtD Qtg QCi Qa0 Qw3 Qee Qff QbY Qan QZ QhG QaL Qg0.
Import QBp Qawk QjH Qjr Qah Qdv.
Import Ql7 QFT QCv QaxO Qaq7 QaDk.
Import QaJP Qxk.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
 
Theorem YlPF {F}(en u t:state 64 F)(low:N)ret:
code en=Yi ->YjF(Ykk low)en ->
(forall v,reached query en YI0 v ->YbY v Yc3 Yc2 YF) ->
reached query en Yt1 u ->
evaluate(Yt1,u)=(Some(panSem.Return ret),t) ->
forall a,w2n YF<=w2n a ->w2n Yy<=w2n a ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(Ygb Ycbu(fun _=>false)Ydaj Decl Parents query en u Yt1 C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply Yduc in Mat;subst site;cbn[YJ]in Here;destruct Here as[_ <-].
destruct(YhqG en caller _ C Initial Visit)as(dst & Out & Low & End).
destruct(Layout _ Visit)as(St & Pad & As_ & Ap & Rs & Rp).
destruct Enter as(vs & A & L & Tick).
change(extra.OPT_MMAP(eval caller)YalT=Some vs)in A;cbn[YalT extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
intros a Floor Pos;pose proof(w2n_lt a)as HLa.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Yazs entry t Yc3 Yc2 dst 20 ret
(YN _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap
ltac:(pose proof(w2n_lt YF);lia)ltac:(pose proof(w2n_lt YF);lia)
ltac:(pose proof(w2n_lt Yy);lia)Run(Yij a(memory entry a)))end.
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.

Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Import QA8 Qcp QcG QyS QcI Qdg Qd8.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG Qaj Qau.

Import QiB.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import Qpq Qtg QhG.
Import Qxk Q3z Qw3 Qee Qff QaL Qa0 Qj6 Qpp QtS QaV.
Import list.
Import Qaiz QA8 Qam QY.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs QG Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Import Qae QBn QbK QvL Qai QbG Qww Qs1 QfO Qtg.
Import QiN QBt QO2 Qbv QN5 Qi9 QaQ Qaj Qaz0 QfU Qaw QZ Qad Qau.
Import SourceSemantics.
Import Qxf Qcl Qaw QaV Qaa Qqv QacV Qj6.

Import QcG Qd8 QcL QfO.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq QZ.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qtl.
Import Qf0 QaZ Qir QaT.
Import QhN Qcv Qbe QN5 QbU Qd1 Qbv Qao Qaf Qag Qbw Qjb.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import Qam QY Qct Qby QaQ Qavj QTv Qez Qba Qcs QhV Qss Qab QO2 Qt4 Qdy.
Import Qai.
Import Qcp Qev Qx0 Qah.
Import Base.
Import Qlj QN9 Qcn QcX Qmd Qcs Qcp Qcm QaN Qai QaS Qah Qax Qfl QQ QG QJ Qaf QN QT Qbi Qab Qaa Qaj Qau Qad Qaw Qae Qan Qdj QaAf QAY.
Import Qxk.
Import ffi.
Import QBa QbV QvX.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac.
Import Qs9 Qq1.
Import QaQ Qcl Qav Qeh Qbl Qaf QG.
Import Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import QfU QXc QRT.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5.
Import Qaop QcT QfT Qtl Qas6 Qa8 Qbl QajP Qs1 Qavr QiN Qau7.
Import Qcs QfW QfN Qcp Qaiz QaL.
Import QbG Qfs QaM QvL QaI8 Qax.
Import words alignment.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Import QakR QaLa QvL.
Lemma YlQv {F} mark parent(wrapper u:state 64 F)q:
Ypz mark parent ->excludes_site(YhI mark(Yi6 mark))(fun _=>true)YaLW=true ->
mark YaLW=false ->collect_sites(Yi6 mark)YaLW=[parent] ->code wrapper=Yi ->
reached YaLW wrapper q u ->mark q=true ->
exists x,reached YaLW wrapper parent x /\child_run parent x q u.
Proof.
intros((D & P) & Only & _)Good Off Empty C At Mark.
destruct(Ygb mark _ _ D P YaLW wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C Visit Here)as I.
unfold YeS in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(Ya23(Yi6 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[<-|[]]];exists x;auto.
Qed.

Example ws_decode_parent_checks:
excludes_site(YhI YGl(Yi6 YGl))(fun _=>true)YaLW=true /\
YGl YaLW=false /\collect_sites(Yi6 YGl)YaLW=[YbdD].
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YlPq {F}(e u:state 64 F):
code e=Yi ->reached YaLW e Yvd u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals e)(strlit "scratch_ptr").
Proof.
intros C At.
destruct ws_decode_parent_checks as(Good & Off & Empty).
destruct(YlQv YGl YbdD e u Yvd(proj1 decode_sources)Good Off Empty C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
exact(YefR _ _ _(proj1 predecode_key_checks)_ _ _ _(YSE _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks)e m YbdD C Visit eq_refl)C(proj2 predecode_key_checks)).
Qed.

Import Qayy QaxO QBt QBn QbK Qei Q0y Qxi Qa8 QanT.
Import QaHZ Qww QCb Qxk Qci.
Import QvL Qcp Qah QajP Qtg Qau Qaj QaL QQ QN5 Qcs Qai QaLa Qaf QfO Qao QJ Qaa QN Qad QaV QG Qam QfN QaI9 QaMh Qae QfW.
Import QaLi QV8 Qau7 Qavr Qs1 Qaw.

 
Theorem witness_decoder_high {F}(start en:state 64 F)cell(sp:word 64):
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k YyV ->Yhq start k) ->
reached QG.entry_call start Yu9 en ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n cell ->scratchStart<=w2n cell ->
(forall v,reached Yu9 en Yvd v ->Y7 v) ->YcFO en cell.
Proof.
intros M B Constants Source Sp Cap Start Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof(YN _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(Ygb YckF(fun _=>false)YdqX Decl Parents Yu9 en u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
assert(Lane:=Yb1o start v Yvd args _ ls rt M B All Here Enter).
destruct(Arena v Visit)as(h & fp & sc & P & O).
assert(Room:YbdF(set_locals ls(dec_clock v))cell).
{ apply(Yem0 v);[reflexivity|].
exists h,fp,sc;split;[exact P|split;[exact O|]].
pose proof(proj2(proj2 P))as S;rewrite(YlPq en v C Visit),Sp in S;injection S as <-;exact Cap. }
assert(Fields:YbXp(set_locals ls(dec_clock v))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
exact(YbIn start v field_state Yvd args _ ls rt i e val(proj1 M)Constants All Here Enter Seen Read). }
exact(YckE start v t Yvd args decoder_body ls rt _ cell M B All Here Enter Start Room Fields E I).
Qed.

Import QaMk.
 
Theorem YfjC {F}(en t:state 64 F)cell buf out(low:N):
code en=Yi ->w2n buf+64<=w2n cell ->w2n YF<=w2n cell ->w2n Yy<=w2n cell ->
(forall p v,reached Yu9 en p v ->FLOOKUP(globals v)YNf=Some(ValWord buf)) ->
YjF(Ykk low)en ->
(forall v,reached query en YI0 v ->YbY v Yc3 Yc2 YF) ->
YcFO en cell ->
evaluate(Yu9,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Hl Nib Floor Lay Decoder Run Flow.
refine(YfjK en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[exact(YlPF en u z low ret C Floor Lay Visit E cell Sp Hl)|exact Live].
Qed.
End QaNq.

Module QHV.
Import QbF Qci QhL QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcU Qic QaR Qbo QeG Qbm9 Qbna QaE Qcl QaM QdH QjN Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qaj QU Qad Qae Qai QbK Qap QhJ QaQ QAf Qbg Qbl Qab QjD Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Ya9X {F}(en:state 64 F)child :=
YD en child /\YG child /\Ybd en /\
exists rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.

Definition YcBT {F}(s t:state 64 F):=globals t=globals s /\forall rec,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a.
Theorem YbjE input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock t ->YD s child ->
let registered:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
registered s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch en mid rv head last out,
reached prepared s Ycq launch /\
reached Ycq launch(Yh guestFn_frame_start)en /\Yl en=Yl launch /\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Ycq launch driver head /\Yl head=Yl mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\lower<=clock last /\Yl t=Yl last /\
(exists hp,table_heap_frame s launch hp hp /\YcBT s launch) /\registered en /\(forall b len a,owns b len ->YA b len a ->memory en a=memory s a) /\
Yj en child 112=Yj s child 112 /\Ya9X en child /\
(YjC en child ->registered head /\forall b len a,owns b len ->YA b len a ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev registered Init Owned Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(Yjy _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaN _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YayC input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names & Keep).
assert(Active:YD launch child)by(unfold YD;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ At Visit)as Root.
destruct(Yb2i input ctxt s0 k lower launch launched child D U P Root ltac:(lia)Active Actual)
as(en & mid & rv & head & last & out & Entry & In & InitRun & Head & HeadFrame & Drive & End & _).
pose proof(YaN _ _ _ _ Head)as TDrive;rewrite Actual,Drive in TDrive;cbn[snd]in TDrive.
pose proof(proj1 Init)as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
assert(Hp:Yo launch hp)by(unfold Yo;now rewrite Names).
assert(HF:table_heap_frame s launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
- exact(YbN _ _ _ _ Visit).
- exact(Qbg.reached_byte_order _ _ _ _ Visit).
- intros a Bound;apply Keep;change(w2n hp<=scratchStart)in High;lia. }
assert(Reg:registered launch).
{ refine(YgJ s launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Init Owned Room HF _ _);now rewrite Names. }
assert(RegEn:registered en)by(exact(YfV launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ In Reg)).
assert(W:forall b len a,owns b len ->YA b len a ->memory en a=memory s a).
{ intros b len a Region[_ Small];pose proof(proj2(proj2(Fits b len Region)));transitivity(memory launch a);[exact(f_equal(fun z=>memory z a)In)|].
exact(table_older_words _ _ _ _ HF a ltac:(lia)). }
assert(Cells:YcBT s launch).
{ split;[exact Names|]. intros rec Cur a Away.
destruct(YfW _ _ _ _ _ Path)as(atmark & Prefix & Data).
destruct(YSD s atmark rec(proj1 Ms)Cur Prefix)as(_ & Words).
rewrite <-(f_equal fst Data:memory atmark=memory launch);exact(Words a Away). }
exists launch,en,mid,rv,head,last,out;split;[exact Visit|split;[exact Entry|split;[exact In|split;[exact InitRun|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[lia|split;[exact(eq_trans Frame End)|split;[exact(ex_intro _ hp(conj HF Cells))|split;[exact RegEn|split;[exact W|]]]]]]]]]]]].
destruct(YUF input ctxt s0 k lower launch child D U P Root ltac:(lia)Active)
as(rec & Fr & Cur & Floor & Gap).
pose proof(Yn _ _ _ _ _ _ Root Entry)as RootEn.
pose proof(YeD input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
assert(EvEn:YD en child)by(change(YD(Yl en)child);now rewrite In).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yl en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(CurS:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite <-Names).
split.
{ destruct(YfW _ _ _ _ _ Path)as(atmark & Prefix & Data).
destruct(YSD _ _ _(proj1 Ms)CurS Prefix)as(_ & Kept).
transitivity(Yj launch child 112);[exact(f_equal(fun z=>Yj z child 112)In)|].
pose proof(f_equal fst Data:memory atmark=memory launch)as Mem;unfold Yj;rewrite <-Mem;apply Kept.
intro Bad;apply(f_equal w2n)in Bad.
assert(Fit:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
rewrite !Yq in Bad by lia;lia. }
split;[exact(conj EvEn(conj Fr(conj Empty(ex_intro _ rec(conj CurEn(conj Floor Gap))))))|intro Quiet].
destruct(YkEh en mid child rec rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M RootEn)Empty EvEn CurEn Fr Floor Gap Quiet RegEn Owned Room InitRun)as(RegMid & Words).
split;[exact(YfV mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HeadFrame RegMid)|].
intros b len a Region Small;transitivity(memory mid a);[exact(f_equal(fun z=>memory z a)HeadFrame)|].
exact(eq_trans(Words b len a Region Small)(W b len a Region Small)).
Qed.
End QHV.

Module Qcx.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Open Scope N_scope.

Lemma YkRM {F}(en t:state 64 F)rv:
evaluate(Yar,en)=(Some(panSem.Return rv),t) ->clock t<clock en.
Proof.
intros Run;change Yar with(Seq Qc1.fresh_tx_call(YdF false))in Run.
destruct(YaB Qc1.fresh_tx_call(YdF false)en t rv eq_refl Run)as(mid & Fresh & Rest).
pose proof(evaluate_clock _ _ _ _ Rest)as Later.
pose proof(YkY _ _ _ _ Fresh)as Positive.
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & val & z & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock t<=clock z)in Later;lia.
Qed.
Lemma YcH {F} root(start:state 64 F)lower:
YC root start lower ->YB root start lower ->
YC root start(lower+1) /\ YB root start(lower+1).
Proof.
intros U P;split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y).
Qed.
End Qcx.

Module Qagy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qft QdE Qfc Qa8 QaQ QaDL QhK Qic QaR QhX Qv9 QaA QbC Qas QgA Qad QsS Q4L QY Qab QZ Qbo QfG Qae Qai Qcx Qaj QT QN QU.
Import QaO Qar Qbm QaG Qbf Qkj QcU.
Open Scope N_scope.

Lemma Y80 {F}(s:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->
exists tab,Yj s msg i=Word tab /\w2n tab+88<=scratchStart.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _)i I.
assert(Row:exists row,List.In row message_access_rows /\record_offset row=i).
{ destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|
exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]. }
destruct Row as(row & R & <-);destruct(Ybg _ _ _ _ _ Warm R)as(pre & item & post & Eq & ((Dom & Field) & _)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group item Member)as((Base & Width & Stride & Live) & _).
pose proof(Ycu s hp _ _ _ _ Live Base Stride(Yv item)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
exists(Yv item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.

Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=Yc5 bo arr)).



End RegisteredTail.

Theorem YgQ3 input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,Yo en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,reached Ycl en Yax after ->table_heap_frame en after hp hp ->
(forall key,List.In key Ya6L ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
registered last /\forall a,watch a ->memory last a=memory after a) ->
registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Name MsgEnd Span Before(Group & Catalog)Tail.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(YcH _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yc2E input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yax after msg packet).
{ destruct Origin as(site & ls & ret & R & E & V & T & Local & Heap & To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YgJ en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
destruct(Tail after last hp Visit Frame Keys OriginAfter
(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Y80 en bs tx msg fence first owns Group))MsgEnd Span After)as(Result & Keep).
split;[exact(YfV last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Result)|].
intros a W;transitivity(memory last a);[exact(f_equal(fun z=>memory z a)Exit)|rewrite(Keep a W);apply(table_older_words _ _ _ _ Frame)].
exact(Before hp Ptr a W).
Qed.

Theorem YkD7 input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,Yo en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,table_heap_frame en after hp hp ->
(forall key,List.In key Ya6L ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
registered last /\forall a,watch a ->memory last a=memory after a) ->
registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Name End Span Before Init Tail.
refine(YgQ3 input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Name End Span Before Init _).
intros after last hp _;exact(Tail after last hp).
Qed.
End Qagy.

Module QcF3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaM QcQ Q21 QN QT QdH QaQ QQ Qre Qfc QdE Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX Qaa Qe4 Q68 Qaq5.
Lemma YfMm {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\Yl t=Yl u.
Proof.
intros At E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & Exit).
destruct(Yacx _ _ _ _ _ _ _ _ _ At E)as(y & z & Y & R & Call & _).
rewrite X in Y;injection Y as <-;rewrite B in Call;injection Call as <-.
exists x,u;split;[exact X|split;[exact R|split;[exact B|rewrite Exit;reflexivity]]].
Qed.
End QcF3.

Module QaSx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaM QcQ Q21 QN QT QdH QaQ QQ Qre Qfc QdE Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX Qaa Qe4 Q68.
Import QcF3 QAE Qak6 QsJ QaGt Qaq5 Qbq Qb1 Qit QhJ Qa2 QaB QaJH QY QaCC QmN Qfc QQ QbU Qab.
Import QbD QU Qa4 Qad Qae QaE Qak Qar Q9o QasJ Qaq QZ.


Lemma Ya2U {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(YI7,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,Yl en=Yl s /\ reached YI7 s YaX en /\
evaluate(YaX,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed /\(forall key,key<>strlit "perr" ->FLOOKUP(locals handler)key=FLOOKUP(locals s)key) /\ reached YI7 s YjZ handler /\
evaluate(YjZ,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YI7 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]YaX ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(YaX,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QaSx.

Module QMA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaM QcQ Q21 QN QT QdH QaQ QQ Qre Qfc QdE Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX Qaa Qe4 Q68.
Import QcF3 QAE Qak6 QsJ QaGt Qaq5 Qbq Qb1 Qit QhJ Qa2 QaB QaJH QY QaCC QmN Qfc QQ QbU Qab.
Import QbD QU Qa4 Qad Qae QaE Qak Qar Q9o QasJ Qaq QZ.
Import QdB QFx Qft QW8 Qjn.
Lemma Ya0g {F}(s t:state 64 F)ret msg:
Ya s(strlit "msg")msg -> code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s YI7 caller /\Yl caller=Yl s /\Yzg caller /\Ya caller(strlit "msg")msg /\(exists bank,Ya caller(strlit "prep_reservoir")bank /\Yj s msg 48=Word bank) /\
evaluate(YI7,caller)=(Some(panSem.Return ret),last) /\ Yl t=Yl last.
Proof.
intros Nm C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YaQo)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YaQo Yaer panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Yaer s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E & M & Clock).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yaes,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
pose proof E as Bound.
destruct(YfMm _ _ _ _ _ _ _ _ _ R E)as(loaded & u & LoadedValue & R1 & B & Mu).
destruct(YfMm _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & _ & R2 & H & Mz).
assert(Shape:shape_of loaded=One).
{ unfold YaZg in Bound.
rewrite evaluate_eqn in Bound;cbn[evaluate_body]in Bound;rewrite LoadedValue in Bound;lazymatch type of Bound with context[if bool_decide ?cond then _ else _]=>destruct(bool_decide cond)eqn:Sh end;[apply bool_decide_spec in Sh;symmetry;exact Sh|discriminate Bound]. }
destruct(Ye4 loaded Shape)as[bank ->].
destruct(YJV _(strlit "msg")48 bank LoadedValue)as(base & Named & Saved).
assert(Id:base=msg).
{ unfold Ya in Named,Nm;cbn[set_var set_locals dec_clock locals]in Named;rewrite FLOOKUP_UPDATE in Named;change(FLOOKUP(locals s)(strlit "msg")=Some(ValWord base))in Named;rewrite Nm in Named;now injection Named. }
subst base.
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[|split;[|split;[exact H|congruence]]]]]].
all:unfold Yzg,Ya in *;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;auto;try exact(eq_sym J).
all:exists bank;split;[reflexivity|exact Saved].
Qed.
Import QaSx.
Definition YaZL {F}(s handler:state 64 F)msg:=
exists bank,Ya handler(strlit "prep_reservoir")bank /\Yj s msg 48=Word bank.

Lemma Ybkr {F}(s t:state 64 F)ret msg:
code s=Yi ->Ya s(strlit "msg")msg ->evaluate(Yax,s)=(Some(panSem.Return ret),t) ->
YAL false s s t ret \/exists raised depth finish val,reached Yax s preparation s /\
reached preparation s YaX depth /\Yx depth=Yx s /\
evaluate(YaX,depth)=(Ydq raised val,finish) /\
(if raised then exists h last,reached Yax s YjZ h /\Yl h=Yl finish /\
evaluate(YjZ,h)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\YaZL s h msg /\
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->Yzg h)
else YehL false s finish t ret).
Proof.
intros C Msg Run;destruct(YaWq s t ret C Run)
as[Skip|([] & d & fail & v & Prep & To & Eq & Body & Result & Outcome)].
- now left.
- destruct(Ya0g s t ret msg Msg C(Outcome eq_refl))
as(caller & last & At & Frame & Snap & Named & (bank & Name & Cell) & Catch & End).
destruct(Ya2U caller last ret(YN _ _ C _ _ At)Catch)
as(depth & finish & exn & h & Entry & In & Throw & H & Loc & Handler & Back).
right;exists true,depth,finish,exn;split;[exact Prep|split;[exact(Yn _ _ _ _ _ _ At In)|]].
assert(Fr:Yl depth=Yl s)by congruence.
split;[change(Yx(Yl depth)=Yx s);rewrite Fr;reflexivity|split;[exact Throw|]].
exists h,last;split;[exact(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ At Handler))|].
split;[exact H|split;[exact Back|split;[exact End|split]]].
+ unfold Ya in Msg,Named;rewrite Loc by discriminate;congruence.
+ split;[exists bank;split;[unfold Ya;rewrite Loc by discriminate;exact Name|exact Cell]|].
intro Kept;unfold Yzg in *;rewrite Loc by discriminate;rewrite Snap,
(f_equal(@globals _ _)H:globals h=globals finish),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- right;exists false,d,fail,v;exact(conj Prep(conj To(conj Eq(conj Body Result)))).
Qed.
End QMA.

Module QcYu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qap QQ QN QT QU QY Qm3 QZ QfF Qel Qb1 QbF QwQ Qad QaL Qab QaxW Qb9Q Qa2 Qah Qdu Qbq QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeG Qac QEw QhH QAA Qcf QeO Qag.
Import QcX6 QZf.
Theorem YgJ9 {F}(s t:state 64 F)ev rec ret:
mapped s ->Ybd s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YYH s ev(w2n rec+104) ->
YjC s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YYH t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Q Run.
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
apply(YaZV last t ev _(f_equal fst End)).
enough(B:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\YYH before ev(w2n rec+104))
by(exact(Yhg3 before last ev rec ret Fr(proj1 B)(proj2 B)Tail)).
destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(YadW s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Data.
split;[rewrite(f_equal snd Data:globals before=globals s);exact Cur|exact(YaZV s before ev _(f_equal fst Data)Live)].
- destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(YadW s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Es:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal snd Data:globals st=globals s);exact Ev).
assert(Cs:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Data:globals st=globals s);exact Cur).
assert(Em:Ybd st)by(unfold Ybd;rewrite(f_equal snd Data:globals st=globals s);exact Empty).
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YJQ st u ev rec rv(proj1 Mst)Es Cs Hand)))|].
exact(YaZV u before ev _(f_equal memory Res)
(YfVd st u ev rec err rv Mst Em Fr Es Cs(YaZV s st ev _(f_equal fst Data)Live)Loc Hand)).
Qed.
End QcYu.

Module QIZ.
Import QhH.
Import QlO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcU Qic QaR QHV QAE Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Y1K {F}(after:state 64 F)(p:prog 64)(en:state 64 F)frame r:Prop:=
(p=YaX /\Yx en=Yx after /\exists raised v,r=Ydq raised v) \/
((p=driver \/p=Yh guestFn_frame_start /\~YjC en frame /\Ya9X en frame) /\exists v,r=Some(panSem.Return v)).




Section Child.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=Yc5 bo arr)).



End Child.

Import QMA.
Import Qau Qbrn Qbpr Qcf QdX QcO.
Import QcYu QZf.
Theorem YgQI(track:Prop)(Q:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=Yag base packet stop in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yax after msg packet ->reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Q after ->
(forall s t,Yl t=Yl s ->Q s ->Q t) ->
(forall s t h,registered s ->table_heap_frame s t h h ->YcBT s t ->Q s ->Q t) ->
(forall st,Q st ->track ->Yge st frame /\Yj st frame 16=Word(n2w 0)) ->
(forall st rec,Q st ->track ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->YYH st frame(w2n rec+104)) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(forall p en r z,Y1K after p en frame r ->reached Yax after p en ->evaluate(p,en)=(r,z) ->
lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->(track ->p=Yh guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=YaX \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Yce en /\YbWy en frame /\Yj en frame 16=Word(n2w 0) /\YD en frame /\Yj en frame 112=Word msg) ->registered en ->(registered z /\forall a,watch a ->memory z a=memory en a) /\(track ->p=YaX ->Yj z frame 112=Word msg) /\(p=YaX ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,Ya0u frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->YYH z frame(w2n rec+104)))) ->
(forall depth finish v handler done,reached Yax after YaX depth ->
Yx depth=Yx after ->evaluate(YaX,depth)=(Ydq true v,finish) ->
reached Yax after YjZ handler ->Yl handler=Yl finish ->
FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->Yzg handler) ->
YaZL after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->
evaluate(YjZ,handler)=(Some(panSem.Return(ValWord frame)),done) ->
registered handler ->registered done /\forall a,watch a ->memory done a=memory handler a) ->
registered last /\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init InitQ LiftQ HeapQ StackQ VectorQ Away Sites HandlerSite.
set(Good:=fun s=>registered s /\forall a,watch a ->memory s a=memory after a).
assert(Initial:Good after)by(split;[exact Init|reflexivity]).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YcH _ _ _ U P)as(U' & P').
assert(Exit:forall s t,Yl t=Yl s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)Fm)(W a A)). }
assert(Pass:forall p en r z,Y1K after p en frame r ->reached Yax after p en ->
evaluate(p,en)=(r,z) ->(track ->p=Yh guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=YaX \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Yce en /\YbWy en frame /\Yj en frame 16=Word(n2w 0) /\YD en frame /\Yj en frame 112=Word msg) ->Good en ->Good z /\(track ->p=YaX ->Yj z frame 112=Word msg) /\(p=YaX ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,Ya0u frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->YYH z frame(w2n rec+104)))).
{ intros p en r z Kind To Ev StartLink Extra Placed[Reg W].
pose proof(YaN _ _ _ _ To)as T;rewrite Run,Ev in T;cbn[snd]in T.
destruct(Sites p en r z Kind To Ev ltac:(lia)W StartLink Extra Placed Reg)as((End & Same) & SavedLink);split;[|exact SavedLink].
split;[exact End|intros a A;exact(eq_trans(Same a A)(W a A))]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group & Cat) & W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(MoveQ:forall s t,registered s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Reg Eq Dom Byte Qs.
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(HeapQ s t h Reg _(conj Gl(fun _ _ a _=>f_equal(fun m=>m a)Mem))Qs);constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
assert(Prepared:forall post,reached Yax after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->(track ->Yj post frame 112=Word msg) ->Q post ->Good post ->Good last).
{ intros post To Ev Active PostLink PostQ(Reg & W).
destruct(YbjE input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (Yn _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)
as(launch & en & mid & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & MessageLink & Geometry & Quiet).
pose proof(Yn _ _ _ _ _ _ To Visit)as ToLaunch.
assert(G:Good en).
{ split;[exact RegEn|intros a A;destruct(Away a A)as(b & len & R & Fit);exact(eq_trans(Older b len a R Fit)(W a A))]. }
assert(Qen:Q en)by exact(LiftQ launch en In(HeapQ post launch h Reg HF Cells PostQ)).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof Geometry as(ActiveEn & Fr & Empty & rec & Name & Low & Gap).
assert(StackEn:track ->Ya0 en frame rec)by(intro Yes;exact(conj ActiveEn(conj Name(conj Empty(proj1(StackQ en Qen Yes)))))).
assert(NameHead:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal(@globals _ _)Fh:globals head=globals mid);exact(Yfaj en mid rec rv Me Name InitRun). }
assert(HeightField:YaaX frame(frame+n2w 16)%w)by(exists 16;split;[cbn;auto|reflexivity]).
assert(HeadFields:(forall a,Ya0u frame a ->memory mid a=memory en a) ->track ->
Yj head frame 16=Word(n2w 0) /\YD head frame /\Yj head frame 112=Word msg).
{ intros Keep Yes;split.
- change(Yj(Yl head)frame 16=Word(n2w 0));rewrite Fh.
exact(eq_trans(Keep _(or_introl HeightField))(proj2(StackQ en Qen Yes))).
- split;[change(YD(Yl head)frame);rewrite Fh;exact(Ybzw en mid frame rv Me ActiveEn InitRun)|].
change(Yj(Yl head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(Keep _(or_intror eq_refl))(eq_trans MessageLink(PostLink Yes))). }
assert(Gh:Good head /\(track ->Yce head /\YbWy head frame /\Yj head frame 16=Word(n2w 0) /\YD head frame /\Yj head frame 112=Word msg)).
{ destruct(classic(YjC en frame))as[IsQuiet|NQ].
- split.
+ destruct(Quiet IsQuiet)as(R & K);split;[exact R|intros a A;destruct(Away a A)as(b & len & Rb & Fit);
exact(eq_trans(K b len a Rb Fit)(W a A))].
+ intro Yes;split.
2:{ split.
2:{ apply HeadFields;[|exact Yes]. intros a Field.
apply(proj2(Yag8 en mid frame rec rv Me Empty ActiveEn Name Fr Gap IsQuiet InitRun)).
exact(proj1(YcCm frame rec a Fr Gap Field)). }
exists rec;exact(conj NameHead(conj Low(YaZV mid head frame _(f_equal memory Fh)
(YgJ9 en mid frame rec rv Me Empty Fr ActiveEn Name(VectorQ en rec Qen Yes Name)IsQuiet InitRun)))). }
exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya0(Yl head)frame rec);rewrite Fh.
exact(Yb7v en mid frame rec rv Me Fr Gap(StackEn Yes)IsQuiet InitRun).
- assert(Writer:Y1K after(Yh guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
destruct(Pass _ en _ mid Writer(Yn _ _ _ _ _ _ ToLaunch Entry)InitRun
(fun T _=>eq_trans MessageLink(PostLink T)) (fun _=>Qen)ltac:(intros _ Eq;discriminate)G)
as(Gmid & _ & _ & Fields).
split;[exact(Exit mid head Fh Gmid)|intro Yes].
split.
2:{ split;[exists rec;exact(conj NameHead(conj Low(YaZV mid head frame _(f_equal memory Fh)(proj2(Fields Yes eq_refl)rec Name))))|].
exact(HeadFields(proj1(Fields Yes eq_refl))Yes). }
exact(Ye99 start en mid head lower frame rec rv M(Yad _ _ _ D)U P
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ ToLaunch Head))
(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh Me(StackEn Yes)Fr Low Gap InitRun(fun a Fld=>proj1(Fields Yes eq_refl)a(or_introl Fld))). }
apply(Exit finish last Fend);refine(proj1(Pass driver head(Some(panSem.Return out))finish _(Yn _ _ _ _ _ _ ToLaunch Head)Drive ltac:(intros _ Bad;discriminate Bad)ltac:(intros[Bad|Bad];discriminate Bad) (fun T _=>proj2 Gh T)(proj1 Gh))).
right;split;[now left|eexists;reflexivity]. }
pose proof(proj1(proj2 Layout))as Active.
change(Good last).
destruct(Ybkr after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold YD;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ intro _T;unfold Yj;rewrite(f_equal fst Same:memory post=memory after);exact Link.
+ exact(MoveQ after post Init Same(YbN _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)InitQ).
+ exact(Move after post Ma Same(YbN _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)Initial).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbN _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
assert(Kind:Y1K after YaX depth frame(Ydq raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
destruct(Pass _ _ _ _ Kind Depth Body ltac:(intros _ Bad;discriminate Bad) (fun _=>MoveQ after depth Init Eq Dom Byte InitQ)ltac:(intros _ Bad;discriminate Bad)Gd)as(Gf & DepthLink & Qfinish & _).
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
destruct(Exit finish handler Same Gf)as(RegH & WordsH).
destruct(HandlerSite depth finish v handler done Depth Eq Body Entry Same Msg Snap SavedBank WordsH Handler RegH)as(RegD & WordsD).
apply(Exit done last End);split;[exact RegD|intros a W;exact(eq_trans(WordsD a W)(WordsH a W))].
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold YD;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
* intro T;unfold Yj;rewrite(f_equal fst Same:memory post=memory finish);exact(DepthLink T eq_refl).
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(MoveQ finish post(proj1 Gf)Same);[rewrite Df,Dom;exact(YbN _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(Move finish post(YP _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbN _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.

Theorem YkCT input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=Yag base packet stop in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yax after msg packet ->reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(forall p en r z,Y1K after p en frame r ->reached Yax after p en ->evaluate(p,en)=(r,z) ->
lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->registered en ->registered z /\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached Yax after YaX depth ->
Yx depth=Yx after ->evaluate(YaX,depth)=(Ydq true v,finish) ->
reached Yax after YjZ handler ->Yl handler=Yl finish ->
FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->Yzg handler) ->
YaZL after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->
evaluate(YjZ,handler)=(Some(panSem.Return(ValWord frame)),done) ->
registered handler ->registered done /\forall a,watch a ->memory done a=memory handler a) ->
registered last /\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YgQI False(fun _=>True)input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Logic.I(fun _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ Bad=>False_rect _ Bad) (fun _ _ _ Bad=>False_rect _ Bad)Away _ Handler).
intros p en r z Kind To Ev T W _ _ _ Reg;split;[exact(Sites p en r z Kind To Ev T W Reg)|split;[intros[]|split;[intros _;exact Logic.I|intros[]]]].
Qed.

Theorem YkCS input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=Yag base packet stop in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yax after msg packet ->reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(forall p en r z,Y1K after p en frame r ->reached Yax after p en ->evaluate(p,en)=(r,z) ->
lower<=clock z ->registered en ->registered z /\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached Yax after YaX depth ->
Yx depth=Yx after ->evaluate(YaX,depth)=(Ydq true v,finish) ->
reached Yax after YjZ handler ->Yl handler=Yl finish ->
FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->Yzg handler) ->
evaluate(YjZ,handler)=(Some(panSem.Return(ValWord frame)),done) ->
registered handler ->registered done /\forall a,watch a ->memory done a=memory handler a) ->
registered last /\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YkCT input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away _ _).
- intros p en r z K At Ev Time0 _;exact(Sites p en r z K At Ev Time0).
-
intros depth finish v h done Dp Eq Ev At Same Msg Snap _ _ Ex G;exact(Handler depth finish v h done Dp Eq Ev At Same Msg Snap Ex G).
Qed.
End QIZ.

Module QOS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Q3r QdJ QlH QdU Qem Qc4 Qas Qd2 QqU QjO QgC Qes Qbpj QF9 QVL QTK QmF QaG QaA QaR Qar Qbf QhX Qbm Qad QJ QU QQ Qab QeU Qeb Qa4 QbM Qaz QbX Qsw Qae Qaq QY Qa9 Qpv Qk2 QD6 Qbx QbA QUj.
Open Scope N_scope.

Definition YcdD {F}(s:state 64 F)msg(fence:word 64):=
forall i,i=152 \/i=160 ->w2n fence<=w2n(Y8(memory s)msg i).

Lemma YlKX {F}(s:state 64 F)msg fence first:
YLR s msg fence first ->YcdD s msg fence.
Proof.
intros(top & rows & Ptr & A & High & Low & M & End & Warm & Gr & ND & Bound)i I.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(Yj s msg 152=Word(Yv r))in R;change(Yj s msg 160=Word(Yv q))in Q.
unfold Y8,Yj in *;destruct I as[->| ->];[rewrite R;cbn;specialize(Bound r(or_introl eq_refl))|
rewrite Q;cbn;specialize(Bound q(or_intror(or_introl eq_refl)))];lia.
Qed.

Lemma Yfh9 {F}(s:state 64 F)msg fence ws:
YcdD s msg fence ->List.Forall2(YaP s msg)message_access_rows ws ->
forall r,List.In r ws ->w2n fence<=w2n(Yv r).
Proof.
intros Floor Warm.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(Yj s msg 152=Word(Yv r))in R;change(Yj s msg 160=Word(Yv q))in Q.
intros item[<-|[<-|[]]];[specialize(Floor 152(or_introl eq_refl))|specialize(Floor 160(or_intror eq_refl))];
unfold Y8,Yj in *;[now rewrite R in Floor|now rewrite Q in Floor].
Qed.

Lemma YkXL {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:
YZ s bs tx msg fence first owns ->Yo s hp ->
Ycr parts records zones fence(w2n hp-w2n fence) ->YcdD s msg fence ->
YzQ s hp parts records zones msg.
Proof.
intros(h & os & fs & ws & H & Al & High & Bs & Tx & Low & M & End & Bg & Tg & Rows & Tr & Warm & Gr & _)Ptr Slab Floor.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
split;[apply(Ybwp _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
pose proof(Yfh9 s msg fence ws Floor Warm)as Bound.
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(Ybwp _ _ _ _ _ _ _ Slab).
- pose proof(Bound r I);pose proof(YqX s hp r p n Ready Seg);lia.
- destruct Ready as(Base & Width & Wide & Live);pose proof(Ycu s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.

Theorem YkCy {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
YcdD s msg fence ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX)Heat.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tx & Fence & After & Top & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(more:=Y8C parts fence(w2n hp-w2n fence)).
destruct(YeTQ s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D & Slab).
assert(Ret:forall p len,Ycr parts records zones p len ->Ycr more records zones p len)
by(intros p len R;exact(YaKj _ _ _ _ _ _ _ R)).
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs & TxR & Ce & Bu & Ky);exact(conj(Ret _ _ Bs)(conj(Ret _ _ TxR)(conj(Ret _ _ Ce)(conj(Ret _ _ Bu)(Ret _ _ Ky))))).
- split;[apply(Ybwp _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(YkXL s hp more records zones msg fence first bs tx owns Tables H Slab Heat).
Qed.

Import QlH QasK Qv9.
Theorem YjUC {F}(e s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence top packet bytes:
mapped e ->YaV e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=w2n arr+128 ->w2n bs<=floor ->Yo e fence ->Yo s top ->aligned 3 top ->
w2n fence<=w2n top<=w2n Yy ->memaddrs s=memaddrs e ->be s=be e ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory s x=memory e x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals s)k=FLOOKUP(globals e)k) ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros M Group(h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Order Below H T A Span Dom Byte Keep Names Gap.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(Ye4K e s bs pl rows n bo arr tx log buf dir floor h top seg rec zones
M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
assert(Reads:Y2S s top dir seg rec zones(w2n h)).
{ destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(Yacm e s h top dir seg seg rec zones(w2n h)index
Dir(Yafo e h dir seg rec zones(w2n h)Dir(N.le_refl _))Pieces Global
(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr e s h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Yc1 e h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia. }
destruct S as(old & fresh & B & Tr & Full & Sep).
destruct(I top old fresh T B Tr Full)as(index & Name & Width & Low & Ready & Apart & Scratch & Safe).
exists top,seg,rec,zones,old,fresh,index.
split;[exact T|split;[exact D|split;[exact B|split;[exact Tr|split;[exact(Y2c s top _ _ Full)|]]]]].
split;[intros r In _;exact(proj1(proj1 Full r In))|].
split;[exact Sep|split;[exact Name|split;[exact Width|split;[exact Low|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split.
- split;[exact Reads|exact(catalog_limit _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir))))))].
- intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia.
Qed.

Import QQ0 Qb7 Qan Qbo QZ.
Import Qfn.

Lemma YhOG {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet bytes msg first owns:
bounded_scan_catalog s bs pl rows n bo arr tx log buf ws dir floor fence packet bytes ->
YZ s bs tx msg fence first owns ->YcdD s msg fence ->YbA s msg.
Proof.
intros(h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & Fence & _)Heat hp index Ptr Nm Ri b len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(Yfh9 s msg fence warm Heat Warm r In).
pose proof(YqX s _ r p k R Piece);lia.
Qed.

Definition YaE3 {F}(site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:=
forall en packet stop msg first owns,
YLR site msg fence first ->table_heap_frame site en packet stop ->
(forall k,List.In k[strlit "bal_accounts";Yae false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->
YZ en bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
registered_scan_tables en bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA en msg /\
bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor fence packet(w2n stop-w2n packet) /\
w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg.

Theorem Yhos {F}(e site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:
mapped e ->Yaim e site ->
(forall h x,Yo e h ->w2n YF<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
YaV e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->Yo e fence ->
w2n YF<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
YaE3 site bs pl rows n bo arr tx log buf ws dir floor fence.
Proof.
intros M((f & h & Fp & Hp & Span) & Path & Dom & Byte & Globals)Words Group Scan Fence Sponge Ord Floor
en packet stop msg first owns Warm Frame Keys Runtime Owned.
destruct Frame as[Heap Top Al Size BG TG DomEn ByteEn Older].
pose proof(eq_trans(eq_sym Fp)Fence)as E;injection E as <-.
pose proof(eq_trans(eq_sym Hp)Heap)as E;injection E as ->.
assert(C:bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor f packet(w2n stop-w2n packet)).
{ refine(YjUC e en _ _ _ _ _ _ _ _ _ _ _ _ f stop packet _ M Group Scan Ord
ltac:(lia)Fp Top Al ltac:(lia) (eq_trans DomEn Dom)(eq_trans ByteEn Byte)_ _ ltac:(lia)).
- intros x B End;rewrite Older by lia;apply(Words f x Fp);lia.
- intros k[<-|[<-|[<-|[<-|[]]]]];[rewrite BG|rewrite TG|rewrite(Keys _(or_introl eq_refl))|
rewrite(Keys _(or_intror(or_introl eq_refl)))];apply Globals;cbn[List.In Yhc];tauto. }
assert(Heat:YcdD en msg f).
{ intros i Off;pose proof(YlKX site msg f first Warm i Off)as K.
destruct Warm as(top & warm & Ptr & A & High & Low & Before & Bound & _).
pose proof(eq_trans(eq_sym Ptr)Heap)as E;injection E as <-.
unfold Y8 in *;rewrite Older;[exact K|destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt top);lia);lia]. }
split;[exact(YkCy en _ _ _ _ _ _ _ _ _ _ _ _ packet _ msg f first owns Runtime Owned ltac:(lia)C Heat)|].
split;[exact(YhOG en _ _ _ _ _ _ _ _ _ _ _ _ f packet _ msg first owns C Runtime Heat)|split;[exact C|]].
destruct Group as(h & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)Fp)as E;injection E as <-.
destruct Runtime as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
assert(Pl:w2n pl+64<=w2n h)by(apply(proj2(proj2(Fits pl 64 ltac:(left;right;left;auto))))).
assert(Bo:w2n bo+72<=w2n h)by(apply(proj2(proj2(Fits bo 72 ltac:(left;right;right;right;left;left;right;left;auto))))).
split;lia.
Qed.

Lemma YbmT {F}(site en after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns:
YaE3 site bs pl rows n bo arr tx log buf ws dir floor fence ->
YLR site msg fence first ->table_heap_frame site en packet stop ->table_heap_frame en after hp hp ->
(forall k,List.In k[strlit "bal_accounts";Yae false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->
(forall k,List.In k[strlit "bal_accounts";Yae false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k) ->
YZ after bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA after msg) /\w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg.
Proof.
intros Seed Warm[P End Al Span B T D Byte Old] [Start Top Al2 Span2 B2 T2 D2 Byte2 Old2]K J Gr Owned.
pose proof(eq_trans(eq_sym Start)End)as E;injection E as <-.
assert(Frame:table_heap_frame site after packet hp).
{ constructor;try assumption;try congruence;intros a Small;rewrite Old2 by lia;exact(Old a Small). }
destruct(Seed after packet hp msg first owns Warm Frame(fun k I=>eq_trans(J k I)(K k I))Gr Owned)
as(Scan & Ix & Bounded & Pl & Bo).
exact(conj(conj Scan Ix)(conj Pl Bo)).
Qed.
End QOS.

Module QDL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QY QZ.
Open Scope N_scope.

Import QD6 QaG Qar Qe0 Qa4 Qaq Qad QaA Qbm QbI Qae.
Definition YzE {F}(en:state 64 F)msg tab:=
Yj en msg 152=Word tab /\Yj en tab 72=Word(n2w 0).

Definition YOT {F}(s:state 64 F)msg(hp:word 64):=
exists tab,YzE s msg tab /\w2n msg+176<=w2n tab /\w2n msg+176<=w2n hp /\w2n tab+88<=w2n hp.
Theorem Ybmv {F}(s:state 64 F)msg fence first hp:
YLR s msg fence first ->Yo s hp ->YOT s msg hp.
Proof.
intros(top & rows & Ptr & A & Max & Floor & Msg & Bound & Bind & Group & Unique & Older)H.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & Slot) & _);change(Yj s msg 152=Word(Yv item))in Slot.
destruct(proj1(proj1 Group item(or_introl eq_refl)))as(L & Width & Wide & Live).
pose proof(YgU _ _ _ _ _ _ Live L Wide(Yv item)88(or_introl(conj eq_refl eq_refl)))as Size.
pose proof(Older item(or_introl eq_refl))as FloorTab.
exists(Yv item);split;[exact(conj Slot(YcDj _ _ _ _ _ _ Live))|lia].
Qed.
Theorem Yafe {F}(s t:state 64 F)msg hp stop:
YOT s msg hp ->table_heap_frame s t hp stop ->YOT t msg stop.
Proof.
intros(tab & (Slot & Head) & FloorTab & Msg & Tab)Frame;pose proof(table_heap_span _ _ _ _ Frame)as Range.
exists tab;split;[|lia];unfold YzE,Yj in *;split;rewrite(table_older_words _ _ _ _ Frame);
try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QDL.

Module QNo.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qft QdE Qfc Qa8 QaQ QaDL QhK Qic QaR QhX Qv9 QaA QbC Qas QgA Qad QsS Q4L QY Qab QZ Qbo QfG Qae Qai Qcx Qaj QT QN QU.
Import QOS Qes Qfn QD6 Qagy QbM Qaw QaO Qar Qbm QaG Qbf Qkj QcU.
Import QyY.
Import QDL.
Open Scope N_scope.

Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=Yc5 bo arr)).

Definition Ye4M msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall after last frame packet stop,
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA after msg) ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->Ysb after msg bs ->YOT after msg stop ->registered after ->
registered last /\forall a,watch a ->memory last a=memory after a.


End RegisteredTail.

Theorem YgvR input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall site ls msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),
Ye4M start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg) ->
(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->YaE3 site bs pl rows n bo arr tx log buf ws dir floor fence ->YLR site msg fence first ->Ysb site msg bs ->
YbjF start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch Tail Earlier ArrTx Seed Warm Recipient
en mid frame packet stop owns registered Origin Root Run Cut Named Room Span Prefix Keys Init.
assert(SiteFrame:table_heap_frame site en packet stop).
{ destruct Prefix as[Ptr Top Al End BG TG Dom Byte Older];constructor;assumption. }
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
refine(YkD7 input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch
Origin Root Run Cut Named Room Span _ Init _).
{ intros hp Ptr a A;destruct(Seed en packet stop msg first owns Warm SiteFrame
(fun key I=>Keys key(or_intror(or_intror I))) (proj1 Init)Owned)as(_ & _ & _ & Pl & Bo).
pose proof(table_heap_after _ _ _ _ SiteFrame)as End;unfold Yo in Ptr,End;rewrite Ptr in End;injection End as <-.
pose proof(Earlier a Pl Bo A);lia. }
intros after last hp Frame Names After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Reg.
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yae false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Names;cbn;tauto. }
destruct(YbmT site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame(fun key I=>Keys key(or_intror(or_intror I)))Names2(proj1 Reg)Owned)as(Scan & Pl & Bo).
pose proof(YagR site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as Stop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yo in Stop,Before;rewrite Stop in Before;injection Before as <-.
pose proof(YagR en after msg bs stop stop InEn Frame ltac:(pose proof(table_heap_span _ _ _ _ SiteFrame);lia))as InAfter.
pose proof(Ybmv site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yafe site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yafe en after msg stop stop EntryHead Frame)as AfterHead.
exact(Tail after last frame packet stop After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Scan Pl Bo ArrTx InAfter AfterHead Reg).
Qed.
End QNo.

Module QuT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=Yc5 bo arr)).

Definition Ygvt msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->Ysb after msg bs ->YOT after msg stop ->registered after ->
forall p en r z,
(Y1K after p en frame r \/p=YjZ /\~Yzg en /\YD en frame /\Ya en(strlit "msg")msg /\scan en /\
~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->
reached Yax after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->
(registered z /\forall a,watch a ->memory z a=memory en a) /\
(p=YaX ->(exists v,r=Ydq true v) ->scan en ->scan z).
Definition YdI9 msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,
Ygvt msg tx log buf dir floor fence first base watch after last frame packet stop.



End RegisteredTail.

Theorem YjUE input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),
base fence(w2n first-w2n fence) ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->
w2n a+8<=w2n msg /\exists b len,base b len /\YA b len a) ->
YdI9 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
Ye4M start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(YkCS input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b & len & R & Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind To Ev Time Reg;exact(proj1(Sites p en r z(or_introl Kind)To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(YaN _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(Yyt after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq)(YbN _ _ _ _ Depth)(Qbg.reached_byte_order _ _ _ _ Depth)Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s(Gr & hp & parts & records & zones & old & fresh & index & H & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(YaN _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:Y1K after YaX depth frame(Ydq true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites YaX depth _ finish(or_introl Kind)Depth Body ltac:(lia)(ToHeap depth(proj1 Sd)))
eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA handler msg).
{ refine(Yyt finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YP _ _ _ _ Body Md)_ _ _ _ Slab Sf);
[exact(f_equal(@memory _ _)Same)|exact(f_equal(@globals _ _)Same)|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)]. }
assert(Active:YD handler frame).
{ unfold YD;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Msg).
destruct(classic(Yzg handler))as[Match|No].
2:{ assert(Auth:~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Md);apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(Yaq1 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exact(proj1(Sites YjZ handler _ done(or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl)))))))Entry Handler ltac:(lia)RegH)). }
destruct(YcH _ _ _ U P)as(U' & P').
destruct(YgnN start handler done lower frame msg(ValWord frame)bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns
M(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Entry)ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia)
(proj1 Layout)Active Hmsg Match Handler Slab(proj1 Sh)(proj2 Sh))as((Result & _) & Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End QuT.

Module QaV3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.
Theorem Yhjb {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
YZ s bs tx msg fence first owns ->List.In spec tx_rows ->
Yj s tx(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybg s tx _ _ spec Tx Member)as(pre & target & post & Fresh & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yg8 s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(front++target::tail))by apply in_elt.
assert(Ne:Yv target<>Yv r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yv front)(map Yv tail)(Yv target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Wide b len Seg)as(L & Size & Hi).
exact(YjU s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi
(proj1(YeZ _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End QaV3.

Module QayR.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import QaIn Qagv Qk2.
Import QaiC QaV3 QON Qmy.
Theorem YdQ9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
destruct(Ybg s tx _ _ spec Tr Member)as(xs & q & ys & Eq & (_ & Field) & Fmt & Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Qr:Ybb s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(YjU s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yb02 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L & Size & End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:fresh=fs)by(apply(Yg8 s hp hp tx _ _ _ Tr Trow);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]).
apply in_or_app;left;apply in_or_app;right;rewrite <-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(YeZ owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YA in *;lia.
- intros b k a Seg Cell;destruct Ready as(L & W & Wide & Live).
destruct(YgU s hp _ _ _ _ Live L Wide b k Seg)as(Lb & Min & End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(YeZ(YV index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(Yhjb s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End QayR.

Module QauS.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import QTq QayR Qh5 QhK QfG Qfn.

Theorem YdQ8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA t msg) /\
forall a,YiS pl bo a ->memory t a=memory s a.
Proof.
intros regular base Sub M Inv Ix Tin Mark Slot Fit Q D K V Run.
assert(Init:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first base)
by(exact(conj(Yd4 s bs tx msg fence first owns base Sub(proj1 Inv))(proj2 Inv))).
assert(Regular:forall b len,regular b len ->owns b len)by(intros;apply Sub;left;now left).
destruct(YgRi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Sub M Inv Tin Mark Slot Fit Q D K V Run)as(Full & Keep).
split;[split;[exact Full|]|].
- exact(YdQ9 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret Init Ix Tin Slot M D K V Run).
- assert(Pl:owns pl 64)by(apply Regular;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Regular;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b & len & O & C).
exact(Keep b len a(Regular b len(or_introl O))C).
Qed.
End QauS.

Module Qard.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QQ QU Qab QT QN QhK Qh5 Qes Qfn QaR QaA Qaq Qad QbC Qas QZ QY QgA Qd7 Qc5 QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import QcT QaO Qar QauS QfT QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Import QapZ Qcsq Qdp QON Qbn QfG.
Definition YbFN {F}(x:state 64 F)(bs:word 64):=exists key,Ya x(strlit "addr")key /\88<=w2n key /\w2n key+20<=w2n bs.
Lemma YdFk(bs key:word 64)(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->88<=w2n key ->w2n key+20<=w2n bs ->Yb5 20 owns key.
Proof.
intros O L U;split;[pose proof(w2n_lt bs);lia|].
intros a(j & J & ->);exists(n2w 88),(w2n bs+80-88);split;[exact O|].
unfold YA;rewrite(Ynn key 20 j ltac:(pose proof(w2n_lt bs);lia)J).
change(w2n(n2w 88:word 64))with 88;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem YeOi {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
(forall b len,Yag base packet stop b len ->owns b len) ->mapped x ->(field=Ysz \/field=block_reads) ->(exists key,Ya x(strlit "addr")key /\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key & Named & Query)En Eval Flow(Gr & Ix).
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YA0 x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(Ya x(strlit "addr")actual)in Actual;
unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
exact(YdQ8 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Build_record_table 8 20 24 32)dst key(n2w 1)v owns Sub M Gr Ix ltac:(left;reflexivity)ltac:(left;reflexivity)Slot(proj1 Query)(proj2 Query)D K V Eval).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;now left).
destruct(YeYO call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YaC dst key(n2w 1)v owns Sub M Gr Member Slot(or_introl Query)D K V Eval)as(Full & Keep).
split;[split;[exact Full|]|].
+ refine(YdQZ call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first YaC dst key(n2w 1)v _ Ix Member Slot M D K V Eval).
exact(conj(Yd4 call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
+ assert(Pl:owns pl 64)by(apply Sub;left;left;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b & len & O & C).
exact(Keep b len a(Sub b len(or_introl(or_introl(or_introl O))))C).
Qed.

Theorem YeNb {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag(fun b len=>base b len \/(b=bo /\len=Yc5 bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
mapped x ->(field=Ysz \/field=block_reads) ->YbFN x bs ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan M Cases(key & Named & Lo & Hi)En Eval Flow Gr.
refine(YeOi x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ M Cases _ En Eval Flow Gr).
- intros b len[I|I];[left;now left|now right].
- exists key;split;[exact Named|apply(YdFk bs key owns);try assumption].
left;left;left;left;unfold Ybp;right;right;right;right;right;auto.
Qed.
End Qard.

Module Qar6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qav QeV QaV Qbr Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r Qaa QU Qam Qah ProtectedGlobal Qa2 Qbd.
Import Qbi QjZ QbD QEM Qbt QcZ QyY QfU QMt Qaau QzS QvF Q8m Qax QRT QaP Qbz QZ QaJ QY QkO QFs QaE.
Import Qaeq Qama Qard.
Lemma Yc4y q f args:
YWz q=true ->YJ q f args ->Yb7P f=true /\args=[Var Local(strlit "recipient")].
Proof.
destruct q;cbn[YWz];try discriminate;intros Test Here.
destruct Here as[<- <-];repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[K F];apply bool_decide_spec in K;subst.
apply orb_true_iff in F as[A|A];apply bool_decide_spec in A;subst;vm_compute;split;reflexivity.
Qed.
Theorem YdNr {F}(en u a:state 64 F)ev msg bs q f args body ls rt tab:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Ysb en msg bs ->
reached YaF en q u ->YJ q f args ->YWz q=true ->
QJ.entry_call u f args body ls rt ->
reached body(set_locals ls(dec_clock u))(YkU tab)a ->
(tab=QfT.Ysz \/tab=block_reads) ->YbFN a bs.
Proof.
intros C Ev D Link Cells Visit Here Primary En It Cases.
destruct(Ydsx en u ev msg bs q f args C Ev D Link Cells Visit Here Primary)as(ptr & Named & Lo & Hi).
destruct(Yc4y q f args Primary Here)as(Name & ->).
pose proof(YN _ _ C _ _ Visit)as Cu.
destruct(Ycvk u f body ls rt ptr(strlit "recipient")Cu Named Name En)as(Check & Bind).
exists ptr;split;[|unfold sourceBase in Lo;lia].
apply(YbwV body(set_locals ls(dec_clock u))ptr Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
Qed.
End Qar6.

Module QaV4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qav QeV QaV Qbr Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r Qaa QU Qam Qah ProtectedGlobal Qa2 Qbd.
Definition Yh5t p:=match p with Seq a _=>YaCo transaction_code a|_=>false end.
Local Abbreviation mark:=(YkU transaction_code).
Local Abbreviation seqmark:=(Seq mark YIi).
Example code_mark_parents:Ypz(YaCo transaction_code)seqmark /\Ypz Yh5t YciE.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example make_preserves_buffer:call_global_check(strlit "sk_buf")(preserves_key(strlit "sk_buf")4)(Yh guestFn_sk_make)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_tail_distinct:mark<>YIi /\seqmark<>Yh guestFn_sk_make.
Proof. vm_compute;split;discriminate. Qed.
Lemma Yaha {F}(start s:state 64 F)buf:
code start=Yi ->reached QG.entry_call start mark s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->Ya s(strlit "k")buf.
Proof.
intros C At Buf Fit.
destruct(Yks _ _ _ _ _(proj1 code_mark_parents)C At eq_refl)as(mid & Seen & Edge).
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|exfalso;exact(proj1 code_tail_distinct Bad)].
destruct(Yks _ _ _ _ _(proj2 code_mark_parents)C Seen eq_refl)as(x & Root & Bind).
rewrite(proj1 code_insert_suffix)in Bind.
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ Root).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct(Ybn2 _ _ _ _ _ _ _ _ Bind)as[(ls & sh & (vs & A & L & T) & _)|
(b & ls & sh & v & fin & (vs & A & L & T) & Make & _ & ->)].
- pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;exfalso;apply(proj2 code_tail_distinct);congruence.
- pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as ->.
change(FLOOKUP(globals fin)(strlit "sk_buf")=Some(ValWord buf))in Buf.
pose proof(YbD(strlit "sk_buf")_(Ybw _ 4)_ make_preserves_buffer(set_locals ls(dec_clock x))fin _ Cx Make)as Stable.
rewrite Stable in Buf;rewrite(YPT(set_locals ls(dec_clock x))fin buf v Cx Buf Fit Make);apply YaS.
Qed.
End QaV4.

Module QarN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Theorem YeOj {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
(forall b len,Yag base packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start(YkU transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ynp transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0 & Bs0 & Sk)En Eval Flow(Gr & Ix).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YE bs).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YA0 x transaction_code body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(YdQ8 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop row dst key(n2w 1)v owns Sub Mx Gr Ix Tin ltac:(cbn;tauto)Slot ltac:(change(w2n key+52<=dimword 64);lia)_ Dst Key Val Eval).
- intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem YeNc {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag(fun b len=>base b len \/(b=bo /\len=Yc5 bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
mapped start ->reached QG.entry_call start(YkU transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ynp transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan.
apply(YeOj start x z body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QarN.

Module QCM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start(site & ls & ret & At & Enter & Run & Time & Named & Heap & Path)To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(Yc9 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(YoV input ctxt s0 k out p en D R
(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Path To))).
Qed.

Theorem YjZY {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
(forall b len,Yag base packet stop b len ->owns b len) ->
mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros base scan Sub M(bs0 & Name & Key)Pl Bound Early Tx Enter call Eval Flow(Gr & Ix).
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
set(key:=YE bs)in *;assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
destruct(YcG x z(strlit "sk_make")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn call z key v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
assert(Own:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Bo72:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Gr)as(h0 & os & fs & ws0 & Ptr0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bo 72 Bo72)as(_ & _ & BoRoom).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Before:w2n key+52<=w2n tx)by lia.
assert(Order:Yah bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
split;[split|].
- exact(YaQY call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 M Gr
(or_intror(conj eq_refl(conj eq_refl Size)))Low Before Own G D B W).
- refine(YcCB call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Order Size G D B W).
exact(conj(Yd4 call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- intros a[L|[Lo Hi]];apply W;[|right;lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt tx);pose proof(w2n_lt h0);lia);[left|left|right|right];lia.
Qed.


Theorem YeNp {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag(fun b len=>base b len \/(b=bo /\len=Yc5 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros base owns scan.
apply(YjZY x z args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QCM.

Module Qawr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YhKJ {F}(x z:state 64 F)args body ls rt r:
mapped x ->Y7 x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
(forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)k=FLOOKUP(globals call)k) /\
forall a,w2n a+8<=scratchStart ->memory z a=memory call a.
Proof.
intros M(h & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Range & _)Enter call Eval Flow.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 M)Eval). }
destruct(Yaqc x z args body ls rt v M Enter Eval)as(len & -> & N & Fit).
destruct(Y2X call z len fp sp v(proj1 M)N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
split;[|intros a Bound;apply Keep;left;lia].
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yfvg {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->Y7 x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros M A Enter call Eval Flow scan(Gr & Ix)Region Pl Bo.
destruct(YhKJ x z args body ls rt r M A Enter Eval Flow)as(Keys & Words).
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
assert(Top:Yo z h)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
split.
- refine(Yad5 call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h h 48 ltac:(lia)ltac:(lia)ltac:(lia)
M Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun k I=>Keys k(or_intror I))Dom Byte _).
change(w2n h<=scratchStart)in Max;intros;apply Words;lia.
- intros a[L|[_ Bound]];apply Words;change(w2n h<=scratchStart)in Max;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qawr.

Module QP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=Yc5 bo arr)).









End RegisteredTail.
End QP6.

Module Qaeh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qns QpM Qao Qce QbU Qb1 Qbq Qau Qfc QZ QY QdH Qcl QaM Qaa QJ Qaf QG QQ QN QT Qab Qft QU Qaj Qai Qbl Qa2.
Import Qag Qac QaQ QcgW QLG QiN QWv QJh QabH Qmc QkO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qyc Qaq6 Q6n QhN Qbe Qcv.
Example delegation_prefix_check:
reached_prefix_check YbdM Y3T Yk6(fun _=>false)YaX=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YaAE {F}(en u:state 64 F)q args:
code en=Yi ->reached YaX en q u ->YJ q(strlit "set_delegation")args ->
Yx u=Yx en.
Proof.
intros C At Here.
refine(reached_prefix_sound YbdM Y3T Yk6(fun _=>false)YaX en
(fun s=>Yx s=Yx en)_ _ _ nested_delegation_excluded _ delegation_prefix_check
en q u C(reached_root _ _)eq_refl At _).
- intros s t E H;exact(eq_trans E H).
- intros p Pure x o y Visit E Run _;exact(eq_trans(Ydf _(@YgZ _)p Pure x y o(YN _ _ C _ _ Visit)Run)E).
- discriminate.
- destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity.
Qed.
End Qaeh.

Module QarO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Local Opaque Yi guestAst evaluate.
Import QFo Q8m Qax QsF QfU QEc QaV QeV Qaf Qaa.
Open Scope N_scope.

Import QaP Qbz Qbi.
Import alist.
Fixpoint scoped_discard key(mark:prog 64->bool)allow(p:prog 64):bool:=match p with
|Seq a b=>framed key a &&scoped_discard key mark allow a &&scoped_discard key mark allow b
|If _ a b=>scoped_discard key mark allow a &&scoped_discard key mark allow b
|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_discard key mark allow b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k)) &&scoped_discard key mark allow b
|Call(Some(None,None))f _=>allow f
|Store _ _=>true
|_=>excludes_site mark allow p end.
Lemma Yg2q {F} key mark allow
(closed:forallb(YaE mark allow)(functions guestAst)=true)p:
scoped_discard key mark allow p=true ->forall(s t:state 64 F)q,
code s=Yi ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Check At);congruence];
destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(a & u & Step & More)];try reflexivity;
pose proof(Ye5 _ _ _ _ C Step)as Cu;cbn[scoped_discard]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D & Ok);inversion Step;subst;rewrite(IHp Ok _ _ _ Cu More Q);apply Y0p,D.
- inversion Step.
- destruct Check as((Fr & L) & R);inversion Step;subst.
+ exact(IHp1 L _ _ _ Cu More Q).
+ rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybl;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try destruct dst;try destruct handler;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Check At);congruence].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh mark allow closed _ _ _ _ _ _ C H Check)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _ Cu Safe More);congruence.
- destruct Check as((Allowed & D) & Ok);inversion Step;subst.
+ match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _ Cu Safe More);congruence.
+ rewrite(IHp Ok _ _ _ Cu More Q);apply Y0p,D.
Qed.
Example copied_warm_key_scope:
forallb(YaE Y9Z YnV)(functions guestAst)=true /\
scoped_discard(strlit "daddr")Y9Z YnV Yj8=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yh9b {F}(mid u y:state 64 F)q key frame p ls rt o:
code mid=Yi ->Ya mid(strlit "daddr")key ->reached Yj8 mid q u ->Y9Z q=true ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->
evaluate(p,call)=(o,y) ->Yaf o ->
exists en fin tab ret,Yj call frame 168=Word tab /\
reached p call(Yh guestFn_htab_set)en /\Yl en=Yl call /\Ya en(strlit "t")tab /\Ya en(strlit "key")key /\
Ya en(strlit "value")(n2w 1) /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) /\
Yl y=Yl fin /\clock y=clock fin.
Proof.
intros C Word At Mark Enter call Ev Run Flow.
pose proof(YN _ _ C _ _ At)as Cu.
assert(K:Ya u(strlit "daddr")key).
{ unfold Ya;rewrite(Yg2q(strlit "daddr")Y9Z YnV(proj1 copied_warm_key_scope)
Yj8(proj2 copied_warm_key_scope)mid u q C At Mark);exact Word. }
destruct(Ydi u _ _ p ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "daddr"))Cu Enter warm_address_lookup eq_refl eq_refl)
as(w & -> & Arg & Bound).
change(Ya u(strlit "daddr")w)in Arg;unfold Ya in Arg,K;rewrite K in Arg;injection Arg as <-.
destruct o as[[| | | |v|tag v|]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yjh(Yh guestFn_warm_address,call)Cu ltac:(vm_compute;reflexivity)_ _ Run v eq_refl). }
destruct warm_address_facts as[Bd Lookup];rewrite Bd in Run.
pose proof(fun Fall=>YaB _ _ call y v Fall Run)as Steps;destruct(Steps eq_refl)as(st & Ins & Exit).
destruct(call_none _ _ call st Ins)as(b & ll & sh & ret & fin & En & Body & ->).
destruct(Ydi call _ _ b ll sh _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))Cu En Lookup eq_refl eq_refl)as(tab & -> & ReadSlot & T).
destruct(Ydi call _ _ _ ll sh _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))Cu En Lookup eq_refl eq_refl)
as(kw & _ & Kw & Key).
change(Ya call(strlit "addr")kw)in Kw;unfold Ya in Kw,Bound;change(FLOOKUP(locals call)(strlit "addr")=Some(ValWord key))in Bound;rewrite Bound in Kw;injection Kw as <-.
destruct(Ydi call _ _ _ ll sh _ _ _ 2%nat(strlit "value")(Const(n2w 1))Cu En Lookup eq_refl eq_refl)
as(vw & _ & Val & V);cbn[eval]in Val;injection Val as <-.
assert(EndFrame:Yl y=Yl fin /\clock y=clock fin).
{ rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;injection Exit as _ <-;split;reflexivity. }
assert(Reached:reached(Yh guestFn_warm_address)call(Yh guestFn_htab_set)(set_locals ll(dec_clock call))).
{ rewrite Bd;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact En]. }
exists(set_locals ll(dec_clock call)),fin,tab,ret.
exact(conj(YbJr call _ frame 168 tab Ev ReadSlot)(conj Reached(conj eq_refl(conj T(conj Key(conj V(conj Body EndFrame))))))).
Qed.

Import Qab.
Theorem Ya3a {F}(mid u y:state 64 F)q key frame p ls rt o lower
(P:state 64 F->Prop)(saved:word 64->Prop):
code mid=Yi ->Ya mid(strlit "daddr")key ->reached Yj8 mid q u ->Y9Z q=true ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->
evaluate(p,call)=(o,y) ->Yaf o ->lower<=clock y ->P call ->
(forall s t,mapped s ->Yl t=Yl s ->P s ->P t) ->mapped call ->
(forall en fin tab ret,reached p call(Yh guestFn_htab_set)en ->Yl en=Yl call ->
Yj en frame 168=Word tab ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
lower<=clock fin ->P en ->P fin /\forall a,saved a ->memory fin a=memory en a) ->
P y /\forall a,saved a ->memory y a=memory call a.
Proof.
intros C Key At Mark Enter call Ev Run Good Cut Init Move Mc Insert.
destruct(Yh9b mid u y q key frame p ls rt o C Key At Mark Enter Ev Run Good)
as(en & fin & tab & ret & Slot & Reach & Before & T & K & V & Exec & After & Time).
assert(SlotE:Yj en frame 168=Word tab).
{ unfold Yj in *;rewrite(f_equal(@memory _ _)Before:memory en=memory call);exact Slot. }
destruct(Insert en fin tab ret Reach Before SlotE T K V Exec ltac:(lia)(Move call en Mc Before Init))as(Post & Keep).
split;[apply(Move fin y(YP _ _ _ _ Exec(path_mapped _ _ _ _ Mc Reach))After Post)|].
intros a S;rewrite(f_equal(@memory _ _)After:memory y=memory fin), (Keep a S),(f_equal(@memory _ _)Before:memory en=memory call);reflexivity.
Qed.
End QarO.

Module Qan1.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QFo QarO QfU Qbi Qax Q8m Qbz Qam Qabx QhY Qac Qao.
Import QU9.
Local Opaque Yi evaluate.
Example warm_prefix_plan:
excludes_site Y9Z YnV(Yaah 100)=true /\
excludes_site Y9Z YnV(Yaah 3000)=true /\
excludes_site Y9Z YnV Yjb=true /\
YnV(strlit "warm_address")=true /\YnV(strlit "is_warm_address")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YfGZ {F}(copied paid:state 64 F)q frame:
code copied=Yi ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord frame) ->
reached Yj8 copied q paid ->Y9Z q=true ->
globals paid=globals copied /\forall a,a<>(frame+n2w 64)%w ->a<>(frame+n2w 184)%w ->memory paid a=memory copied a.
Proof.
intros C Ev At Mark.
destruct warm_prefix_plan as(Hot & Cold & Later & WarmFn & TestFn).
pose proof(proj1 copied_warm_key_scope)as Closed.
assert(Avoid:forall p(s:state 64 F),code s=Yi ->excludes_site Y9Z YnV p=true ->
reached p s q paid ->False).
{ intros p s Cs Check R;pose proof(YaT _ _ Closed _ _ _ _ Cs Check R);congruence. }
rewrite(proj1 cold_access_shape)in At.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(p & st & Step & R)];[discriminate Mark|].
inversion Step;subst.
- exfalso;eapply Avoid;[| |exact R];[exact C|eapply Yeh;[exact Closed|exact C|eassumption|exact TestFn]].
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as BodyEq;rewrite BodyEq in *.
match goal with E:evaluate(Yh guestFn_is_warm_address,?x)=(_,?z) |- _=>
pose proof(YaEU x z _ C E)as Data end.
lazymatch type of R with reached _ ?x _ _=>set(mid:=x)in * end.
assert(Mem:memory mid=memory copied)by exact(f_equal fst Data).
assert(Glob:globals mid=globals copied)by exact(f_equal snd Data).
assert(Cm:code mid=Yi)by exact(Ye5 _ _ _ _ C Step).
rewrite(proj2 cold_access_shape)in R.
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(p1 & s1 & SeqEdge & R1)];[discriminate Mark|].
inversion SeqEdge;subst.
2:{ exfalso;eapply Avoid;[exact(Ye5 _ _ _ _ Cm SeqEdge)|exact Later|exact R1]. }
destruct(Ya5 _ _ _ _ R1)as[(<- & _)|(p2 & s2 & Choice & R2)];[discriminate Mark|].
inversion Choice;subst;match type of R2 with reached(if ?b then _ else _)_ _ _=>destruct b end.
{ exfalso;exact(Avoid _ _ Cm Hot R2). }
destruct(Ya5 _ _ _ _ R2)as[(<- & _)|(p3 & s3 & Pay & R3)];[discriminate Mark|].
inversion Pay;subst.
{ exfalso;exact(Avoid _ _ Cm Cold R3). }
destruct(Ya5 _ _ _ _ R3)as[(_ & <-)|(p4 & s4 & Warm & R4)].
2:{ inversion Warm;subst;exfalso;eapply Avoid;[exact(Ye5 _ _ _ _(Ye5 _ _ _ _ Cm Pay)Warm)|eapply Yeh;[exact Closed|exact(Ye5 _ _ _ _ Cm Pay)|eassumption|exact WarmFn]|exact R4]. }
match goal with E:evaluate(Yaah 3000,_)=(None,?z) |- _=>
destruct(YcW mid z None _ _ E)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names)end.
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cm Fee L)as BodyEq2;rewrite BodyEq2 in Call.
assert(Evm:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame))by(now rewrite Glob).
destruct(YI8(set_locals l(dec_clock mid))done_ frame rv Evm Call)as(G & Word).
split;[change(globals(Yl s3)=globals copied);rewrite Fr;exact(eq_trans G Glob)|].
intros a A B;change(memory(Yl s3)a=memory copied a);rewrite Fr;exact(eq_trans(Word a A B)(f_equal(fun m=>m a)Mem)).
Qed.

Import QDL Qap QZ QY.
Import Parameters.
Definition YaAp {F}(s:state 64 F)frame msg:=
exists tab,Yj s frame 168=Word tab /\YzE s msg tab /\
w2n msg+176<=scratchStart /\w2n tab+88<=scratchStart.

Theorem Ya3c {F}(mid u en:state 64 F)q frame msg tab:
code mid=Yi ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame) ->YG frame ->
reached Yj8 mid q u ->Y9Z q=true ->Yl en=Yl u ->
YaAp mid frame msg ->Yj en frame 168=Word tab ->YzE en msg tab.
Proof.
intros C Ev(Lo & Hi & Al)At Mark Same(w & Handle & (Slot & Head) & Msg & Tab)Seen.
pose proof(proj2(YfGZ mid u q frame C Ev At Mark))as Keep.
assert(Dim:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(WordFrame:forall base off,w2n base+off+8<=dimword 64 ->
w2n base+off<>w2n frame+64 ->w2n base+off<>w2n frame+184 ->
Yj en base off=Yj mid base off).
{ intros base off Limit A B;unfold Yj;rewrite(f_equal(@memory _ _)Same:memory en=memory u);apply Keep;
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
rewrite(WordFrame frame 168 ltac:(lia)ltac:(lia)ltac:(lia)),Handle in Seen;injection Seen as <-.
split;[rewrite(WordFrame msg 152 ltac:(lia)ltac:(lia)ltac:(lia));exact Slot|
rewrite(WordFrame w 72 ltac:(lia)ltac:(lia)ltac:(lia));exact Head].
Qed.
End Qan1.

Module QKV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QY QZ.
Open Scope N_scope.

Import QD6 QaG Qar Qe0 Qa4 Qaq Qad QaA Qbm QbI Qae.
Import QaR Qbf QDL Qan1 Qbc.
Import Qap.
Definition YaqV {F}(s:state 64 F)frame msg:=
exists tab,Yj s frame 168=Word tab /\YzE s msg tab.
Theorem Ya15 {F}(gate mid:state 64 F)frame msg bs tx fence first key owns:
YZ gate bs tx msg fence first owns ->Yo gate key ->
YG frame ->YdA gate mid(w2n key)20 ->w2n key+24<=scratchStart ->
YaqV gate frame msg ->YaAp mid frame msg.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Ptr(Lo & Hi & Al)Keep Room(tab & Slot & (Field & Head)).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(Yj gate msg 152=Word(Yv item))in S.
rewrite Field in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L & Width & Wide & Live).
pose proof(Ycu _ _ _ _ _ _ Live L Wide(Yv item)88(or_introl(conj eq_refl eq_refl)))as Size.
assert(FrameEnd:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
exists(Yv item);unfold YzE,Yj in *;split.
- rewrite Keep;[exact Slot|right;rewrite Yq by lia;lia].
- split;[split|lia];rewrite Keep;try assumption;left;rewrite Yq by(pose proof(w2n_lt key);lia);lia.
Qed.
End QKV.

Module QcF4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbi Qbz.
Import Qdf Qbv QaZM Qd1 Qag Qao Qa8.
Import Qaz3.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Fixpoint site_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else match p with
|Dec _ _ _ b=>site_prefix_check b
|Seq a b=>site_prefix_check a &&site_prefix_check b &&(excludes_site mark allow b ||site_invariant_check leaf callee a)
|If _ a b=>site_prefix_check a &&site_prefix_check b
|While _ b=>site_prefix_check b &&ordinary_with_bytes b &&site_invariant_check leaf callee b
|DecCall _ _ f _ b=>allow f &&(excludes_site mark allow b ||callee p f) &&site_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->YdX root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YJ p f args ->YcC root start P p f args.
Hypothesis closed:forallb(YaE mark allow)(functions guestAst)=true.
Theorem YlcY p:site_prefix_check p=true ->forall s q t,code s=Yi ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[site_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(Ye5 _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaT mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Ye8p root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix & Ordinary) & Body).
destruct(YgL1 root start P e p same Ordinary
(Ye8p root start P same leaf callee leaves calls _ Body)st site fin Root Init At)
as(head & AtHead & Live & [(_ & ->)|(BodyAt & BodyLive & InBody)]).
+ exact Live.
+ assert(StartCode:code start=Yi)by(rewrite <-(YlG _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YN _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Effect) & Rest);inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaT mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QcF4.

Module Qars.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qav QeV QaV Qbr Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r Qaa QU Qam Qah ProtectedGlobal Qa2 Qbd.
Import Qbi QjZ QbD QEM Qbt QcZ QyY QfU QMt Qaau QzS QvF Q8m Qax QRT QaP Qbz QZ QaJ QY QkO QFs QaE.
Import Qaeq.
Definition YbW7(q:prog 64):=match q with
|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition Ygsq:=Dec(strlit "recipient")One Ybjt YeXP.
Example noncreation_read_exclusion:
forallb(YaE YbW7 YnV)(functions guestAst)=true /\
excludes_site YbW7 YnV Ygsq=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yb4Z {F}(en u:state 64 F)ev msg bs q f args:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Ysb en msg bs ->
reached YaF en q u ->YJ q f args ->YbW7 q=false.
Proof.
intros C Ev D Link(ptr & Low & High & Target & Dest)Visit Here.
rewrite dispatch_reads_message in Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & _)|(p & t & First & Tail)];[contradiction|].
inversion First;subst;pose proof(YeC en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _ |- _=>rewrite Read in E;injection E as <- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(Zero:forall w,eval s YKa=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal YX3(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb s _ 24 v V)as(m & Ptr & T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(Yj en msg 24=Word v)in T;rewrite Target in T;injection T as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0054.QMt.YgBL _ _ _ _ _ _ _ _ Zero Here Tail)as(R1 & _).
exact(YaT YbW7 YnV(proj1 noncreation_read_exclusion)
Ygsq s q u C(proj2 noncreation_read_exclusion)R1).
Qed.
End Qars.

Module QatY.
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
Import Qal7 QaFQ QsF Qy7 Qqv QfU Qaq6 Qao Qd1 Qbv QJ Qaf Qax QN5 QhN Qbe Qcv QbU Qb1 Qbw Qah Qce.
Open Scope N_scope.
Import QN QY QZ Qap QKV Qan1 QDL Qkj.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import QcF4 Qaeq Qars.
Definition Ycfx q:=YbW7 q ||YWz q.
Definition YhBH q f:=Yajs f ||Yps f ||Ycfx q.
Example allocation_prefix_check:
forallb(YaE YTg YnV)(functions guestAst)=true /\
site_prefix_check YTg YnV Yk6 YhBH YaF=true.
Proof. vm_compute;split;reflexivity. Qed.




Definition Y6Y(frame msg tab addr:word 64):=
addr=(frame+n2w 168)%w \/addr=(msg+n2w 152)%w \/addr=(tab+n2w 72)%w.
End QatY.

Module Qdrw.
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
Import QpM QatY QFs Qch QaU QaK5 Qac.
Lemma YhFq {F}(en:state 64 F)ev msg addr:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached YaX en p s ->YJ p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->memory t addr=memory s addr) ->
YaUX en addr depth_authorizations.
Proof.
intros M Ev Cells Value Below Apart Delegate initial final At Run.
set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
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
[exact Prior|lia].
* rewrite(Ysh _ _ _ _ _(w2n ev+192)Ms(Ydy s _ ev 192 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E);
[exact Prior|lia].
* pose proof(YaQ9 en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yj s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbE s t _ _ _ _(Ybc s _ msg(n2w 48)Local) (YeC s ev 72 w Active D W)E)as(_ & _ & Keep).
rewrite Keep;[exact Prior|exact Apart].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold YbT5 in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;
pose proof(YN _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs & _ & L & _).
+ unfold P in *;rewrite(Delegate p s args b ls rt r t Visit Here Enter E Flow);exact Prior.
+ assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(Ydf _(@YgZ F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.

Theorem YhFh {F}(en call:state 64 F)ev msg addr:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached YaX en p s ->YJ p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->memory t addr=memory s addr) ->
reached YaX en YaF call ->memory call addr=memory en addr.
Proof.
intros M Ev Cells Link Lo Apart Del At.
destruct dispatch_call_origin as(D & Parents).
destruct(Ygb _ _ _ D Parents YaX en call YaF(proj1 M)eq_refl eq_refl At dispatch_body_marked)
as(site & s & R & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YcOH in Name;apply bool_decide_spec in Name;subst f.
apply(YfQQ en addr YaX(YeBx en addr
(YhFq en ev msg addr M Ev Cells Link Lo Apart Del))en site s(proj1 M)(reached_root _ _)R).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity.
Qed.
End Qdrw.

Module QWB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qns QpM Qao Qce QbU Qb1 Qbq Qau Qfc QZ QY QdH Qcl QaM Qaa QJ Qaf QG QQ QN QT Qab Qft QU Qaj Qai Qbl Qa2.
Import Qag Qac QaQ QcgW QLG QiN QWv QJh QabH Qmc QkO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaE QfU QyY Qdrw QDL Qan1 QatY Qap.
Definition Yit ev msg tab a:=
Y6Y ev msg tab a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w.

Theorem Ydsy {F}(en call:state 64 F)ev msg bs tab:
mapped en ->YD en ev ->YdJ ev ->YG ev ->
Yj en ev 112=Word msg ->Ysb en msg bs ->
Yj en ev 168=Word tab ->YzE en msg tab ->
w2n msg+176<=w2n tab ->w2n tab+88<=scratchStart ->
(forall p s args b ls rt r t,reached YaX en p s ->YJ p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
forall a,Yit ev msg tab a ->memory t a=memory s a) ->
reached YaX en YaF call ->
Ysb call msg bs /\Yj call ev 168=Word tab /\YzE call msg tab.
Proof.
intros M Ev Cells(Lo & Hi & Al)Link(ptr & Low & High & Src & Dest)Handle(Slot & Head)Floor Bound Del To.
assert(Dim:w2n ev+280<=dimword 64)by exact(proj1 Cells).
assert(Frame:forall a,Yit ev msg tab a ->memory call a=memory en a).
{ intros a Member;refine(YhFh en call ev msg a M Ev Cells Link _ _ _ To).
- destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite Yq by lia;lia.
- intros E;apply(f_equal w2n)in E;destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite !Yq in E by lia;lia.
- intros p s args b ls rt r t At H Enter Run Flow;exact(Del p s args b ls rt r t At H Enter Run Flow a Member). }
unfold YzE,Ysb,Yj in *.
split;[exists ptr;split;[exact Low|split;[exact High|split]]|split;[|split]];
rewrite Frame by(unfold Yit,Y6Y;tauto);assumption.
Qed.
End QWB.

Module QavR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qav QeV QaV Qbr Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r Qaa QU Qam Qah ProtectedGlobal Qa2 Qbd.
Import Qbi QjZ QbD QEM Qbt QcZ QyY QfU QMt Qaau QzS QvF Q8m Qax QRT QaP Qbz QZ QaJ QY QkO QFs QaE.
Import Qaeq Qama Qard.
Import QFo Qy7 Qqv.
Lemma Yc4B q f args:
YWz q=true ->YJ q f args ->
Yyh f=true /\f<>strlit "memcpy" /\Y00 q f=true.
Proof.
intros Primary Here.
assert(Outer:Y00 q f=true).
{ unfold Y00;rewrite Primary;destruct(negb _),(bool_decide _);reflexivity. }
split;[|split;[|exact Outer]];clear Outer;
destruct q;cbn[YWz]in Primary;try discriminate;destruct Here as[<- <-];
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end;
apply andb_true_iff in Primary as[_ FQ];apply orb_true_iff in FQ as[FQ|FQ];apply bool_decide_spec in FQ;subst;
first[reflexivity|discriminate].
Qed.
End QavR.

Module QcF5.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbv QCx Qag QJ Qaf Qao QN QT.
Import Qdf Qh2.
Import QQ QG Qaa Qac Qab QNI.
Import QcF4 Qax.
Theorem YjB4 {F} root(start:state 64 F)(P:state 64 F->Prop)mark allowed leaf allow p:
mapped start ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->YdX root start P q) ->
(forall site f args,allow site f=true ->YJ site f args ->YcC root start P site f args) ->
forallb(YaE mark allowed)(functions guestAst)=true ->
site_prefix_check mark allowed leaf allow p=true ->forall st site fin,
reached root start p st ->P st ->reached p st site fin ->mark site=true ->P fin.
Proof.
intros M Move Leaves Calls Closed Check.
set(Live:=fun x:state 64 F=>exists u,mapped u /\P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Live x ->Live y).
{ intros x y G(u & Mu & Pu & Du & Bu & Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At(u & Mu & Pu & Du & Bu & Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:forall st site fin,code st=Yi ->reached root start p st ->Live st ->
reached p st site fin ->mark site=true ->Live fin).
{ refine(YlcY mark allowed leaf allow root start Live Same _ _ Closed p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YP _ _ _ _ E Mx)).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Leaves q Leaf x r t At(Get q x At Prior)E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Calls q f args Test Here x b ls rt r t At(Get q x At Prior)Enter E Flow). }
intros st site fin At Prior To Mark.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Get site fin(Yn _ _ _ _ _ _ At To)).
exact(Run st site fin(proj1 Ms)At(Pack st Ms(reached_byte_order _ _ _ _ At)Prior)To Mark).
Qed.
End QcF5.

Module QavS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q7n QMe Qm9 Qes Qfn QaR QhK QfG Qaq QfU Qy7 Qqv QRT QarL Qc5 Qd7 Qadw Qiu QbM QhJ Qa2 Qad Qbx Qa9 QHM QHN.
Import QsF QazH.
Import QFo QcF5 QcF4 QatY Qaeq Qars QaFQ.
Definition Yeaw q f:=
if Ycfx q then true else if Yps f then true else arithmetic_reader 8 f.
Example allocation_scan_checked:site_prefix_check YTg YnV Yk6 Yeaw YaF=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfp2 {F}(en gate:state 64 F)ev msg tab bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns:
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg in
let words:=fun s:state 64 F=>forall a,Y6Y ev msg tab a ->memory s a=memory en a in
mapped en ->YD en ev ->YG ev ->YdJ ev ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
owns fence(w2n first-w2n fence) ->scan en ->
(forall q f args,Ycfx q=true ->YJ q f args ->
YcC YaF en(fun s=>scan s /\ words s)q f args) ->
reached YaF en Yy6 gate ->scan gate /\words gate.
Proof.
intros scan words M Ev Rec Cells Msg Tab Region Seed Data AtGate.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
scan s /\words s ->scan t /\words t).
{ intros s t Ms Eq D B(Gr & Keep);split.
- exact(Yyt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ms(f_equal fst Eq)(f_equal snd Eq)D B Region Gr).
- intros a Member;rewrite(f_equal fst Eq:memory t=memory s);now apply Keep. }
refine(YjB4 YaF en(fun s=>scan s /\words s)YTg YnV
Yk6 Yeaw YaF M Same _ _(proj1 allocation_prefix_check)allocation_scan_checked
en Yy6 gate(reached_root _ _) (conj Seed(fun a _=>eq_refl))AtGate eq_refl).
- intros q Pure x o y At Prior Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
exact(Same x y Mx(Ydf no_reads YgZ q Pure x y o(proj1 Mx)Run)D B Prior).
- intros q f args Test Here;unfold Yeaw in Test.
destruct(Ycfx q)eqn:Query;[exact(Data q f args Query Here)|].
destruct(Yps f)eqn:Fee.
+ intros x p ls rt o y At(Gr & Keep)Enter Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Gr))as(hp & os & fs & warm & Ptr & Al & Max & _).
pose proof(YaUW x y _ _ _ _ _ _(proj1 Mx)Fee Enter Run)as G.
assert(Top:Yo y hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Cur:YD x ev)by(unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Ev).
assert(Outside:forall a,(forall i,List.In i[64;72;184;192] ->a<>(ev+n2w i)%w) ->memory y a=memory x a).
{ intros a Sep;exact(YgH p(set_locals ls(dec_clock x))a(proj1 Mx)
(YfXy x f args p ls rt ev a(proj1 Mx)Cur Cells Sep Fee Enter)
(_,_) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run). }
pose proof(proj1 Rec)as Lo;pose proof(proj1 Cells)as Hi;change(w2n hp<=scratchStart)in Max.
split.
* refine(Yad5 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia)ltac:(lia)ltac:(lia)Mx(proj1 Gr)(proj2 Gr)Region Ptr Top Al(conj(N.le_refl _)Max)
(fun k I=>G k(or_intror I))D B _).
intros a Fit _;apply Outside;intros i I E;apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];
rewrite Yq in E by lia;lia.
* intros a Member;rewrite Outside;[now apply Keep|].
intros i I E;apply(f_equal w2n)in E;destruct Member as[Eq|[Eq|Eq]];subst a;
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
+ intros x p ls rt o y At Prior(vs & Args & Look & Tick)Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x y Mx(YbP 8 f Test vs p ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)D B Prior).
Qed.
End QavS.

Module QKA.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qam QsF Qama QJ Qaf QwC QfT Q8m Qax QN QT QbC Qdp QaoK QfU Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qaeq QFo Qqv QaxU.
Definition Ygxs f:=YnV f &&negb(bool_decide(f=strlit "warm_address")).
Example warm_set_exclusion:forallb(YaE(YaCo warm_addresses)Ygxs)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YaqW {F}(x a:state 64 F)f args body ls rt:
code x=Yi ->Yyh f=true ->QJ.entry_call x f args body ls rt ->
reached body(set_locals ls(dec_clock x))(YkU warm_addresses)a ->f=strlit "warm_address".
Proof.
intros C W En At;destruct(decide(f=strlit "warm_address"))as[E|N];[exact E|].
assert(Out:Ygxs f=true).
{ unfold Yyh in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
pose proof(Yeh _ _ warm_set_exclusion _ _ _ _ _ _ C En Out)as Safe.
pose proof(YaT _ _ warm_set_exclusion body(set_locals ls(dec_clock x))_ _ C Safe At)as Bad;discriminate Bad.
Qed.

Lemma Ya3b q f args:
Y9Z q=true ->YJ q f args ->f=strlit "warm_address" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[Y9Z];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Lemma Ya3D q f args:
YbFo q=true ->YJ q f args ->f=strlit "ext_code_of" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[YbFo];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Theorem YfGS {F}(mid u a:state 64 F)q f args p ls rt key top owns tab:
code mid=Yi ->aligned 3 key ->w2n key+24<=w2n top ->Ya mid(strlit "daddr")key ->
reached Yj8 mid q u ->Yyh f=true ->YNV q f=true ->
YJ q f args ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(YkU tab)a ->
(tab=Ysz \/tab=block_reads) ->Ya a(strlit "addr")key /\Yb5 20(Yag owns key top)key.
Proof.
intros C Al Size Word At W Mark Here En Inside Read.
unfold YNV in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Delegated|Warm].
- destruct(Ya3D q f args Delegated Here)as[-> ->].
exact(YioF mid u a q p ls rt tab key top owns C Word Al Size At Delegated En Inside Read).
- destruct(Ya3b q f args Warm Here)as[-> ->].
pose proof(YN _ _ C _ _ At)as Cu.
pose proof(Yeh _ _ read_helpers_closed _ _ _ _ _ _ Cu En eq_refl)as Safe.
pose proof(YaT _ _ read_helpers_closed p(set_locals ls(dec_clock u))_ _ Cu Safe Inside)as Bad.
destruct Read as[->| ->];discriminate Bad.
Qed.

Lemma YaPP q f args:
Yyh f=true ->Y00 q f=true ->YJ q f args ->f<>strlit "warm_address".
Proof.
intros W Test H ->.
unfold Y00 in Test;rewrite W in Test.
change((YWz q ||Yb6q q)=true)in Test.
apply orb_true_iff in Test as[T|T].
- destruct q;cbn[YWz]in T;try discriminate T.
destruct H as[-> _];repeat match type of T with context[match ?v with _=>_ end]=>destruct v;try discriminate T end.
apply andb_true_iff in T as[_ Bad];discriminate Bad.
- destruct q;cbn[Yb6q]in T;try discriminate T;destruct H as[-> _];discriminate T.
Qed.
End QKA.

Module Qdrx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.
Import QatY Qap Qae.
Lemma YfhX {F}(s:state 64 F)bs tx msg fence first owns frame tab:
YZ s bs tx msg fence first owns ->Yj s msg 152=Word tab ->
YG frame ->w2n msg<=w2n tab ->
exists hp,Yo s hp /\w2n hp<=w2n Yy /\forall a,Y6Y frame msg tab a ->
(a=(frame+n2w 168)%w /\w2n a=w2n frame+168 /\scratchStart<=w2n a) \/
(w2n msg<=w2n a /\w2n a+8<=w2n hp).
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot(Lo & Hi & Al)Floor.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & Stride);change(Yj s msg 152=Word(Yv item))in S.
rewrite Slot in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L & Width & Wide & Live).
pose proof(Ycu _ _ _ _ _ _ Live L Wide(Yv item)88(or_introl(conj eq_refl eq_refl)))as Size.
exists hp;split;[exact H|split;[exact Max|]].
intros a[E|[E|E]];subst a.
- left;split;[reflexivity|];rewrite Yq by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qdrx.

Module QabN.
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
Import Qxf QbK Qau Qei Qgh Qe4 Qbw Qab QQ Qaj Qaf QJ Qao QG Qaa Qac QeK QN QT.

Open Scope N_scope.
Local Opaque evaluate.

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=
Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example empty_decl:
FLOOKUP Yi(strlit "acct_empty")=
Some([],(Yh guestFn_acct_empty,One)).
Proof. vm_compute;reflexivity. Qed.

Local Definition YdPg f:=
bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "acct_empty").

Local Example read_account_checked:
checked_frame_control(fun _=>false)YdPg(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ycpw input ctxt initial k s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)(Yh guestFn_acct_empty)s ->
scratchStart<=w2n a ->
evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Decls Visit Above Run.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Make & Rest & Tail & Frame & Tick).
lazymatch type of Args with extra.OPT_MMAP _ ?es = _=>set(operands:=es)in * end.
assert(Here:YJ(Yh guestFn_acct_empty)(strlit "acct_new")operands)
by(split;reflexivity).
assert(Entry:QJ.entry_call s(strlit "acct_new")operands body ls rt).
{ exists vs;split;[exact Args|split;[exact Lookup|eapply YaoT;exact Run]]. }
assert(Root:Yhq start(strlit "empty_trie_root")).
{ change(Yhq initial(strlit "empty_trie_root")).
eapply(YZA _ guestAst _ initial false);[discriminate|exact Decls|vm_compute;reflexivity]. }
pose proof(YbBB start s _ _ body ls rt a Map
(Qau.Yad _ _ _ Decls)Root Visit Here Entry Above)as Writes.
pose proof(YgH body(set_locals ls(dec_clock s))a Code Writes
(body,set_locals ls(dec_clock s))(reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Code Entry)_ _ Make)as Keep.
change(memory(Yl t)a=memory s a).
rewrite Frame,(Yjk _ _ _ _ Tail);exact Keep.
Qed.

Definition YgWW {F} root(start:state 64 F)a:Prop:=
forall s t value,
reached root start(Yh guestFn_get_account_optional)s ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.




Theorem Yga5 input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start root scope ->
YgWW root scope a ->
reached root scope(Yh guestFn_get_account)s ->
scratchStart<=w2n a ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Decls start Root Optional Visit Above Run.
assert(Code:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls). }
pose proof(YN QG.entry_call start Code _ _ Root)as ScopeCode.
set(P:=fun u:state 64 HostMemory.HostMemory=>memory u a=memory s a).
assert(Calls:YwI root scope P YdPg).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold YdPg in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f.
- unfold lookup_code in Lookup;rewrite optional_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold P in *;change(memory v a=memory s a).
rewrite(Optional u v value At Eval);exact Before.
- unfold lookup_code in Lookup;rewrite empty_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold P in *;change(memory v a=memory s a).
rewrite(Ycpw input ctxt initial k u v value a Decls(Yn _ _ _ _ _ _ Root At)Above Eval);
exact Before. }
exact(YKw root scope P ScopeCode(fun _=>false)YdPg
Calls ltac:(intros p No;discriminate No)_ read_account_checked s t _ Visit Run Logic.I eq_refl).
Qed.
End QabN.

Module Qdry.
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
Import QvL Qcp Qah QajP Qtg Qau Qaj QaL Qavr Qs1 QQ QN5 Qcs Qai QaLa Qaf QfO Qao QJ Qaa QN Qad QaV Qau7 QG Qam QfN QaI9 QaMh Qae QfW.

Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Import QT QatY Qdrx QaR Qap QZ QY Qvc QabN Qdl QV8 Qan.

Theorem YkgT input ctxt s0 k en last rv nib frame msg tab bs tx fence first owns sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
YZ en bs tx msg fence first owns ->Yj en msg 152=Word tab ->
YG frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n frame+168 ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n msg ->w2n YF<=w2n msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,Y6Y frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At Gr Slot Rec Order Room Sp Cap Nib NBound Sponge U P Run Time a Member.
destruct(YfhX en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
destruct(Bounds a Member)as[(_ & Off & High)|(Lo & End)].
- exact(YadZ input ctxt s0 k en last rv nib a hp sp lower D At High H Max Sp ltac:(lia)U P Time Nib ltac:(lia)Run).
- refine(YjH en last a rv(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)_ Run).
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib ltac:(lia)ltac:(lia)U P Run Time).
Qed.

Theorem YkgR input ctxt s0 k en last rv frame msg tab bs tx fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_acct_empty)en ->
mapped en ->YZ en bs tx msg fence first owns ->Yj en msg 152=Word tab ->
YG frame ->w2n msg<=w2n tab ->
evaluate(Yh guestFn_acct_empty,en)=(Some(panSem.Return rv),last) ->
forall a,Y6Y frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At M Gr Slot Rec Order Run a Member.
destruct(YfhX en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
destruct(Bounds a Member)as[(_ & _ & High)|(Lo & End)].
- exact(Ycpw input ctxt s0 k en last rv a D At High Run).
- exact(YXs en last hp rv M H Max Run a ltac:(lia)).
Qed.

Theorem YkgS {F}(en last:state 64 F)rv buf frame msg tab bs tx fence first owns:
code en=Yi ->YZ en bs tx msg fence first owns ->Yj en msg 152=Word tab ->
YG frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n msg ->
evaluate(Yh guestFn_sk_make,en)=(Some(panSem.Return rv),last) ->
forall a,Y6Y frame msg tab a ->memory last a=memory en a.
Proof.
intros C Gr Slot Rec Order Room Buf Before Run a Member.
destruct(YfhX en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
apply(proj2(Yjn en last buf rv C Buf ltac:(pose proof(w2n_lt msg);lia)Run));right.
destruct(Bounds a Member)as[(_ & _ & High)|(Lo & End)];lia.
Qed.
End Qdry.

Module QcYv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.
Definition warm_peer_frame {F}(s t:state 64 F)msg:=forall h ws,
List.Forall2(YaP s msg)message_access_rows ws ->
(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->
YA b len a ->memory t a=memory s a.

Theorem YlKq {F}(s t:state 64 F)bs tx msg fence first owns tab:
YZ s bs tx msg fence first owns ->
Yj s msg 152=Word tab ->
(forall a,YA fence(w2n first-w2n fence)a ->memory t a=memory s a) ->
warm_peer_frame s t msg ->
Yj t msg 152=Yj s msg 152 /\Yj t tab 72=Yj s tab 72.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Words Peers.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & Stride);change(Yj s msg 152=Word(Yv item))in S.
rewrite Slot in S;injection S as ->.
assert(Ready:forall r,List.In r(item::rest) ->Ybb s hp r).
{ intros r InR;exact(proj1(proj1 Gr r(in_or_app(os++fs) (item::rest)r(or_intror InR)))). }
destruct(Ready item(or_introl eq_refl))as(L & Width & Wide & Live).
pose proof(Ycu _ _ _ _ _ _ Live L Wide(Yv item)88(or_introl(conj eq_refl eq_refl)))as Size.
unfold Yj;split.
- apply Words;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- refine(Peers hp(item::rest)Warm Ready item(or_introl eq_refl) (Yv item)88 _(or_introl(conj eq_refl eq_refl))_).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import QxQ Qap Qae.
Theorem Yhvj {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
YZ s bs tx msg fence first owns ->
((List.In spec(block_rows++[YaC]) /\Yj s bs(record_offset spec)=Word dst) \/
(List.In spec tx_rows /\Yj s tx(record_offset spec)=Word dst)) ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Choice M D K V Run a Hi.
assert(Bound:exists r,List.In r((os++fs)++ws) /\Yv r=dst).
{ destruct Choice as[(InS & Slot)|(InS & Slot)].
- destruct(Ybg s bs _ _ spec Block InS)as(pre & r & post & -> & ((_ & S) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;now left|rewrite Slot in S;congruence].
- destruct(Ybg s tx _ _ spec Tx InS)as(pre & r & post & -> & ((_ & S) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;apply in_or_app;right;now left|rewrite Slot in S;congruence]. }
destruct Bound as(r & InR & <-).
exact(YJ9 s t hp r key value ret(proj1(proj1 Gr r InR))H Max M D K V Run a Hi).
Qed.
End QcYv.

Module Qdrz.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QbT QcYv QWm QON QatY Qap.
Import Parameters.
Theorem Yd7S {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)owns frame tab spec dst key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YG frame ->Yj s msg 152=Word tab ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
((List.In spec(block_rows++[YaC]) /\Yj s bs(record_offset spec)=Word dst /\Yaqg s tx spec owns key) \/
(List.In spec tx_rows /\Yj s tx(record_offset spec)=Word dst /\List.In(record_offset spec)[8;24;40;56] /\
w2n key+record_key_size spec<=dimword 64 /\
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x))) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
forall a,Y6Y frame msg tab a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M Rec Tab Scan Choice D K V Run a Member.
destruct(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)as(Runtime & Cat).
destruct Member as[->|Low].
- refine(Yhvj s t bs tx msg fence first owns spec dst key value ret Runtime _ M D K V Run _ _).
+ tauto.
+ destruct Rec as(Lo & Hi & _);change(w2n Yy)with scratchStart;
rewrite Yq by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Frame:(forall x,YA fence(w2n first-w2n fence)x ->memory t x=memory s x) /\warm_peer_frame s t msg).
{ destruct Choice as[(Bin & BSlot & Query)|(Tin & TSlot & Mark & Fit & Query)].
- destruct(Ydko s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Bin BSlot Query D K V Run)as(_ & Words).
split;[exact(fun x=>Words fence _ x Fence)|exact(YcgF s t bs tx msg fence first owns spec dst key value ret Runtime Bin BSlot M D K V Run)].
- destruct(YhOa s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Tin Mark TSlot Fit Query D K V Run)as(_ & Words & Peers).
exact(conj(fun x=>Words fence _ x Fence)Peers). }
destruct(YlKq s t bs tx msg fence first owns tab Runtime Tab(proj1 Frame)(proj2 Frame))as(MsgWord & TabWord).
destruct Low as[->| ->];assumption.
Qed.
End Qdrz.

Module QdrA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Import Qdp Qard QarN QcYv Qdrz QatY Qap.
Theorem Yh5E {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
(forall b len,Yag base packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start(YkU transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ynp transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
YG frame ->Yj call msg 152=Word tab ->forall a,Y6Y frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0 & Bs0 & Sk)En Eval Flow(Gr & Ix)Rec Handle.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YE bs).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YA0 x transaction_code body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(Yd7S call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab row dst key(n2w 1)v BsO TxO FenceO Mx Rec Handle Gr _ Dst Key Val Eval).
right;split;[exact Tin|split;[exact Slot|split;[cbn;tauto|split;[change(w2n key+52<=dimword 64);lia|]]]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.

Theorem YhxU {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
(forall b len,Yag base packet stop b len ->owns b len) ->mapped x ->(field=Ysz \/field=block_reads) ->(exists key,Ya x(strlit "addr")key /\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->
YG frame ->Yj call msg 152=Word tab ->forall a,Y6Y frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key & Named & Query)En Eval Flow(Gr & Ix)Rec Handle.
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YA0 x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(Ya x(strlit "addr")actual)in Actual;
unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(Yd7S call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab(Build_record_table 8 20 24 32)dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
right;split;[left;reflexivity|split;[exact Slot|split;[left;reflexivity|exact Query]]].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(Yd7S call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab YaC dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
left;split;[apply in_or_app;right;now left|exact(conj Slot(or_introl Query))].
Qed.
End QdrA.

Module Qawc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN QfT QwC Q9P QdZ Qan Qht Qcp QCM Qaz QaE Qawr Qast QP6 QFo QiN Qam QfU Qqv Qy7 QHM QHN.
Import QavR QavS QatY Qal7 QN5 Qbv QKV Qan1 QarO Qars QKA QsF Qama QbC.
Import Qd7 Qbn Qbr Qcs Qb4 Qap Qdry QdrA Qafw Q7V QQP QcT Qtl Qdp QEM.

Theorem YeTb input ctxt s0 k x z lower site fn argv body ls rt r frame tab bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first key:
let start:=set_clock k s0 in let en:=set_locals ls(dec_clock x)in
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag(fun b len=>base b len \/(b=bo /\len=Yc5 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->
reached QG.entry_call start body en ->mapped x ->YWz site=true ->YJ site fn argv ->
QJ.entry_call x fn argv body ls rt ->Ya en(strlit "addr")key ->sourceBase<=w2n key ->w2n key+20<=w2n bs ->
YG frame ->Yj en msg 152=Word tab ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n(YE bs)+52<=w2n bo ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall q u,reached body en q u ->installed_key_address u) ->
(forall u,reached body en after_block_read u ->exists nib,FLOOKUP(globals u)YaD=Some(ValWord nib) /\w2n nib+64<=w2n pl) ->
(forall u o t,reached body en after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaU o ->lower<=clock t ->
exists sp,FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168) ->
evaluate(body,en)=(r,z) ->Yaf r ->lower<=clock z ->scan en ->
forall a,Y6Y frame msg tab a ->memory z a=memory en a.
Proof.
intros start en base owns scan D M Global Mx Primary Here Enter Key Low High Rec Slot Order Room
Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo KeyBo KeyArr ArrTx U P KeyAt NibAt SpAt Eval Flow Cut Init.
pose proof(Yc4B site fn argv Primary Here)as(Writer & NC & _).
assert(Names:fn=strlit "is_account_alive" \/fn=strlit "ext_code_of").
{ destruct site;cbn[YWz]in Primary;try discriminate;destruct Here as[<- <-].
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end.
apply andb_true_iff in Primary as[_ Pass];apply orb_true_iff in Pass as[Eq|Eq];apply bool_decide_spec in Eq;auto. }
assert(Non:account_leaf fn=false)by(destruct Names as[->| ->];reflexivity).
assert(NB:fn<>strlit "compute_jumpdests")by(destruct Names as[->| ->];discriminate).
assert(Reg:owns fence(w2n first-w2n fence))by(left;left;right;auto).
assert(Sub:forall b len,Yag base packet stop b len ->owns b len)by(intros b len[I|I];[left;now left|now right]).
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,Y6Y frame msg tab a ->memory u a=memory en a).
assert(HSlot:forall u,W u ->Yj u msg 152=Word tab).
{ intros u Keep;unfold Yj;rewrite Keep;[exact Slot|right;now left]. }
assert(Move:forall u t,mapped u ->Yx t=Yx u ->memaddrs t=memaddrs u ->be t=be u ->
scan u /\W u ->scan t /\W t).
{ intros u t Mu E Dom B(Gr & Old);split.
- exact(Yyt u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)Dom B Reg Gr).
- intros a Member;rewrite(f_equal fst E:memory t=memory u);exact(Old a Member). }
assert(Tree:scan z /\W z).
{ refine(YaMU x z fn argv body ls rt r(fun s=>scan s /\W s)lower YuB account_leaf 5
Mx Move _ _ Non(YaL3 fn Writer NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros q u o t Mark At Run Out Time(Gr & Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
apply orb_true_iff in Mark as[Witness|SetterMark].
+ apply Y2B in Witness;subst q.
destruct(NibAt u At)as(nib & Nw & Below).
destruct(SpAt u o t At Run Out Time)as(sp & SPtr & Cap).
pose proof(Yn _ _ _ _ _ _ Global At)as All.
split;[exact(proj1(YeNs input ctxt s0 k u t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o D All Nw Below Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo U P Run Out Time Gr))|].
destruct(Y4L u t o(proj1 Mu)Run Out)as[v ->].
intros a InA;rewrite(YkgT input ctxt s0 k u t v nib frame msg tab bs tx fence first owns sp lower D All(proj1(proj1 Gr)) (HSlot u Old)Rec Order Room SPtr Cap Nw ltac:(lia)ltac:(lia)U P Run Time a InA);exact(Old a InA).
+ destruct(YacD q SetterMark)as[field ->].
destruct(YTh field u t o(proj1 Mu)Run Out)as(pc & l & sh & v & fin & En & SetRun & ->).
set(sub:=set_locals l(dec_clock u))in *.
destruct(Move u sub Mu eq_refl eq_refl eq_refl(conj Gr Old))as(SG & WO).
assert(Post:scan fin /\W fin).
{ assert(Keep: (scan fin /\forall a,YiS pl bo a ->memory fin a=memory sub a) /\
(forall a,Y6Y frame msg tab a ->memory fin a=memory sub a)).
{ destruct(decide(field=transaction_code))as[->|Other].
- pose proof(Yn _ _ _ _ _ _ Global At)as All;pose proof(KeyAt _ _ At)as Addr.
split;[exact(YeNc start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M All Addr En SetRun I SG)|].
exact(Yh5E start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub M All Addr En SetRun I SG Rec(HSlot sub WO)).
- assert(Cases:field=QfT.Ysz \/field=block_reads).
{ destruct field;try tauto;exfalso;pose proof(YaqW x u fn argv body ls rt(proj1 Mx)Writer Enter At);destruct Names as[->| ->];congruence. }
destruct(Yc4y site fn argv Primary Here)as(Read & Args).
destruct(YgMC fn Read)as(p0 & sh0 & Look & Check).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Look Found)as ->.
assert(Local:Ya u(strlit "addr")key).
{ apply(YbwV p0 en key(proj1 Mx)Check Key _ u At);destruct Cases as[->| ->];reflexivity. }
assert(Lo:88<=w2n key)by(unfold sourceBase in Low;lia).
split;[exact(YeNb u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Cases(ex_intro _ key(conj Local(conj Lo High)))En SetRun I SG)|].
refine(YhxU u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub Mu Cases _ En SetRun I SG Rec(HSlot sub WO)).
exists key;split;[exact Local|apply(YdFk bs key owns);try assumption].
left;left;left;left;unfold Ybp;right;right;right;right;right;auto. }
split;[exact(proj1(proj1 Keep))|intros a InA;exact(eq_trans(proj2 Keep a InA)(WO a InA))]. }
exact(Move fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl Post).
- intros q g xs u pc l sh o t Leaf At H En sub Run Out Time(Gr & Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
pose proof(YbQ body en q u g xs pc l sh At H En)as Into;fold sub in Into.
unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq);apply bool_decide_spec in Eq;subst g0.
cbn[List.map List.In]in Member;destruct Member as[<-|[<-|[]]].
+ pose proof(KeyAt _ _ At)as Addr.
split;[exact(proj1(YeNp u t xs pc l sh o bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Addr PlBs KeyBo KeyArr ArrTx En Run Out Gr))|].
destruct(YcG u t(strlit "sk_make")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->;destruct Addr as(bs0 & Bs0 & Sk).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
intros a InA;rewrite(YkgS sub t v(YE bs)frame msg tab bs tx fence first owns(proj1 Mu)(proj1(proj1 Gr))(HSlot sub Old)Rec Order Room Sk ltac:(lia)Run a InA);exact(Old a InA).
+ split;[exact(proj1(YfTb u t xs pc l sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mu En Run Out Gr Reg Pl Bo))|].
destruct(YcG u t(strlit "acct_empty")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
intros a InA;rewrite(YkgR input ctxt s0 k sub t v frame msg tab bs tx fence first owns D
(Yn _ _ _ _ _ _ Global Into)Mu(proj1(proj1 Gr))(HSlot sub Old)Rec Order Run a InA);exact(Old a InA). }
exact(proj2 Tree).
Qed.
End Qawc.

Module QN6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN QfT QwC Q9P QdZ Qan Qht Qcp QCM Qaz QQP QaE Qawr Qast QP6 QFo QiN Qam QfU Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 Qbv QKV Qan1 QarO Qars QKA QsF Qama QbC.
Import Qap QLQ QDi Q3u QSP QrW QbI Qiu Qjn Qbr QcZ.




Lemma Y4X(frame msg tab written pl bo a:word 64):
YG frame ->w2n msg+176<=w2n written ->w2n tab+88<=w2n written ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
YiS pl bo a \/Yit frame msg tab a ->
w2n a+8<=w2n written \/w2n Yy<=w2n a.
Proof.
intros(Lo & Hi & Al)Msg Tab Pl Bo WordAt;pose proof(w2n_lt written)as Wd;change(w2n Yy)with scratchStart.
destruct WordAt as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early as[<-|[<-|[<-|[<-|[]]]]];left;rewrite Yq by lia;lia.
- destruct Inside;left;lia.
- subst a;right;rewrite Yq by(pose proof(w2n_lt frame);unfold scratchEnd,scratchStart in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
Qed.
End QN6.

Module Qaio.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import Qasx QIq Qfn QaiC.
Definition Y3R {F}(s:state 64 F)hp(X:word 64->N->Prop):=
forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b len,YV ix b len ->X b len.
Theorem Yb8E {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):
mapped s ->Ywj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
YbA s msg ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
Yje s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b n,YV ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YA b n a ->memory t a=memory s a) ->
Ywj t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\YbA t msg /\
Yje t bs tx msg owns X /\Y3R t top X.
Proof.
intros M Scan IxSep H Stop Al Span Cover IxCover G Dom Byte Keep.
split;[exact(Ycyu s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Scan H Stop Al Span Cover IxCover G Dom Byte Keep)|].
destruct Scan as(Tables & h & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Rest).
unfold Yo in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Bound & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,YhQ bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & k & Owned & Inside);exact(Keep b k a Owned Inside). }
assert(NewName:FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv index)))by(rewrite G by(cbn;tauto);exact Name).
assert(NewReady:Yay t top index).
{ destruct Ready as(L & W & S0 & Ct);split;[exact L|split;[exact W|split;[exact S0|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Ct(proj1 Span)W eq_refl Dom Byte).
intros b k a Seg C;exact(Keep b k a(IxCover index Name(conj L(conj W(conj S0 Ct)))b k Seg)C). }
assert(NewIndex:Y3R t top X).
{ intros ix Ni Ri;rewrite NewName in Ni;injection Ni as Addr.
pose proof(Ya6 t top top index ix(YaO _ _ _ NewReady)
(YaO _ _ _ Ri)Addr)as ->;exact(IxCover ix Name Ready). }
split;[|split;[|exact NewIndex]].
2:{ apply(Yb24 s t bs tx msg fence first hp top owns X Tables H(proj1 Span)Dom Byte Cover).
intros os1 fs1 ws1 B0 T0 W0 G0 a C;destruct(Cover hp os1 fs1 ws1 H B0 T0 W0 G0 a C)as(b & k & Owned & Inside);exact(Keep b k a Owned Inside). }
refine(Yb02 s t msg hp top index ws0 IxSep H ltac:(lia) (proj1 Span)
Name(G(Yae false)ltac:(cbn;tauto))Ready Warm _ Dom Byte _ _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros a C;apply Read;right;right;left;exact C.
- intros b k a Seg C;exact(Keep b k a(IxCover index Name Ready b k Seg)C).
- intros r I b k a Seg C;apply Read;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact I|auto].
Qed.
End Qaio.

Module Qalv.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import QIq Qfn QaiC.
Import Qaio Qzv QDi Qiu Qasx Qe0 Q3u Q3N.
Definition YbCP(written base:word 64)(len:N):=
88<=w2n base /\24<=len /\w2n base+len<=w2n written.

Lemma Yjyv {F}(s:state 64 F)bs tx msg fence first written owns:
YZ s bs tx msg fence first owns ->Yo s written ->88<=w2n bs ->
Yje s bs tx msg owns(YbCP written).
Proof.
intros(h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Rest)H Bs.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
intros hp os fs ws Ptr B T W Gr a Cell.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]].
- exists bs,80;split;[unfold YbCP;lia|exact C].
- exists tx,72;split;[unfold YbCP;lia|exact C].
- exists msg,176;split;[unfold YbCP;lia|exact C].
- destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Live).
exists b,len;split;[exact(Ycu s written _ _ _ _ Live Base Stride b len Seg)|exact C].
Qed.

Lemma YhFk {F}(s:state 64 F)written second:
Yh0 s written second ->
exists hp a b,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
YdC s hp(YbCP written)[auth_row written a;auth_row second b].
Proof.
intros(hp & a & b & H & A & Cap & Rows & Peers);exists hp,a,b;split;[exact H|split;[exact A|split;[exact Cap|]]].
split;[|exact Peers];intros row I;destruct(Rows row I)as(Ready & Sep);split;[exact Ready|].
intros base len ptr k(Low & Size & End)Seg.
pose proof(Sep Yl3(w2n written-w2n Yl3)ptr k(conj eq_refl eq_refl)Seg)as Apart.
unfold YS in *;change(w2n Yl3)with 88 in Apart;lia.
Qed.

Theorem YaTl {F}(s head:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first written top owns:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->88<=w2n bs ->Yo s written ->YSS s head written ->
Yo head top ->aligned 3 top ->w2n top<=w2n Yy ->
let X:=YbCP written in
Ywj head bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
YbA head msg /\Yje head bs tx msg owns X /\Y3R head top X.
Proof.
intros M Scan Sep Bs H(Names & Dom & Byte & (old & new & Old & New & Span) & Frame)Top Al Cap X.
unfold Yo in Old,New,H,Top;rewrite H in Old;injection Old as <-;rewrite Top in New;injection New as <-.
pose proof(Yjyv s bs tx msg fence first written owns(proj1 Scan)H Bs)as Cover.
assert(Keep:forall b len a,X b len ->YA b len a ->memory head a=memory s a).
{ intros b k a(_ & _ & Bound)In;apply Frame;left;unfold YA in In;lia. }
assert(IndexCover:forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s written ix ->forall b k,YV ix b k -> X b k).
{ intros ix Name(Base & Width & Stride & Live)b k Seg.
exact(YgU s written _ _ _ _ Live Base Stride b k Seg). }
exact(Yb8E s head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first written top owns X M
(Yicn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X written Scan H
(fun p r z D=>YmL s written dir p r z D))Sep H Top Al(conj Span Cap)Cover IndexCover Names Dom Byte Keep).
Qed.
End Qalv.

Module QKu.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import Qix QIq Qfn QaiC.

Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG Qah ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD QJ Qa4 Qat Qar Qaio.
Import panLang.
Local Opaque evaluate Yi guestAst.

Definition Yk9l:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Example setter_scan_names_checked:forallb(fun k=>call_global_check k(preserves_key k 8)(Yh guestFn_htab_set))Yk9l=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfr2 {F}(s t:state 64 F)hp tab ar key rv:
Yay s hp(auth_row tab ar) ->Yo s hp ->w2n hp<=w2n Yy ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros(_ & Width & _ & Ct)H Cap M T K V Body a High.
change(Y2r s hp tab 20 24 ar)in Ct.
destruct Ct as(Min & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Range & Count)]).
- apply(Ya3V s t tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (YcT ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y1C;lia.
- pose proof Ready as(((Ranges & _) & _) & _);destruct Ranges as(Lo & Mid & Hi).
exact(YbMB s t tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))key rv Ready(proj1 Range)(proj2 Range)
ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Cap M T V K Width Body a High).
Qed.

Section Insert.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64)
(owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Definition YkI(s:state 64 F)(extra:word 64->N->Prop):=
exists hp a b(X:word 64->N->Prop),Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
YdC s hp(fun b len=>X b len \/extra b len)[auth_row written a;auth_row second b] /\
(forall base len,X base len ->88<=w2n base /\24<=len /\w2n base+len<=w2n hp) /\
X Yl3(w2n written-w2n Yl3) /\
Yje s bs tx msg owns X /\
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b k,YV ix b k ->X b k).
Definition Yebt(s:state 64 F)key:=YkI s(fun b len=>b=key /\ len=24).
Lemma Ydit(s:state 64 F)extra:
YkI s extra ->YkI s(fun _ _=>False).
Proof.
intros(hp & a & b & X & H & A & Cap & Group & Rest);exists hp,a,b,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R & Sep);split;[exact R|].
intros p k c m[O|[]]S;exact(Sep p k c m(or_introl O)S).
Qed.
Lemma YaTm(s:state 64 F)top:
sourceBase<=w2n written ->Yh0 s written second ->Yo s top ->
let X:=YbCP written in
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yje s bs tx msg owns X ->Y3R s top X ->
YkI s(fun _ _=>False).
Proof.
intros Low Pair H X Dir Lookup Index.
destruct(YhFk s written second Pair)as(hp & a & b & Ptr & A & Cap & Group & Peers).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exists top,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|]]].
split.
- split;[|exact Peers];intros row I;destruct(Group row I)as(R & Apart);split;[exact R|].
intros q k p m[O|[]]S;exact(Apart q k p m O S).
- pose proof(YvM s written second top Pair H)as Floor.
split;[intros q k(L & Size & End);split;[exact L|split;[exact Size|lia]]|].
assert(P:X Yl3(w2n written-w2n Yl3))by(unfold X,YbCP;change(w2n Yl3)with 88;unfold sourceBase in Low;lia).
exact(conj P(conj Lookup(conj Dir Index))).
Qed.

Lemma YRB(s z:state 64 F)hp top extra:
YkI s extra ->YbA s msg ->mapped s ->
Yo s hp ->Yo z top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
YaFv s z ->memaddrs z=memaddrs s ->be z=be s ->
(forall c,w2n c+8<=w2n hp ->memory z c=memory s c) ->YkI z extra.
Proof.
intros(h & a & b & X & H & A & Cap & Gr & Bound & Prefix & Cover & Dir & Index)Sep M Ptr Top Al Span Names Dom Byte Mem.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Keep:forall p k c,X p k ->YA p k c ->memory z c=memory s c)by(intros p k c O C;apply Mem;destruct(Bound p k O)as(_ & _ & End);unfold YA in C;lia).
destruct(Yb8E s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dir Sep Ptr Top Al Span Cover Index Names Dom Byte Keep)as(Dz & _ & Cz & Iz).
exists top,a,b,X;split;[exact Top|split;[exact Al|split;[exact(proj2 Span)|]]].
split.
- refine(Ycoa s z hp top _ _ Gr(proj1 Span)Dom Byte _);intros c Fit _;exact(Mem c Fit).
- split;[intros p k O;destruct(Bound p k O)as(L & Size & End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj Cz(conj Dz Iz))).
Qed.



Definition YhFp(s:state 64 F)key:=
forall hp row,Yo s hp ->Yay s hp row ->
(Yv row=written \/Yv row=second) ->forall b len,YV row b len ->YS key 24 b len.
Lemma Yebq(s:state 64 F)key:
YkI s(fun _ _=>False) ->YhFp s key ->Yebt s key.
Proof.
intros(hp & a & b & X & H & A & Cap & Group & Rest)Query.
exists hp,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R & Sep);split;[exact R|].
intros p k c m[O|(-> & ->)]S;[exact(Sep p k c m(or_introl O)S)|].
apply(Query hp row H R);[destruct I as[<-|[<-|[]]];cbn;auto|exact S].
Qed.


End Insert.
End QKu.

Module Qagl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.
Section loop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:state 64 F):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Definition scan(u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg.
Definition authorization_invariant u:=layout u /\scan u /\Yh0 u written second /\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma authorization_same_data s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B(Layout & Gr & Pair & Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0 & a0 & b0 & Ptr & Al & Max & _).
assert(Top:Yo t h0)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yyt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp & a & b & H & A & Cap & _);assert(T:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
exact(Yvn s t written second hp hp Pair H T A ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.



End loop.
End Qagl.

Module Q8f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yd4t {F}(s t:state 64 F)child warm hp key written second a b ret:
let pair:=[auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yj s child 168=Word(Yv warm) ->Ya s(strlit "addr")key ->
YaM s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yas warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->
Yat(fun c k=>c=key /\k=24)warm ->
YdC s hp(Yr7 Yl3 written)pair ->
(forall row,List.In row pair ->Yat(YV row)warm) ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop moved,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv moved=Yv warm /\Yas moved=Yas warm /\table_stride moved=table_stride warm /\
YaM t stop moved /\YdC t stop(Yr7 Yl3 written)pair /\
(forall row,List.In row pair ->Yat(YV row)moved) /\
(forall X,Yat X warm ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X moved) /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yat(fun c k=>c=base /\k=bytes)warm ->
YA base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros pair M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run.
destruct(YlJr s t child warm hp key written second a b(Some(panSem.Return ret))M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run Logic.I)
as(stop1 & m1 & H1 & A1 & S1 & Ad1 & T1 & G1 & P1).
destruct(YfhL s t child warm hp key ret M Ev Slot Key T H Al Lim W Ak Kh Ap Run)
as(stop2 & m2 & H2 & A2 & S2 & Ad2 & By2 & St2 & T2 & Tr2 & Keep2 & D2 & B2).
assert(E:stop1=stop2)by(unfold Yo in H1,H2;rewrite H1 in H2;injection H2 as ->;reflexivity);subst stop2.
assert(Em:m1=m2)by exact(Ya6 t stop1 stop1 m1 m2(proj1 T1)(proj1 T2)(eq_trans Ad1(eq_sym Ad2))).
subst m2.
exists stop1,m1;split;[exact H1|split;[exact A1|split;[exact S1|split;[exact Ad1|split;[exact By2|split;[exact St2|split;[exact T1|split;[exact G1|split;[exact P1|split;[exact Tr2|split;[exact Keep2|split;[exact D2|exact B2]]]]]]]]]]]].
Qed.
End Q8f.

Module QUd.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5.
Import QCt Qa9 QbX.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Open Scope N_scope.

Lemma YeMa(m:word 64)o:w2n m+o<dimword 64 ->w2n(m+n2w o)%w=w2n m+o.
Proof. intro B;exact(Yq m o B). Qed.
 
Lemma YgqC {F}(s t:state 64 F)msg items:
List.Forall2(YaP s msg)message_access_rows items ->memaddrs t=memaddrs s ->
memory t(msg+n2w 152)%w=memory s(msg+n2w 152)%w ->memory t(msg+n2w 160)%w=memory s(msg+n2w 160)%w ->
List.Forall2(YaP t msg)message_access_rows items.
Proof.
intros W D G1 G2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(Yj s msg 152=Word(Yv a))in Sa;change(Yj s msg 160=Word(Yv b))in Sb.
constructor;[|constructor;[|constructor]].
- split;[split;[rewrite D;exact Da|change(Yj t msg 152=Word(Yv a));unfold Yj in *;rewrite G1;exact Sa]|exact(conj Wa Ta)].
- split;[split;[rewrite D;exact Db|change(Yj t msg 160=Word(Yv b));unfold Yj in *;rewrite G2;exact Sb]|exact(conj Wb Tb)].
Qed.

 
Lemma YgZ3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite YeMa by(pose proof(w2n_lt hp);lia);reflexivity).
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(YgqC s t msg warm Warm Dom);unfold Yj;apply Keep;
(rewrite YeMa by(pose proof(w2n_lt hp);lia);lia)||(intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite !YeMa in Ex by(pose proof(w2n_lt hp);lia);lia).
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;[lia|].
pose proof(proj2(proj1 Gr r I)(fence)(w2n first-w2n fence)b len(or_intror(conj eq_refl eq_refl))Seg)as Ap.
intros Ex;subst a;unfold YS in Ap;lia.
Qed.

Import Qjh QeE Qcd Qim Qcj QbA Qap.
 
Lemma YhnS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
YbW s msg 152 ->YbW s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
YbW t msg 152 /\YbW t msg 160.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & W & G & Unique & Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yq;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(Yj s msg 152=Word(Yv a))in Sa;change(Yj s msg 160=Word(Yv b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yj s msg off=Word(Yv r) ->(off=152 \/off=160) ->
YbW s msg off ->YbW t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready & Ap).
pose proof(conj Ready(YalK s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yj in *;rewrite Keep;[exact Sr|rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite Yq in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);rewrite M48 in Ex;destruct Off as[-> | ->];lia.
- apply(Yed s t hp r T Dom Byte).
intros b0 len cell Seg(C1 & C2);pose proof(Yil s hp r b0 len T Seg)as Hb.
pose proof(Ap fence(w2n first-w2n fence)b0 len(or_intror(conj eq_refl eq_refl))Seg)as Sep.
apply Keep;[lia|intros Ex;subst cell;unfold YS in Sep;lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.

 
Definition YtO {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:=
Yak s bs pl rows n bo arr tx log builder msg fence first /\Ybf s ev msg /\
YbW s msg 152 /\YbW s msg 160.

Lemma Ycwb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:
YG ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
YtO s bs pl rows n bo arr tx log builder msg fence first ev ->YtO t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Fr Gl Dom Byte Keep(G & (C1 & C2) & L1 & L2).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & _ & _ & _ & Msg & Top & _).
pose proof(proj1 Fr)as Low;change(w2n Yy<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Upr;change(w2n ev+280<=2965299200)in Upr.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Kh:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)
by(intros a A N;apply Keep;[exact N|change(w2n Yy)with 2952790016 in Lim,Low;lia]).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
split;[apply(YgZ3 s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Lim));
[rewrite Gl;reflexivity|rewrite Gl;reflexivity|exact Dom|exact Byte|exact Kh]|].
assert(Cell:forall off,(off=168 \/off=176) ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off Off;apply Keep.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yq in Ex by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);
change(w2n Yy)with 2952790016 in Lim,Low;lia.
- rewrite Yq by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);destruct Off as[-> | ->];lia. }
assert(MsgCell:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply Kh.
- rewrite Yq by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yq in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
split;[unfold Ybf,Y8 in *;split;[rewrite(Cell 168),(MsgCell 152)by auto;exact C1|rewrite(Cell 176),(MsgCell 160)by auto;exact C2]|].
exact(YhnS s t bs pl rows n bo arr tx log builder msg fence first hp G H L1 L2 Dom Byte Kh).
Qed.
End QUd.

Module Qaov.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QaA Qbx QbT QbL QcJ Qdr Qkg QwL QY QT Qah QU Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan QZ Qcw QdQ QcI Qdg Qct QaN Qhy Qdf QbY QaI QaM QQ Qat Q0o Qa9 Qd8 Qab QaC Qdp QvB Qn0 QaY QbN QJ QbI QfL Qa8 Qaa QN Qc7 Qe2 QcG Qad Qam QiK Qq3 Qaod QD6 Qi3 Qaeo Qae.
Import Qiu QajE Qcd QeE Qav QaG Qar Qac Qe0 Qa4 Qh6 QcD QnD Qaq Qdk Qk2 Qbf Qand Qjh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=
exists hp r,Yo s hp /\Yv r=tab /\Yas r=size /\table_lanes r=lanes /\
YaM s hp r /\Yat(Yr7 lo tab)r.

Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,Yct kv size a ->YA lo(w2n tab-w2n lo)a.
Hypothesis State:YVh u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.

Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp & r & H & At & Bt & Lt & Tr & Ap).
destruct State as(hp' & a & H' & Al & Lim & Contents & _).
assert(Eh:hp'=hp)by(unfold Yo in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,Yr7 lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(YgU u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:YaM e hp r)by(apply(YhL u e hp r);[reflexivity|exact Tr]).
assert(He:Yo e hp)by exact H.
assert(G:YcS e hp(Yr7 lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,Yct kv(Yas r)cell ->exists b n,Ymx(Yr7 lo tab)[]b n /\YA b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+Yas r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:Ya e(strlit "t")(Yv r))by(rewrite At;exact Ht).
destruct(Yb1y e z hp(Yr7 lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)
as(stop & new & Hz & Alz & Span & _ & Tz & Gz & _).
exists stop,(Ydt r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(YhL z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.

Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:
Yl t=Yl s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp & r & H & A & B & L & T & Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold Yo;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(YhL s t hp r E T)|exact Ap]]]]].
Qed.

 
Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->Yct(base+n2w(j*20))%w 20 a ->YA lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End PrecompilesL.

Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkQ size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
 
Definition warm_frameL(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,YA lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)YQS=FLOOKUP(globals s0)YQS.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->Ya s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,Yct kv size a ->YA lo(w2n tab-w2n lo)a.

Lemma warm_body_stepL(s t:state 64 F)j:
mapped s ->Ya s x tab ->j<bound ->warm_frameL s ->YVh s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->
evaluate(warm_body x i key,s)=(None,t) ->
Ya t i(n2w(j+1)) /\warm_frameL t /\YVh t lo tab size stride /\linked_companion t lo tab size lanes /\Ybmt lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn[warm_body evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s))as[[r|]u]eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv & Ek & Fit & Cov).
destruct(Ydcj s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)
as(Tu & Keep & Grow & Loc & Dom & Byte & Code & Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:Ya u i(n2w j))by(unfold Ya;rewrite Loc;exact I).
pose proof(Yao _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybc u i _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.

Theorem warm_loop_stateL(s t:state 64 F)j:
mapped s ->Ya s x tab ->j<=bound ->warm_frameL s ->YVh s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->
evaluate(While g(warm_body x i key),s)=(None,t) ->
Ya t x tab /\warm_frameL t /\YVh t lo tab size stride /\linked_companion t lo tab size lanes /\Ybmt lo tab s t.
Proof.
remember(bound-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s -> M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:Gd in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as <-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp & _ & H & _);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfQ _ Bytes(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu & Fu & Tu & Lu & Eff).
assert(Au:Ya u x tab)by(unfold Ya;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(YP _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At & Ft & Tt & Lt & Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(Yhny lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.

 
Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:
sourceBase<=w2n tab ->YkQ size ->8<=8*lanes ->
YVh s lo tab size(8*lanes) ->Yd5 s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp & a & H & Al & Lim & Contents & Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(YJM s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold YV,YJE,Ytq in Seg;cbn[Yv table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1 & O2 & O3 & O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.

 
Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->Yk8 bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a) ->
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->Yyf s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->
mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 ->
(exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) ->
(exists base,FLOOKUP(globals s1)YQS=Some(ValWord base) /\w2n lo<=w2n base /\w2n base+360<=w2n tab) ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall a,YA lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->
Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) ->
(forall s3,YVh s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) ->
(forall a,YA lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->
reached root st0 Ya1Z s3 ->caller_path Yov Ydd site Ya1Z s3 ->result) ->
reached root st0 YMM s1 ->caller_path Yov Ydd site YMM s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv & Ls & Kl & Kh)(base & Bp & Bl & Bh)(nalv & Ln & Nb & KA)L3 Q R.
pose proof(YbHi m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n YF)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)
by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n YF)with 2701132496 in *;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n YF)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
 
destruct(Yyr _ _ _ _ _ _ _ _ Q R eq_refl)as(x0 & E0 & R0 & Q0);apply skip_run in E0;subst x0.
 
destruct(Yyr _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1 & E1 & R1 & Q1).
destruct(Ydcj s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(Y8E lo tab kv 20 YaTc At Kl Kh)
(created_state s1 lo tab stop 20 24 Created Gap))as(T1 & Keep1 & Grow1 & Loc1 & Dom1 & Byte1 & Code1 & Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_ & _ & _ & ks & ns & od & hf & _ & _ & Rt & _);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(lia)Lo88 Gap ltac:(lia)(Y8E lo tab kv 20 YaTc At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(YP _ _ _ _ E1 M1)as Mx1.
assert(Eff1:Ybmt lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(YbHl m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1
ltac:(destruct T1 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(Yao _ _ protected_precompiles(Ye6d,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
 
destruct(Yyr _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2 & E2 & R2 & Q2);apply skip_run in E2;subst x2.
 
destruct(Yyr _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3 & E3 & R3 & Q3).
destruct(YcU _ _ _ _ E3)as(v3 & Ev3 & ->);cbn[eval]in Ev3;injection Ev3 as <-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in *.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite YgK by discriminate;rewrite Loc1;exact La).
 
destruct(Yyr _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4 & E4 & R4 & Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)YQS=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:Ya x3(strlit "i")(n2w 0))by(apply YaS).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")Yb6K YcFf lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)
eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x3)(t:=x4)(j:=0)as(L4a & Fr4 & T4 & Cm4 & Eff4).
- intros s j w _ I J Gd Nz;cbn[YcFf eval]in Gd;unfold YLQ in Gd;unfold Ya in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;
rewrite YaEj in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as <-;contradiction].
- intros s j(_ & _ & _ & Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite Yq by lia;reflexivity).
split;[cbn[Yb6K eval extra.OPT_MMAP];unfold YLQ;rewrite Ps,Ptr3;unfold Ya in I;rewrite I;
change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply Y8E;[exact YaTc|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(YP _ _ _ _ E4 Mx3)as Mx4.
pose proof(YbHl m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4
ltac:(destruct T4 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4 & Grow4 & Dom4 & Byte4 & Code4 & Keys4).
destruct Fr4 as(Loc4 & Mem4 & Adr4 & _).
 
destruct(Yyr _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5 & E5 & R5 & Q5).
destruct(YcU _ _ _ _ E5)as(v5 & Ev5 & ->);cbn[eval]in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in *.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
 
assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite YgK by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;
rewrite YgK by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,YA lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
 
destruct(Yyr _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6 & E6 & R6 & Q6).
unfold Yd8W in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key YcG3 lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)
eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x5)(t:=x6)(j:=0)as(L6a & Fr6 & T6 & Cm6 & Eff6).
+ intros s j w(Fl & _ & _ & _)I J Gd Nz.
assert(Ns:Ya s(strlit "nal")nalv)by(unfold Ya;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s YcG3=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply YaVf;[cbn[eval];exact I|exact(Ybc s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,YaEj in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+ intros s j(Fl & Fm & Fa & _)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))
ltac:(rewrite Fa;exact Ad5)I J)as(kv' & Ek & K1 & K2).
exists kv';split;[exact Ek|split;[lia|apply Y8E;[exact YaTc|exact At|lia|lia]]].
+ exact Mx5.
+ exact L5a.
+ lia.
+ split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+ exact T4.
+ exact Cm5.
+ apply YaS.
+ exact E6.
+ pose proof(YP _ _ _ _ E6 Mx5)as Mx6.
pose proof(YbHl m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6
ltac:(destruct T6 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6 & Grow6 & Dom6 & Byte6 & Code6 & Keys6).
destruct Fr6 as(Loc6 & Mem6 & Adr6 & _).
destruct(Yyr _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7 & E7 & R7 & Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
* intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
* intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.

 
Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:YaM s hp r ->w2n hp<=w2n hq ->YaM s hq r.
Proof.
intros((Base & Width & Wide & Rep) & Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ylh s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):
linked_companion s lo tab size lanes ->Yo s hs ->w2n hs<=w2n B ->Yo t ht ->w2n hs<=w2n ht ->
memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->
linked_companion t lo tab size lanes.
Proof.
intros(hp & r & H & A & Bt & L & T & Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yo in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yed s t hs r T Dom Byte).
intros b len cell Seg(C1 & C2).
destruct T as((Base & _ & Wide & Rep) & _).
destruct(Ycu s hs _ _ _ _ Rep Base Wide b len Seg)as(B88 & _ & Hi).
apply Keep;lia.
Qed.

 
Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->Yk8 bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a) ->w2n h0<=w2n tab ->
YVh s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk<=w2n tab) ->
(forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->YVh s5(n2w 88)tab_ak 52 56 ->YEZ s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true ->
(exists hp,Yo s5 hp /\aligned 3 hp=true /\w2n tab_ak+88<=w2n hp<=w2n Yy) ->
mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->
FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
(forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) ->
(forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->
reached root st0 YVR s5 ->caller_path Yov Ydd site YVR s5 ->result) ->
reached root st0 Ya1Z s3 ->caller_path Yov Ydd site Ya1Z s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv & nk & Lak & Lnk & Nb & A88 & Aend)L4 Q R.
pose proof(YbHi m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n YF)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk & a3 & Hk & Alk & Limk & Ct3 & _).
pose proof(YgU s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_ & _ & Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(YcCo s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(YIt bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[YGh extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(Y4k ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created)end.
assert(Af:Yaux(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Ybbl s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
pose proof(YP _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YN8;apply(YbrX bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs & Als & (Rg1 & Rg2) & _).
assert(Timid:YEZ mid lo tab 20 24 hk).
{ apply(YcCn s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold Yo in Hs',Hk;rewrite Hk in Hs';injection Hs' as <-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 YcHg(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))
by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in *.
rewrite ak_cont_shape in Path,Qc.
 
destruct(Yyr _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5 & E5 & R5 & Q5).
destruct(YcU _ _ _ _ E5)as(v5 & Ev5 & ->);cbn[eval]in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in *.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite YgK by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite YgK by(intros E;exact(Ni(eq_sym E)));unfold s4;
rewrite YgK by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:YEZ x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:Yyf x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
 
destruct(Yyr _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6 & E6 & R6 & Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry YcVu(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek
ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes
ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x5)(t:=x6)(j:=0)as(Lk6 & Fr6 & T6 & CmK6 & Eff6).
- intros s j w(Fl & _ & _ & _)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(YaVf s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s YcVu=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite YaEj in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl & _ & _ & _)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite Yq by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold Ya in I;rewrite I;
change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply Y8E;[exact YaTc|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_ & _ & _ & ks & ns & od & hf & _ & _ & Rt & _);exact Rt.
- apply YaS.
- exact E6.
- pose proof(YP _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6 & a6 & H6 & Al6 & Lim6 & Ct6 & _).
pose proof(YgU x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_ & _ & Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)
by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n YF)with 2701132496 in *;lia).
pose proof(YbHl m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6
ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6 & (g5 & g6 & G5 & G6 & Gle) & Dom6 & Byte6 & Code6 & Keys6).
destruct Fr6 as(Loc6 & Mem6 & Adr6 & _).
assert(Ti6:YEZ x6 lo tab 20 24 hk).
{ apply(YcCn x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold Yo in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as <-;rewrite G6 in H6;injection H6 as <-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold YA;rewrite W88;lia. }
destruct(Yyr _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7 & E7 & R7 & Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold YA;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia));
[rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6);
[| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+ intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+ intros c C1 C2;rewrite(Mem6 c ltac:(unfold YA;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.

 
Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):
linked_companion s(n2w 88)tab size lanes ->Yo s hs ->Yo t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp & r & H & A & Bt & L & T & Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yo in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yed s t hs r T Dom Byte).
intros b len cell Seg(C1 & C2).
pose proof T as((Base & _ & Wide & Rep) & _).
destruct(Ycu s hs _ _ _ _ Rep Base Wide b len Seg)as(B88 & L24 & Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold YS in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.

 
Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):
mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->
FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->
Yo u hp ->aligned 3 hp=true ->w2n hp<=w2n Yy ->YaM u hp r ->Yv r=tab ->Yat owns r ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct kv(Yas r)cell ->exists b n,owns b n /\YA b n cell) ->w2n kv+Yas r<=dimword 64 ->
exists stop new,Yo t stop /\w2n hp<=w2n stop /\YaM t stop(Ydt r new) /\Yat owns(Ydt r new) /\
forall b n a,owns b n ->YA b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")(Yv r))by(rewrite At;unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:YaM e hp r)by(apply(YhL u e hp r);[reflexivity|exact Tr]).
assert(He:Yo e hp)by exact H.
assert(G:YcS e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,Yct kv(Yas r)cell ->exists b n,Ymx owns[]b n /\YA b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b & n & O & C);exists b,n;split;[left;exact O|exact C]. }
destruct(Yb1y e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & _ & Tz & Gz & Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(YhL z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.

 
Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:
Yo m h0 ->w2n h0<=w2n Yy ->Yk8 bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a) ->
w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->
YEZ s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->
(exists hp,Yo s5 hp /\aligned 3 hp=true /\w2n tab_ak+88<=w2n hp<=w2n Yy) ->
mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->
FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->
eval u(YRk 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)) ->
(forall u,reached YVR s5 YZe u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YbET m h0 bo arr pl rows n bs cells u(clock site)) ->
(exists st pad,YbY s5 st pad YF) ->
caller_path Yov Ydd site YVR s5 ->(YVh s5(n2w 88)tab_ak 52 56 ->
(YbW site mv 152 /\YbW site mv 160) /\Ya site(strlit "m")mv /\(YLR site mv h0 tab /\(eval s5(YRk 152)=Some(ValWord(n2w 0)) ->YaqF site mv h0)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->Yj site mv field=Yj s5 mv field) /\(forall recipient,eval s5(YRk 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yj site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site /\
forall x,w2n YF<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached YVR s5 YZe u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YaGo u(clock site)x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5 & Hp5 & Al5 & Lo5 & Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r & Er & Rr)GA(st & pad & Lay5)R.
pose proof(YbHi m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YF<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YF)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(Yae3 s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p & nb & Hp & Av & -> & Mm6 & Dm6 & Bm6 & Cm6 & Gm6 & Hn6 & Room6 & Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as <-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in *.
set(H6:=Yaa hp5(n2w 8))in *.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yo s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in *;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)
by(intros y Ny;unfold s6;rewrite YgK by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YIt bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YN8;apply(YbrX bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_ & _ & (q & Q & Ql & _) & _);unfold Yo in Q;rewrite Hp5 in Q;injection Q as <-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(YegB k In)). }
assert(Ti6:YEZ s6(n2w 88)tab 20 24 tab_ak).
{ apply(YbQN s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yo in Hs';rewrite Hp5 in Hs';injection Hs' as <-;exists H6;split;[exact Hs6|split;[exact(Ymq _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))
by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YRk 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:YbY s6 st pad YF).
{ destruct Lay5 as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
 
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7 & E7 & R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))
by exact(YfUN s6(YRk 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->Yj s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->Yj s7 mv field=Yj s6 mv field) /\(forall x,w2n YF<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached YVR s5 YZe u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YaGo u(clock site)x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\
FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
exists H7 kv,Yo s7 H7 /\aligned 3 H7=true /\w2n H6<=w2n H7<=w2n Yy /\
memory s7(mv+n2w 32)%w=panSem.Word kv /\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\
(r=n2w 0 ->aligned 3 kv=true /\w2n H6<=w2n kv /\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv /\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv /\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YZe,s6)=(None,s7))in E7.
assert(A6:reached YVR s5 YclT s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YVR s5 Ycpa s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YVR s5 YZe s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(YfJy m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh
Hs6 ltac:(exact(Ymq _ _))Lim6 Lay6 E7)as(Code7 & Field7 & W7 & P7 & M7 & B7 & Lc7 & D7 & K7 & (H7 & ctv & Hh7 & Ah7 & Act & Lc & Rc & Li7 & Mw) & Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z(GAword s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(YcKv,s6)=(None,s7))in E7.
destruct(Yfy3 m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)
as(Field7 & W7 & P7 & M7 & B7 & L7 & G7 & D7 & K7 & Mw & Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yo;rewrite G7;exact Hs6|split;[exact(Ymq _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7 & Field7 & W7 & P7 & M7 & B7 & La7 & Lk7 & Lm7 & D7 & K7 & H7 & kv & Hh7 & Ah7 & (Lo7 & Hi7) & Mw7 & Dw & IfCreate & IfCall & Cov).
assert(Ti7:YEZ s7(n2w 88)tab 20 24 tab_ak).
{ apply(YbQN s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yo in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as <-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
 
destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7 & E8 & R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8 & E9 & R9).
destruct(YaCk s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as <-;eauto))
as(w136 & _ & K8 & _ & _ & L8 & G8 & D8 & B8 & C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c /\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)
by(intros c Oc E;subst c;rewrite YAl in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YIt bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YEZ s8(n2w 88)tab 20 24 tab_ak).
{ apply(YbQN s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yo in *;rewrite G8;exact Hs'|unfold Yo in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as <-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite YAl by lia;lia]).
assert(Hh8:Yo s8 H7)by(unfold Yo;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
 
destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9 & E10 & R10).
pose proof Ti8 as(hq & a & Hq & Alq & Limq & Ctq & Outq & Endq).
unfold Yo in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as <-.
pose proof(YgU s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88 /\len=w2n tab-88) \/(b=tab_ak /\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Ygke s8 _(mv+n2w 32)%w kv);[exact(Ybc s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yo s8 hp /\aligned 3 hp=true /\w2n hp<=w2n Yy /\Y2r s8 hp tab 20 24 a /\
forall b len,owns b len ->Ynz b len tab(array_keys a)(array_nodes a)(array_order a)(YcT a)24 /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold Ynz,YS.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;
pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,Yct kv 20 c ->exists b len,owns b len /\YA b len c).
{ intros c Q;destruct Cov as[(C1 & C2)|(C1 & C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(Y8E(n2w 88)tab kv 20 YaTc At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(Y8E tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in *;change(w2n Yy)with 2952790016 in Hi7;
destruct Cov as[(_ & C2)|(_ & C2)];lia. }
destruct(Yfdp s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)
as((stop & anew & Stop & Contents & Apart) & Kept9 & (hu9 & ht9 & Hu9 & Ht9 & At9 & Lo9 & Hi9) & L9 & D9 & B9 & C9 & Keys9).
unfold Yo in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as <-.
destruct CmA8 as(ha & ra & Ha & Ara & Bra & Lra & Tra & Apa).
assert(Eh:ha=H7)by(unfold Yo in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_ & _ & _ & RepA) & _);rewrite Ara in RepA.
pose proof(Yejk s8 H7 H7 tab _ _ _ _ _ _ RepA(YJM s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:Yat owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold YS in *;rewrite W88 in *;lia.
- unfold YV in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold YS;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO
ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)
ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0 & n0 & O & C);exists b0,n0;exact(conj O C))
ltac:(rewrite Bra;exact Fitk))as(stopA & newA & HA & LeA & TA & ApA & KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(Ydt ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold YA;lia)). }
pose proof(YP _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YIt bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_ & _ & (q & Q & Ql & _) & _);unfold Yo in Q;rewrite Hh8 in Q;injection Q as <-.
apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc & Hc & Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YA;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(Ya4z bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YF)with 2701132496 in *;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
 
destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9 & E11 & R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10 & E12 & R12).
destruct(YaCk s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9
ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as <-;eauto))as(w152 & E152 & K10 & W152 & A152 & L10 & G10 & D10 & B10 & C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YIt bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite YAl in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11 & E13 & R13).
destruct(YaCk s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)
ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as <-;eauto))as(w160 & E160 & K11 & W160 & A160 & L11 & G11 & D11 & B11 & C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YIt bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite YAl in A by lia;lia. }
pose proof(YfzE _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:Yo s11 stopA)by(unfold Yo in *;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite YAl in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:YbW s11 mv 152 /\YbW s11 mv 160).
{ split.
- destruct CmA11 as(h & r0 & _ & Ar0 & _ & _ & Tr0 & _);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yj;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as <-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !YAl in E by lia;lia.
- destruct CmK11 as(h & r0 & _ & Ar0 & _ & _ & Tr0 & _);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yj;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as <-;exact W160. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold Ya;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as <-;rewrite<-(IfCall Nz).
unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by
(unfold YA;rewrite W88,YAl by lia;change(w2n YF)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold Yj in *;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply YAl;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by
(unfold YA;rewrite W88;change(w2n YF)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite(Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as <-.
assert(H11:Yo s11 stop)by(unfold Yo;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(YcCo s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia)Hp5)as Tk.
assert(Tk11:YEZ s11(n2w 88)tab_ak 52 56 hp5).
{ apply(YbQN s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as <-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite YAl in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold YA;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk & knew & Hk & _ & _ & Ck & _ & KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as <-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:Yay s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:Yay s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(Yfr s9 s11 hk hk tab 20 24 3 anew Contents(N.le_refl _) (or_introl(or_introl eq_refl))eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg[X Y];pose proof(proj1(Yc1 s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite YAl in X by lia;lia);reflexivity. }
assert(K11r:Yay s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:Yaj s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold Yj;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as <-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !YAl in E by lia;lia. }
assert(S160:Yaj s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as <-;exact W160. }
destruct(Yhn0 s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl
S152 S160 A11 K11r ltac:(apply(proj2(YeZ _ _));intros b l I;exact(Apart b l(or_intror I)))
ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows & Both & Unique & Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey & KeyLow & KeyEnd).
split.
{ unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by
(unfold YA;rewrite W88,YAl by lia;change(w2n YF)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite YAl by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by
(unfold YA;rewrite W88,YAl by lia;change(w2n YF)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+ split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(Y8E hp5 H7 kv 20 Al5 Ah7 ltac:(lia)ltac:(lia)x Q).
+ split;[exact Rows|intros q[<-|[<-|[]]];split;[exact A11| |exact K11r|]].
* intros b len Seg.
assert(Away:YS tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(YeZ owns aa)Apart tab_ak _ b len(or_intror(conj eq_refl eq_refl))Seg). }
unfold YS in *;lia.
* intros b len Seg;pose proof(KEnd b len Seg);unfold YS;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite YAl in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl)))by
(unfold YA;rewrite W88;change(w2n YF)with 2701132496 in A;lia).
rewrite(K8 x(Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.

 
Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site(watch:word 64->Prop):
(forall x,watch x ->w2n YF<=w2n x /\w2n x+8<=w2n mv) ->
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->Yk8 bo arr pl rows n bs cells a ->(exists c,cells c) ->
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YF<=w2n x) ->
(exists st pad,YbY a st pad YF) ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) ->
(exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk<=w2n mv) ->
(forall sn s1 tab,reached Ylo a YtG sn ->child_run YtG sn YMM s1 ->Yo sn tab ->
(exists base,FLOOKUP(globals s1)YQS=Some(ValWord base) /\w2n lo<=w2n base /\w2n base+360<=w2n tab) /\
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YA lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YRk 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab))) ->
(forall u,reached Ylo a YZe u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YbET a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YaGo u(clock site)x) ->
caller_path Yov Ydd site Ylo a ->(exists first,(YbW site mv 152 /\YbW site mv 160) /\Ya site(strlit "m")mv /\YLR site mv mv first /\
(forall valid,(forall sn s1 tab,reached Ylo a YtG sn ->child_run YtG sn YMM s1 ->Yo sn tab ->Yc8v s1 mv valid) ->YbA6 site mv valid) /\Ybmw a site mv /\YcdG a site mv) /\frozen bo arr pl rows n bs cells a mv site /\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st & pad & Lay)(kv & Lsa & Ks1 & Ks2)(akv & nk & Laka & Lnka & Nb & A88 & Aend)Keys GA R.
pose proof(YbHi a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YN8;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached Ylo a(DecCall(strlit "m")One(strlit "msg_new")[]Y1t)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached Ylo a Y1t(set_var(strlit "m")v(set_locals(locals a)mid)))
by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:Yaux(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(Ybbl a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow & Low & Keys0).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _).
pose proof Ev as Ev';rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(YdG8(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid & ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid & _ & Bmid & _).
pose proof(YP _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yaa mv(n2w 176))).
{ pose proof(Ydy9 mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yaa mv(n2w 176))in *.
pose proof(YIt bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YN8;apply(YbrX bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in *.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))
by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(Yg4K YaIE YtG Ylo a sm site mv Path Qm Msm Lmm
ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;
change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))
as(sn & Psn & Qsn & Ksn & Lsn & Gsn & Dsn & Bsn & Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YIt bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YN8;apply(YaHs bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yo sn tab)by(unfold Yo;rewrite Gsn;exact Hmid).
pose proof(YIt bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_ & _ & (q & Q & Ql & Qh) & _).
unfold Yo in Q,Hsn;rewrite Hsn in Q;injection Q as <-.
destruct(Yfla a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn
ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as <-;exact(Ymq _ _))
ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as <-;change(w2n YF)with 2701132496 in G80;unfold sourceBase;lia)
Psn)as(s1 & tab' & stop & P1 & Cr1 & La1 & Created & Tab1 & Pf1 & M1 & B1 & Lc1 & Low1).
unfold Yo in Tab1;rewrite Hsn in Tab1;injection Tab1 as <-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP & KA & (r & Er & Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite YgK by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)
by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached Ylo a YMM s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site Ylo a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia)
(Ymq _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site Ylo a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached YVR s5 YZe u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->
YbET a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YaGo u(clock site)x).
{ intros u Rcre Mem Send;apply(GA u(Yn _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold YA;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(YVh s5(n2w 88)tab_ak 52 56 ->(YbW site mv 152 /\YbW site mv 160) /\Ya site(strlit "m")mv /\(YLR site mv mv tab /\(eval s5(YRk 152)=Some(ValWord(n2w 0)) ->YaqF site mv mv)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->Yj site mv field=Yj s5 mv field) /\(forall recipient,eval s5(YRk 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yj site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site /\forall x,w2n YF<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached YVR s5 YZe u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YaGo u(clock site)x) ->
memory site x=memory s5 x).
{ destruct Result as(Tables & Fr & Kept);destruct(Tables Tk5)as(Links & Bind & (Pair & CreatedKey) & Field & Dest).
assert(Header:Ybmw a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold Yj.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply YAl;pose proof(w2n_lt tab);lia).
change(w2n YF)with 2701132496 in G80.
rewrite(Mc5(mv+n2w field)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w field)%w ltac:(unfold YA;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:YcdG a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n YF)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia)ltac:(lia)),(Mc3 x ltac:(unfold YA;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(Yn _ _ _ _ _ _ Q5 AtU)).
+ rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+ intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YA;change(w2n lo)with 88;lia)),
(Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key & Target & Read & Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(YRk 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl(fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as <-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold YA;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold Yj in *.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply YAl;pose proof(w2n_lt tab);lia).
change(w2n YF)with 2701132496 in G80.
rewrite(Mc5(mv+n2w 24)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w 24)%w ltac:(unfold YA;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor & Below).
exact(Older x Floor Below(fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ymq _ _)Atk Ti5 Gk CmA5 CmK5 Hp5
M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+ exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
* rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
* rewrite Du,Ad5;exact Ad3.
* intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YA;change(w2n lo)with 88;lia.
+ destruct Lay as(Ks & Kp & Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & _) & (Cp & _) & _).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs & Bp & _).
destruct(Yam _ _ Cs Ylo a YVR s5(proj1 Ma)Bs Q5)as(_ & Gs).
destruct(Yam _ _ Cp Ylo a YVR s5(proj1 Ma)Bp Q5)as(_ & Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End Qaov.

Module QakT.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QhX.
Definition Yj07(bs tx:word 64)(old fresh:list table_instance)index b len:=
(b=bs /\len=80) \/(b=tx /\len=72) \/exists r,(r=index \/List.In r(old++fresh)) /\YV r b len.
Theorem Yd2H {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> YzA -> Prop):
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall hp parts records zones old fresh index,Yo s hp ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->Yay s hp index ->
Ytz parts records zones index ->Yat(YLc bs tx(old++fresh))index ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->YcF s hp dir parts records zones ->
YPY parts records zones bs tx buf cell ->
List.Forall2(YaP s tx)tx_rows fresh ->
YcS s hp(Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top /\ YoA hp parts records zones more rs zs /\
YcF t top dir more rs zs /\
(forall base len a,Yj07 bs tx old fresh index base len ->YA base len a ->memory t a=memory s a) /\
ending top more rs zs) ->
YSj t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads & IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh index H Name Ready Safe Apart B Dir Regions T Group Sep Reads)as(top & more & rs & zs & Grow & Step & End & Keep & Next).
assert(Below:forall b len,Ycr parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycr parts records zones b len ->Ycr more rs zs b len).
{ intros b len R;exact(YVE hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,Yay s hp r ->(r=index \/List.In r(old++fresh)) ->Yay t top r).
{ intros r(Base & W & Wide & Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj S Seg))))Inside). }
pose proof Regions as(Bs & Tx & Cell & Buf & Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* eapply Yki;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj(or_intror I)Seg))))).
* split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|now right].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(Keep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready(or_introl eq_refl))|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YauQ hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
End QakT.

Module Qanl.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QON QmF.
Theorem YgZ9 {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybb s h target ->Yv target=dst ->Yay s h target) ->
Yb5 20 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Strong(Fit & Query)ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybg s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & Dw & _)).
change(Yj s msg 152=Word(Yv target))in Dptr;change(Yas target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(Strong hp target Ptr(proj1(proj1 Gr target ltac:(apply in_elt))) (eq_sym Di))as Ready0.
assert(Q:forall x,Yct key(Yas target)x ->exists b len,Ymx owns(front++post)b len /\YA b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YbKg s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Ready0 Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,fresh,(pre++Ydt target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(YSN t msg _ pre target post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*
replace((old++fresh)++(pre++Ydt target arrays::post))with(front++Ydt target arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qanl.

Module QanG.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qdp Qd2 Q6f QMW Qfn Qagv QakT QhX.
Theorem YlJI {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
YcF s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns warm ->List.NoDup(map Yv warm) ->
YzQ s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yj s msg 152=Word dst ->
(forall row,List.In row warm ->Yv row=dst ->Yay s hp row) ->
Yb5 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=Yvu parts hp top in
w2n hp<=w2n top /\YoA hp parts records zones more records zones /\YcF t top dir more records zones /\
YzQ t top more records zones msg /\List.Forall2(YaP t msg)message_access_rows later /\
YcS t top owns later /\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit & Query)M T K V Run.
pose proof(YaiY s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(Yj s msg 152=Word(Yv item))in S;
change(Yas item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yv item<>Yv r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,Yct key(Yas item)x ->exists b len,Ymx owns rest b len /\YA b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Ya6s s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)
Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaP t msg)message_access_rows(Ydt item arrays::rest)).
{ apply(YSN t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(Ydt item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group WordFrame))]]]].
split;[exact(YVE hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(Ydt item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QanG.

Module QanH.
Import list.
Import pan_commonProps.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qdp Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qbf QaL.
Definition Yd4B(owns:word 64->N->Prop)msg old fresh index b n:=
owns b n \/(b=msg /\n=176) \/YV index b n \/exists r,List.In r(old++fresh) /\YV r b n.

Theorem YfhZ {F}(s:state 64 F)hp bs tx msg fence first old fresh index owns:
YZ s bs tx msg fence first owns ->Yo s hp ->
owns fence(w2n first-w2n fence) ->YbA s msg ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->Yay s hp index ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->Ybb s hp r) ->
let extended:=Yd4B owns msg old fresh index in
(forall b n,extended b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
exists warm,List.Forall2(YaP s msg)message_access_rows warm /\
List.NoDup(map Yv warm) /\YcS s hp extended warm.
Proof.
intros(h & os & fs & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Hp Fence IX Name Ready B T Checked extended.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs;rewrite map_app in ND.
pose proof(Bounds _ _ Fence)as(F0 & F1 & F2).
split.
- intros b len[O|[(-> & ->)|[Ix|(q & Q & Seg)]]].
+ exact(Bounds b len O).
+ lia.
+ destruct Ready as(Base & Width & Wide & Live);exact(YgU _ _ _ _ _ _ Live Base Wide b len Ix).
+ destruct(Checked q Q)as(Base & Width & Wide & Live);exact(Ycu _ _ _ _ _ _ Live Base Wide b len Seg).
- exists warm;split;[exact Warm|split;[exact(NoDup_app_remove_l _ _ ND)|]].
assert(Inside:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
split;[|intros r q I J Ne;exact(proj2 Gr r q(Inside r I)(Inside q J)Ne)].
intros r I;destruct(proj1 Gr r(Inside r I))as(Rdy & Away).
split;[exact Rdy|intros b len p bytes[O|[(-> & ->)|[Ix|(q & Q & Seg)]]]Part].
+ exact(Away b len p bytes O Part).
+ pose proof(Away fence(w2n first-w2n fence)p bytes Fence Part);unfold YS in *;lia.
+ exact(proj2(IX hp index Hp Name Ready b len Ix)warm r p bytes Warm I Rdy Part).
+ assert(Ne:Yv r<>Yv q).
{ intro E;apply(NoDup_app_disj(map Yv(old++fresh))(map Yv warm)ND(Yv q));
[apply in_map;exact Q|rewrite <-E;apply in_map;exact I]. }
apply(proj2 Gr r q(Inside r I)(in_or_app _ _ _(or_introl Q))Ne b len p bytes Seg Part).
Qed.
End QanH.

Module QanI.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Q8e Qajq QaG QzJ.
Import QUb.
Import QuG QbT.
Import QalF Qcd Qli QnD.

 
Theorem YjIt {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.NoDup(map Yv(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
Yoi(Yv dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(YcT(table_arrays_at dst))(table_stride dst)key(Yas dst) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaM s hp dst ->
YcS s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(Ydt dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaM t top(Ydt dst arrays) /\YcS t top owns(pre++Ydt dst arrays::post) /\
forall b len x,Ymx owns(pre++post)b len ->YA b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Rq H Al Max Row G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yv dst<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv post)(Yv dst)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YdA8 s t hp owns dst(pre++post)key value rv Row Group Ne Bounds Rq H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(Yz2 t top owns _ _(fun r=>proj1(middle_members pre post(Ydt dst arrays)r))Rows).
Qed.
End QanI.

Module Qan2.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qdp Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import words alignment.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QYu QUb QaG.
Import Q8e QbT QxM.
Import Qamr QajE Qcd.
Import Parameters.
Import Qar QaG Qk2 Qa4 QalO Qhy Qcb Qbf QbT Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.
Import QalF Qcd Qli QnD.

 
Theorem YlJJ {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
YcF s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns warm ->List.NoDup(map Yv warm) ->
YzQ s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yj s msg 152=Word dst ->
(forall row,List.In row warm ->Yv row=dst ->YaM s hp row /\
Yoi(Yv row)hp(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))
(YcT(table_arrays_at row))(table_stride row)key(Yas row)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=Yvu parts hp top in
w2n hp<=w2n top /\YoA hp parts records zones more records zones /\YcF t top dir more records zones /\
YzQ t top more records zones msg /\List.Forall2(YaP t msg)message_access_rows later /\
YcS t top owns later /\(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Yea s hp dir parts records zones b len ->YA b len a ->memory t a=memory s a) /\
(exists item arrays rest,warm=item::rest /\later=Ydt item arrays::rest /\Yv item=dst /\
(Ydt item arrays=item \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong M T K V Run.
pose proof(YaiY s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(Yj s msg 152=Word(Yv item))in S;
change(Yas item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yv item<>Yv r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
destruct(Strong item(or_introl eq_refl)(eq_sym Addr))as(TrI & Rq).
destruct(YeFD s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Rq
Ne Bounds Dir A Max TrI Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Origin & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaP t msg)message_access_rows(Ydt item arrays::rest)).
{ apply(YSN t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(Ydt item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame(conj ReadCells(ex_intro _ item(ex_intro _ arrays(ex_intro _ rest(conj eq_refl(conj eq_refl(conj(eq_sym Addr)Origin))))))))))]]]].
split;[exact(YVE hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(Ydt item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End Qan2.
