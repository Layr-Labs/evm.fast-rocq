From Candidate Require Import ProofBatch0094 ProofBatch0084 ProofBatch0089 ProofBatch0093 ProofBatch0101 ProofBatch0018 ProofBatch0000 ProofBatch0073 ProofBatch0080 ProofBatch0004 ProofBatch0054 ProofBatch0071 ProofBatch0020 ProofBatch0057 ProofBatch0055 ProofBatch0047 ProofBatch0074 ProofBatch0013 ProofBatch0058 ProofBatch0043 ProofBatch0096 ProofBatch0009 ProofBatch0012 ProofBatch0070 ProofBatch0023 ProofBatch0014 ProofBatch0005 ProofBatch0066 ProofBatch0022 ProofBatch0046 ProofBatch0035 ProofBatch0051 ProofBatch0077 ProofBatch0049 ProofBatch0015 ProofBatch0100 ProofBatch0044 ProofBatch0086 ProofBatch0088 ProofBatch0042 ProofBatch0065 ProofBatch0062 ProofBatch0075 ProofBatch0028 ProofBatch0072 ProofBatch0083 ProofBatch0024 ProofBatch0059 ProofBatch0060 ProofBatch0036 ProofBatch0079 ProofBatch0056 ProofBatch0095 ProofBatch0067 ProofBatch0016 ProofBatch0082 ProofBatch0091 ProofBatch0090 ProofBatch0097 ProofBatch0092 ProofBatch0099 ProofBatch0081 ProofBatch0011 ProofBatch0027 ProofBatch0007 ProofBatch0085 ProofBatch0003 ProofBatch0037 ProofBatch0098 ProofBatch0001 ProofBatch0063 ProofBatch0041 ProofBatch0087 ProofBatch0069 ProofBatch0076 ProofBatch0030 ProofBatch0045 ProofBatch0006 ProofBatch0039 ProofBatch0064 ProofBatch0026 ProofBatch0053 ProofBatch0038 ProofBatch0078 ProofBatch0019 ProofBatch0033 ProofBatch0061.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.list.src Require list.
From Stdlib Require List.

Module QdvX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QcGI Qig QlV QjB Qh0 Qbnm Qb3p Qbcj Qa9F QbaY QaOG Q8u QDP Qah QU QzN QJB QLb Qp7 QZ QaD QaWM Qj8 QQ QbW Qbf QaG QN Qar QCw Qbpf Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem YjIz {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret ws item:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->Ygj bs pl bo tx log msg fence items item ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists next,(YtL t bs pl rows n bo arr tx log builder msg fence first next /\
Yb7 t ws bs /\YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence next item) /\
(forall r,List.In r items ->exists q,List.In q next /\Yv q=Yv r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\Yv q=hp).
Proof.
intros Cache Placed Gap RMt M(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(Yfkw s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb Cache Placed Gap Ext Lay)as(Gr & Bounds).
set(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & BE & _).
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))
by exact(Yao _ _(proj1 ws_pointer_after_init) (Yqn,s) (proj1 M)eq_refl _ _ Run).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YcsM s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(YcKf s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(src::items)(row::rest)
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia)BLog After Pt Keep _ _ _).
+ apply(Ywe t stop owns(src::row::(items++rest)));[|exact Gt].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(Yv q=Yv outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply Yrl;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B & _ & Wide & Rep).
pose proof(Ycu s hp _ _ _ _ Rep B Wide(Yv m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YQX r items).
assert(Group:YcS s hp owns(r::(rest++active))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(Yrl _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yv r<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(YcKf s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(row::rest)active
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia)BLog After Pt Keep Gt _ _).
* intros m Im;exists m;auto.
* intros a m[<-|Ia]Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(Yrl _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(Yv a=Yv r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply Yrl;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(Yco3 s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I)))))Run)as Updates.
destruct(YcCJ s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After)Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite Yq in Two by(change(dimword 64)with 18446744073709551616;unfold YbC in Room;lia);lia.
Qed.
End QdvX.

Module Qc0X.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qbcj QT QU Q7F QcqW Q6e Qoi QamJ QcqV Qr3 QaiB QQ QTH QcgI Qra QN QlE Qar QaqN Qad Qa4 Qcd Q4D Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YlH8 {F}(s t:state 64 F)hp r key w ret owns:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let bits:=(n2w size*n2w 8)%w in
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
w2n Yy<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->YgQ s tab bits owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(Qoi.relocated_row r hp nodes order)) /\
YgQ t tab bits owns.
Proof.
intros a tab size bits(Ready & Shape)Heap Al Lim High KeyFit M T K V Own Owned Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:Ybrv tab hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(Qar.table_stride r)key size).
{ split;[right;auto|apply(YcYo tab(array_keys a) (array_nodes a) (array_order a) (YcT a) (Qar.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
split;[exact(Yc2S s t hp r key(Word w)ret(conj Ready Shape)Heap Al Lim High KeyFit M T K V Run)|].
pose proof(proj2 Q)as Sep.

destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{
exact(Yeqy s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=YcT a).
pose proof(Yc7m s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- exact(Yf4n s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Y9K frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YsZ in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcT in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(Yf2L s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as(_ & Out);exact Out.
Qed.

Theorem YgpR {F}(s t:state 64 F)hp outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YyN s hp outer key ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yv src) ->
Yas src=32 ->YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top row,(row=outer /\top=hp \/exists nodes order,row=relocated_row outer hp nodes order /\Yo t top /\aligned 3 top) /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width(ns & next & N & End & Rows)Run.
assert(Old:YgQ s(Yv outer)bits(YfM(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r & In & Ptr & Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:YfM(src::prior)(Yv src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Key|[High EndKey]].
{ exact(YdN2 s t hp outer src prior key ret Ready H Al Fit Key M T K V Width
(ex_intro _ ns(ex_intro _ next(conj N(conj End Rows))))Run). }
destruct(YlH8 s t hp outer key(Yv src)ret(YfM(src::prior))
Ready H Al Fit High EndKey M T K V New Old Run)as([R|(nodes & order & top & P & A & R)] & Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(YaBL t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(YaBL t top _ _ R Post).
Qed.
End Qc0X.

Module Qcup.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qbcj QbGH QT QU QaD QbNR QQ Qim QF6 Qbf QN Qaq Qar Qad QeE Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YcYg {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
YyN s hp outer key ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
Yas row=Yas outer /\YaM t top row /\(forall b n,w2n b+n<=w2n hp ->Yat(fun c len=>c=b /\len=n)outer ->Yat(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YS b n log YH ->
Yat(fun c len=>c=b /\len=n)outer ->YA b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away[Q|[High End]]M T K V Run.
- exact(Yb1U s t hp log outer key value ret Row H Fit Bound J Cap Away Q M T K V Run).
- exact(Yg2I s t hp log outer key value ret Row H Fit Bound J Cap Away High End M T K V Run).
Qed.

Theorem YgpO {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
YyN s hp outer key ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
Yas row=Yas outer /\YaM t top row /\
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)outer ->
YaM t top peer /\Yat(YV peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(YcYg s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
as(top & row & P & A & Size & Id & Width & Done & Sep & Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,YV peer b n ->Yat(fun c len=>c=b /\len=n)outer).
{ intros b n Seg c len d k[-> ->]D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Yqf t hp top peer);[|exact(proj1 Size)].
apply(Yed s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);destruct(Ycu s hp _ _ _ _ Rep Base Wide b n Seg)as(Low & Len & High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold YS in *;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(Yil s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qcup.

Module QdvY.
Import Parameters.
Import alignment.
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
Import Qc0X Qbcj Qcup QY QT QU QcD QZ Qr3 QaD Qu7 QaiB QrK QFW QQ QH4 QD5 Qab QJ Qac QaXO QEF QaHq Qim QF6 QaG QN QlE Qaq Qar QhU Qx2 QbhU QBY QaIl Qad QeE Qcd Qcr5 QbJv QaYG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YjIG {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun c len=>c=log /\len=YH)outer ->
(YyN s hp outer key) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")ptr ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yv outer) ->YS b n log YH ->
evaluate(Ybls,s)=(None,t) ->forall x,YA b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(YaCy s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YyN en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(Yd5(Yl en)(Yv outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YcYg en fin hp log outer key ptr rv(YhL s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yl t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YafM s hp outer b n Row Older)Cell).
- change(memory(Yl en)x=memory s x);rewrite Entry;reflexivity.
Qed.

Theorem YjID {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->YcS s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
owns log YH ->
(YyN s hp outer key) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yv outer) ->YS b n log YH ->
evaluate(Yo3,s)=(None,t) ->forall x,YA b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,YV outer b n ->YA b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(Yil s hp outer base len Row Seg);unfold YA in Cell;lia. }
assert(Q:YyN mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Z|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yat(fun b n=>b=log /\n=YH)outer).
{ intros base len c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(YjIG mid t next log outer hp key b n
(Yqf mid hp next outer(Yed s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold YA in Cell;lia.
Qed.

Theorem YjIw {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(YyN s hp outer key) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yv src) ->
Yas src=32 ->YgQ s(Yv outer)bits(YfM prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+YH<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
Ykv s log(w2n n)hp outer ->YzD(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\Ykv t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=Yaa hp(n2w(Yas outer))).
destruct(Ybl9 _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;[left;lia|lia]. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YyN en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YgpR en fin next outer src prior key rv(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow)Q Me Te Ke Ve W(YUS s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top /\Yv r=Yv outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold Yo in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(YhL fin t top r Frame);exact(Yqf fin stop top r Ready(proj1 Order))|].
split;[change(YgQ(Yl t)(Yv r)bits(YfM(src::prior)));rewrite Frame;exact Own|].
split;[change(YTl(Yl t)r(src::prior));rewrite Frame;exact Index|].
pose proof(YeC1 _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:YaZj next outer top r).
{ destruct Form as[(-> & _)|(ns & ord & -> & _)].
- unfold YaZj;repeat split;intros;auto;lia.
- apply(YdRn fin next outer top ns ord(Yqf fin stop top _ Ready(proj1 Order)));lia. }
apply(YJ7 t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(Yc6g next outer top r k Line)|exact Keys].
Qed.

Theorem YjIE {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->Ym1 s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
(YyN s hp outer addr) ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
Ykv s log(w2n n)hp outer ->
forall next row fresh,Yo t next ->YaM t next row ->Yv row=Yv outer ->Yv fresh=hp ->Yas fresh=32 ->
Ykv t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(Ydbb s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YA b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yil s hp outer _ _ R S);unfold YA in Cell;lia. }
assert(Re:YaM en top outer)by(exact(Yqf en hp top outer(Yed s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:Ykv en log(w2n n)top outer).
{ apply(YJ7 s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(Y5L hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold Yj;apply Old;destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite Yq by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:YyN en top outer addr).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left|right].
- unfold Yd5,Yj in *;rewrite(Seg(Yv outer)88);[exact Z|left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(YjIw en fin top log outer fresh rows addr n rv Re H ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)J Cap
(YHK s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V)FW
(YUS s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia)N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:Yo fin next)by(change(Yo(Yl fin)next);rewrite <-Exit;exact Nt).
unfold Yo in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(Y4e t next next target row(proj1(YhL fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(Ykv(Yl t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End QdvY.

Module QdvZ.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import panProps.
Import QaB Qbcj QbS2 Qcti QbGH Qcth QeH Qah QU QcD Qba QaD Qu7 Qbi Qbzw QQ QJ QaHq QNM QaG QN Qaq Qar Qx2 QCw QBY QGf Qad Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YjIu {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YyN s hp target key ->
Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(Yo3,s)=(None,t) ->
exists top row src,Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
Yv src=hp /\Yas src=32 /\YaM t top src /\Yd5 t(Yv src) /\
Ya t(strlit "inner")(Yv src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
YcS t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yv src<>Yv q) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.

destruct Q as[Q|[High End]].
- exact(YbLf s t hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run).
- exact(YdVG s t hp log target key owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log Run).
Qed.

Theorem YjIr {F}(s t:state 64 F)tx hp log buf r prior addr key ret:
88<=w2n log ->mapped s ->Ym1 s tx hp log buf r prior ->
Ya s(strlit "outer")(Yv r) ->Ya s(strlit "addr")addr ->
YyN s hp r addr ->Ya s(strlit "key")key ->
eval s YCp=Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
YzD Yqn s log.
Proof.
intros Low M Dir T K Query KV Guard Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached Yqn s(update_body writer)x ->
reached Yo3 s(update_body writer)x \/ reached YGT u(update_body writer)x).
{ intros writer x At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as <- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YdJy s u tx hp log buf r prior addr M Dir T K Sel)as((Sets & Dels) & Loc).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(YAV s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun(b:word 64)(n:N)=>b=log /\n=YH).
assert(G:YcS s hp P[r]).
{ split;[intros q[<-|[]];exact(conj(proj1 R)(YHK s hp log r R L))|intros q p[<-|[]][<-|[]];congruence]. }

destruct(YjIu s u hp log r addr P[]M H Base Al Fit J Cap R Query T K G
ltac:(intros q I;inversion I)ltac:(intros c len[-> ->];change YH with 16777216 in *;lia)
(conj eq_refl eq_refl)Sel)
as(top & row & src & Ptr & _ & Grow & _ & _ & Created & _ & Ready & _ & Name & _).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(Yfhd u t log top src key ret(YP _ _ _ _ Sel M)Ptr(proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)ltac:(rewrite Created;lia)Tail)as(VS & VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End QdvZ.

Module Qc0Y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qbx Qc0X Qbcj Qcup QY QT QU QaMR QcD QZ Qr3 QaD QaiB QaI QQ QH4 QD5 Qab QJ Qac Qie Qbs Qim QF6 Qbf QaG QN QlE Qaq Qar QhU QLc QBY Qad QeE Qcd QaYG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Permutation.
Import lemmas.
Theorem YjIo {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(YyN s hp outer key) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yv src) ->
Yas src=32 ->YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(YWF _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YyN en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YgpR en fin next outer src prior key rv(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow)Q Me Te Ke Ve W(YUS s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(Order:w2n stop<=w2n top /\Yv r=Yv outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold Yo in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(YhL fin t top r Frame);exact(Yqf fin stop top r Ready(proj1 Order))|].
change(YgQ(Yl t)(Yv r)bits(YfM(src::prior)) /\YTl(Yl t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.

Theorem YjIy {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(YyN s hp outer key) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yv src) ->
YaM s hp src ->Yd5 s(Yv src) ->Yat(YV src)outer ->
Yat(fun b n=>b=log /\n=YH)src ->w2n log+YH<=w2n hp ->
Yas src=32 ->YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Ybls,s)=(None,t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\
Yas row=Yas outer /\YaM t top src /\Yd5 t(Yv src) /\
Yat(fun b n=>b=log /\n=YH)row /\Yat(YV row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YaCy s t outer(Yv src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YyN en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(Yd5(Yl en)(Yv outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YjIo en fin hp log outer src prior key rv(YhL s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve W
ltac:(change(YgQ(Yl en)(Yv outer)bits(YfM prior));rewrite Entry;exact Owned)Body)
as(top & row & P & A & Size & Id & R & O & I).
destruct(YcYg en fin hp log outer key(Yv src)rv(YhL s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & Width & Shape & Sep & Keep).
assert(Eq:target=row)by exact(Y4e fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,YV src b n ->YA b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(Yil s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);pose proof(Ycu s hp _ _ _ _ Rep Base Wide b n S)as(Low & Len & High).
change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold YS in *;lia.
- intros c len d size[-> ->]D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Linked:YaM t top src)by exact(Yqf t hp top src(Yed s t hp src Peer D B Words)(proj1 Size)).
assert(Z:Yd5 t(Yv src)).
{ unfold Yd5,Yj in *;rewrite(Words(Yv src)88);[exact Empty|left;auto|].
pose proof(Yil s hp src(Yv src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(YhL fin t top row Exit R)_)))).
split;[change(YgQ(Yl t)(Yv row)bits(YfM(src::prior)));rewrite Exit;exact O|].
split;[change(YTl(Yl t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log YH LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:Yat(fun d k=>d=c /\k=len)row).
{ apply Sep;[pose proof(Yil s hp src c len Peer Sseg);lia|].
intros d k y size[-> ->]Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold YS in *;lia.
Qed.

Theorem YjIx {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(YyN s hp outer key) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yv src) ->
YaM s hp src ->Yd5 s(Yv src) ->Yat(YV src)outer ->
Yat(fun b n=>b=log /\n=YH)src ->w2n log+YH<=w2n hp ->
Yas src=32 ->YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Ybls,s)=(None,t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\
Yas row=Yas outer /\YaM t top src /\Yd5 t(Yv src) /\
Yat(fun b n=>b=log /\n=YH)row /\Yat(YV row)src /\
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)outer ->YaM t top peer /\Yat(YV peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YaCy s t outer(Yv src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YyN en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(Yd5(Yl en)(Yv outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YjIy s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(YgpO en fin hp log outer key(Yv src)rv(YhL s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Shape & Peers).
assert(Frame:Yl fin=Yl t)by exact(eq_sym Exit).
assert(Top:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Hp).
unfold Yo in Top,P;rewrite P in Top;injection Top as <-.
assert(Eq:target=row)by exact(Y4e t top top target row(proj1(YhL fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(YhL s en hp peer Entry Before)Away Disj)as(Done & Sep).
exact(conj(YhL fin t top peer Exit Done)Sep).
Qed.

Theorem YeJZ {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->YcS s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
owns log YH ->
(YyN s hp outer key) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->
YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Yo3,s)=(None,t) ->
exists top row src,Yv src=hp /\Yas src=32 /\Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\Yas row=Yas outer /\YaM t top src /\Yd5 t(Yv src) /\
Yat(fun b n=>b=log /\n=YH)row /\Yat(fun b n=>b=log /\n=YH)src /\Yat(YV row)src /\
Ya t(strlit "inner")(Yv src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)outer ->YaM t top peer /\Yat(YV peer)row /\Yat(YV peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,YV outer b n ->YA b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(Yil s hp outer b n Row Seg);unfold YA in Cell;lia. }
assert(Q:YyN mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Z|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yat(fun b n=>b=log /\n=YH)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yat(fun b n=>b=log /\n=YH)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yaj mid(Yv src)24(n2w 0))by(rewrite Addr;exact(YcsT s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YbqZ mid next src Ready Z)as(Src & Empty & _).
assert(Apart:Yat(YV src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(YjIx mid t next log outer src prior key
(Yqf mid hp next outer(Yed s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(YUS s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair & Remain).
destruct(YcW mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:YaM mid next peer).
{ apply(Yqf mid hp next peer);[|lia];apply(Yed s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(Yil s hp peer b n Before Seg);unfold YA in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End & SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(Yil s hp peer b n Before Bs).
pose proof(Yc1 mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qc0Y.

Module Qc0Z.
Import Parameters.
Import alignment.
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
Import QaB Qb3p QdvY Qbcj QdvZ Qc0Y QbaY QaOG QeH QY Qah QU QZ Qr3 QaD Qu7 QaWM Qj8 QCH QBQ QaI QQ Qaoq Qth QJ QEF QapY QaHq Qim QBf Qaa QaG QaR QN Qaq Qar Qx2 QaLd QCw Qbrf Qbrg Qbrh QBY Qbpf QcEY QGf Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YjIF {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
YwZ s log(w2n n)outer rows ->Ykv s log(w2n n)hp outer ->YUH s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(Yv outer) ->YS tx 72 log YH ->w2n buf+128<=w2n hp ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->YyN s hp outer addr ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
exists fresh,Yv fresh=hp /\Yas fresh=32 /\Ya t(strlit "inner")hp /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC /\
YM3 t tx hp log buf(Yv outer)(fresh::rows)(w2n n+1) /\
YrX t log(w2n n+1)(Yvx t tx(Yv outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & _);pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YHK s hp log outer Row L)as Away;set(P:=fun(b:word 64)(n:N)=>b=log /\n=YH).
assert(G:YcS s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 Row)Away)|intros r q[<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YeJZ s t hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)
Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,YA tx 72 x ->memory t x=memory s x).
{ exact(YjID s t hp log outer addr P[]tx 72 Base Al G ltac:(intros c len[-> ->];lia)
Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->Yaj s tx off tab ->Yaj t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yao _ _(proj1 message_transaction_pointer) (Yo3,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Jf) (Yo3,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Cf) (Yo3,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:Ym1 t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(YhbG s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(Yhcb s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt & Room & Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite <-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+ exact(Yhcd s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+ exact(YjIE s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(Yhcc s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.

Theorem YjIH {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
YwZ s log(w2n n)outer rows ->Ykv s log(w2n n)hp outer ->YUH s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(Yv outer) ->YS tx 72 log YH ->w2n buf+128<=w2n hp ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->YyN s hp outer addr ->
Ya s(strlit "key")key ->eval s YCp=Some(ValWord(n2w 1)) ->
YzD Yqn s log ->evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists fresh,Yv fresh=hp /\Yas fresh=32 /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=YbC /\
YM3 t tx hp log buf(Yv outer)(fresh::rows)(w2n n+2) /\
YrX t log(w2n n+2)(Yvx t tx(Yv outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Rsel:reached Yqn s YzI s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached Yqn s YGT u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached Yqn s Yo3 s).
{ pose proof(branch_run YCp Yo3(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))s(n2w 1)Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached Yqn s q st ->YzD q st log).
{ destruct Updates as(Sets & Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply Yn;eassumption. }
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YjIF s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query(Sub _ _ Rmiss)Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:YfM srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun(b:word 64)(n:N)=>b=log /\n=YH).
assert(G:YcS s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)(YHK s hp log outer R L))|intros r q[<-|[]][<-|[]];congruence]. }
destruct(YeJZ s u hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)
as(_ & _ & created & Created & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _ & _ & _ & _ & Loc & _).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(YbC)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:YrX u log(w2n n+1)(Yvx u tx(Yv row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite <-Next in Actual,Pu,Ku,Iu.
destruct(Yfbp u t tx mid log buf row srcs(n+n2w 1)%w src key ret(YP _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold Ya;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt & Room2 & (stop & out & last & Reg' & More & Id' & D' & P' & K' & I') & Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj(eq_trans Id' Id)(conj D'(conj _(conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite <-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.

Theorem YeJ1 {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:
mapped s ->YZ s bs tx msg fence first owns ->
YEU s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists last sources,FLOOKUP(globals t)journal_key=Some(ValWord last) /\w2n last<=YbC /\
YM3 t tx floor log kb address sources(w2n last) /\
YrX t log(w2n last)(Yvx t tx address sources) /\YPF lo sources /\
((w2n last=w2n count+1 /\sources=registry) \/
(w2n last=w2n count+2 /\exists fresh,Yv fresh=hp /\Yas fresh=32 /\sources=fresh::registry)).
Proof.
intros M Tables(N0 & Grow & Id & Live & Targets & Ptr & Keys & Inner & Low & Cover & Choice)
L After Older Buf Hp Addr K Table Query Run.
subst address.
assert(Inc:forall n:word 64,w2n n<YbC ->w2n(n+n2w 1)%w=w2n n+1).
{ intros n I;apply Yq;change(dimword 64)with 18446744073709551616;unfold YbC in I;lia. }
assert(Weaken:forall rs n,YM3 t tx hp log kb(Yv outer)rs n ->
YM3 t tx floor log kb(Yv outer)rs n).
{ intros rs n(top & row & members & Eq & G & Rest).
exists top,row,members;exact(conj Eq(conj(N.le_trans _ _ _ Grow G)Rest)). }
pose proof Live as(_ & _ & _ & Al & _ & _ & _ & _ & (_ & _ & Each & _) & _).
destruct Choice as[Miss|(src & I & _ & Pair)].
- pose proof Tables as(top & _ & _ & _ & H & _ & _ & _ & Tx & Fst & Msg & Bound & _).
pose proof Live as(_ & _ & _ & _ & H0 & _).
unfold Yo in H,H0;rewrite H0 in H;injection H as <-.
assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(YjIr s t tx hp log kb outer registry target kb ret L M Live Table Addr Q K Miss Run)as Updates.
destruct(YjIH s t bs tx hp log kb outer registry msg fence first owns count target kb ret
M Tables Live Targets Ptr Keys Inner N0 L ltac:(lia)Older(or_intror After)ltac:(lia)Table Addr Q K Miss Updates Run)
as(fresh & A & Width & C & Cap & Dir & Last).
exists((count+n2w 1)+n2w 1)%w,(fresh::registry);split;[exact C|].
rewrite !Inc by(try rewrite Inc by lia;lia).
replace(w2n count+1+1)with(w2n count+2)by lia.
refine(conj Cap(conj(Weaken _ _ Dir)(conj Last(conj _ _)))).
+ apply YgDN;[exact Low|now rewrite A].
+ right;split;[reflexivity|exists fresh;auto].
- destruct(Each src I)as(Tr & Earlier & Floor & _).
pose proof Live as(_ & _ & _ & _ & Ptr0 & Fit & J & Capacity & _).
pose proof(Yco3 s t log hp src kb ret M Ptr0 Fit J Capacity Tr Pair K Floor Run)as Updates.
destruct(YcCJ s t tx hp log kb outer registry count src kb ret M Live I Targets Ptr Keys Inner
N0 L ltac:(lia) (or_intror After)Pair K(YaqY s hp kb src Al Tr Earlier)Updates Run)
as(C & Cap & Dir & Last).
exists(count+n2w 1)%w,registry;split;[exact C|].
rewrite Inc by exact Cap.
refine(conj _(conj(Weaken _ _ Dir)(conj Last(conj Low _))));[lia|left;auto].
Qed.
End Qc0Z.

Module Qdv0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import QbXW Qciw Qbcj Qcup QY QT QU QcD QLt QJ7 QZ QaD QrK QFW Qj8 QQ Qab QJ Qac QbW QEF QbSx QNM QF6 QN Qaq Qar QhU Qx2 Qad QeE Qcd Qcr6 QbJv Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation js:=(Yh guestFn_jset).

Theorem YjIp {F}(s t:state 64 F)hp tx log n target key val ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n(Yv target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
YaM s hp target ->YyN s hp target key ->
Ya s(strlit "t")(Yv target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
Yte s tx log ->Yask s hp tx target ->
evaluate(js,s)=(Some(panSem.Return ret),t) ->Yte t tx log /\
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
Proof.
intros M H Al Fit Low After Before J Cap Count Tr Q T K V Owners Sep Run.
pose proof(YAV s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Bound:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YHK s hp log target Tr ltac:(lia))as Away.
pose proof(YdTX s log hp target M H Fit J Cap Tr T ltac:(lia))as U.
destruct(Yb9o s t hp log n _ ret M H Fit Bound J Cap Count T Run)as(Nt & Room).
destruct(Ybl9 js s s t hp log target key val ret Tr M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & j & At & SetRun & Exit & _ & _ & _ & _ & _ & Span & _ & Names & _).
set(next:=Yaa hp(n2w(Yas target)))in *.
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(YF6(w2n next)en fin _(path_mapped _ _ _ _ M At)
ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
assert(Ht:Yo t top)by(change(Yo(Yl t)top);rewrite Exit;exact Pt).
destruct(YcYg s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(_top & _row & _ & _ & _ & _ & _ & _ & _ & Keep).
assert(Tx:Yat(fun b len=>b=tx /\ len=72)target).
{ pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _).
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
intros b len c k[-> ->]Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia. }
destruct(YgpO s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(stop & row & Ps & _ & _ & _ & _ & _ & Peers).
unfold Yo in Ps;rewrite Ht in Ps;injection Ps as <-.
assert(TxKeep:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Size;unfold Yj;rewrite(Keep tx 72);[reflexivity|lia|lia|lia|right;exact After|exact Tx|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact TxKeep].
intros endhp last Hp C off I.
unfold Yo in Hp;rewrite Ht in Hp;injection Hp as <-.
rewrite Nt in C;injection C as <-.
destruct(Owners hp n H Count off I)as(peer & Slot & Ready & Gap & Hist).
exists peer;split.
- rewrite TxKeep;[exact Slot|cbn in I;intuition lia].
- split;[exact(proj1(Peers peer Ready Gap(Sep off peer I Slot Ready)))|split;[exact Gap|]].
pose proof(YdB7 js s s t hp log n ret target peer Tr M H Fit ltac:(lia)
J Cap Count T Ready Al Hist Low U M(reached_root _ _)Run)as Keys.
assert(Inc:w2n(n+n2w 1)%w=w2n n+1).
{ apply Yq;change(dimword 64)with 18446744073709551616;unfold YbC in Room;lia. }
rewrite Inc;apply(YJ7 t t log(w2n n+1)(w2n n+1)next top peer peer(N.le_refl _)eq_refl);
[reflexivity|intros k Reg;exact(Y5L next peer k top Reg More)|exact Keys].
Qed.
Theorem YjIv {F}(s en fin t:state 64 F)hp top tx log n target key val ret:
Yo s hp ->88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n(Yv target) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbC ->
YaM s hp target ->YyN s hp target key ->
Yte s tx log ->Yask s hp tx target ->
mapped en ->Yo en top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals en)journal_key=Some(ValWord n) ->
memaddrs en=memaddrs s ->be en=be s ->(forall a,w2n a+8<=w2n hp ->memory en a=memory s a) ->
Ya en(strlit "t")(Yv target) ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->
evaluate(js,en)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->Yte t tx log /\
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
Proof.
intros H Low After Before Count Room Tr Q Owners Sep M P A Grow J Cap N D B Old T K V Run Exit.
assert(Row:forall r,YaM s hp r ->YaM en top r).
{ intros r R;apply(Yqf en hp top r);[apply(Yed s en hp r R D B)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp r b len R Seg);unfold YA in W;lia. }
pose proof(YAV s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Tx:forall o,o+8<=72 ->Yj en tx o=Yj s tx o).
{ intros o Bound;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(O:Yte en tx log).
{ apply(YaCN s en tx log hp n top n H Count(N.le_refl _)Owners P(proj1 Grow)N D B).
- intros off r I Slot R b len x Seg W;apply Old;pose proof(YAV s hp r b len R Seg);unfold YA in W;lia.
- exact Tx.
- intros i o Lt Off;unfold Yj;apply Old.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
destruct Off;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(S:Yask en top tx target).
{ intros off peer I Slot R.
destruct(Owners hp n H Count off I)as(q & OldSlot & Ready & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
rewrite <-(Ya6 en top top q peer(proj1(Row q Ready))(proj1 R)Eq).
exact(Sep off q I OldSlot Ready). }
assert(Qe:YyN en top target key).
{ destruct Q as[Q|High];[left|right;exact High].
destruct Q as[Z|(Alloc & Fit & Apart)].
- left;unfold Yd5,Yj;rewrite Old;[exact Z|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(YjIp en fin top tx log n target key val ret M P A(proj2 Grow)Low After Before J Cap N(Row target Tr)Qe T K V O S Run)as(Done & Keep).
split.
2:{ intros o Size;change(Yj(Yl t)tx o=Yj s tx o);rewrite Exit;exact(eq_trans(Keep o Size)(Tx o Size)). }
intros endhp last Hp C off I.
assert(Pf:Yo fin endhp)by(change(Yo(Yl fin)endhp);rewrite <-Exit;exact Hp).
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord last))by(rewrite <-(f_equal(@globals 64 F)Exit:globals t=globals fin);exact C).
destruct(Done endhp last Pf Cf off I)as(r & Slot & R & Gap & Hist).
exists r;split;[change(Yj(Yl t)tx off=Word(Yv r));rewrite Exit;exact Slot|].
split;[exact(YhL fin t endhp r Exit R)|].
split;[exact Gap|change(Ykv(Yl t)log(w2n last)endhp r);rewrite Exit;exact Hist].
Qed.
End Qdv0.

Module Qc00.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaB Qciw Qbcj Qdv0 Qc0Y Qcti QbaY QaOG QcZg QeH Qah QU QLb QJ7 QEb Qp7 Qba QaD Qu7 QaWM Qj8 QQ QbN Qac QbW QEF QbSx QaAO QNM QaG QN Qar Qx2 QCw QbhU QBY Qad Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YjIs {F}(s t:state 64 F)tx hp log buf r prior addr key n ret:
mapped s ->Ym1 s tx hp log buf r prior ->
88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n(Yv r) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
Yte s tx log ->Yask s hp tx r ->
Ya s(strlit "outer")(Yv r) ->Ya s(strlit "addr")addr ->
YyN s hp r addr ->Ya s(strlit "key")key ->
eval s YCp=Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
Yte t tx log.
Proof.
intros M Dir Low After Before Count Owners Sep T K Query KV Guard Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YdJy s u tx hp log buf r prior addr M Dir T K Sel)as(Updates & Loc).
destruct(Ydbb s u tx hp log buf r prior n addr M Dir Count Low T K Updates Sel)
as(en & fin & h & rv & Me & _ & Ev & Exit & He & Ae & Span & Je & Ce & CountE & Room & Tab & Key & Val & _ & Dom & Byte & Old).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
destruct(YjIv s en fin u hp h tx log n r addr hp rv H Low After Before Count ltac:(lia)
R Query Owners Sep Me He Ae ltac:(lia)Je Ce CountE Dom Byte Old Tab Key Val Ev Exit)as(Ou & Tx).
destruct(Yb9o en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je Ce CountE Tab Ev)as(Cf & _).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(n+n2w 1)%w)).
{ rewrite(f_equal(@globals 64 F)Exit:globals u=globals fin);exact Cf. }
pose proof(YAV s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun(b:word 64)(n:N)=>b=log /\n=YH).
assert(G:YcS s hp P[r]).
{ split;[intros q[<-|[]];exact(conj(proj1 R)(YHK s hp log r R L))|intros q p[<-|[]][<-|[]];congruence]. }
destruct(YeJZ s u hp log r prior addr P[]Base Al G ltac:(intros c len[-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & Empty & _ & _ & _ & Name & _ & Peers).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf0).
assert(Su:Yask u top tx src).
{ intros off peer I Slot Tr.
destruct(Owners hp n H Count off I)as(q & OldSlot & ReadyQ & Gap & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
destruct(Peers q ReadyQ Gap(Sep off q I OldSlot ReadyQ))as(Qu & _ & Apart).
rewrite <-(Ya6 u top top q peer(proj1 Qu)(proj1 Tr)Eq);exact Apart. }
exact(Yd30 u t top tx log(n+n2w 1)%w src key ret(YP _ _ _ _ Sel M)Ptr(proj2 Grow)
Low After ltac:(rewrite Created;lia)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf0 eq_refl);exact Cap)
Cu Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Ou Su Tail).
Qed.
Theorem YeJ0 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
Yte t tx log.
Proof.
intros M(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & _ & _ & _ & Inner & _ & Cover & Choice)Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & _ & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Sep:Yask s hp tx outer).
{ intros off peer Io Cell R.
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
apply(proj2 Gr outer peer);[apply List.in_or_app;right;exact InO|apply List.in_or_app;right;exact Ip|].
exact(fun E=>Apart off peer Io Cell(eq_sym E)). }
assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
exact(YjIs s t tx hp log kb outer registry target kb count ret M Live Low After Before Count Owners Sep Table Addr Q K Miss Run).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++(old++fresh)++warm))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
assert(Sep:Yask s hp tx r).
{ intros off peer Io Cell R.
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
exact(proj2 Gr r peer Iq' (List.in_or_app _ _ _(or_intror Ip)) (Ne r peer Iq Ip)). }
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv r))s)in *.
assert(T:Ya u(strlit "inner")(Yv r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Ou:Yte u tx log).
{ intros p j Hp C off Io;destruct(Owners p j Hp C off Io)as(peer & Cell & R & Gap & Hist).
exists peer;split;[exact Cell|split;[exact(YhL s u p peer eq_refl R)|split;[exact Gap|]]].
change(Ykv(Yl u)log(w2n j)p peer);exact Hist. }
assert(Su:Yask u hp tx r).
{ intros off peer Io Cell R;exact(Sep off peer Io Cell(YhL u s hp peer eq_refl R)). }
exact(Yd30 u t hp tx log count r kb ret M H Fit Low After(proj1(Inner r I))J Cap Count
(YhL s u hp r eq_refl Tr)
(Yfbc s u hp r kb eq_refl(YaqY s hp kb r Al Tr Earlier))
T Ku Ou Su Tail).
Qed.
End Qc00.

Module Qc01.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA Qbnm Qb3p Qbcj QbKi Qa9F QbaY QaOG QU QzN QJB QLb Qp7 QZ QaD QaWM Qj8 QQ QbW Qbf QaG QaR QN Qar QCw Qbpf Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem YgpS {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists next,(YtL t bs pl rows n bo arr tx log builder msg fence first next /\YZ t bs tx msg fence first X /\(forall q,List.In q next ->Yat X q)) /\
(forall r,List.In r items ->exists q,List.In q next /\Yv q=Yv r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\Yv q=hp).
Proof.
intros RX Away RMt M(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(Yb81 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>YR bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YcsM s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(YbOj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(src::items)(row::rest)
X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))_ _ _).
+ intros b len U;destruct(Bounds b len(or_intror U));lia.
+ apply(Ywe t stop owns(src::row::(items++rest)));[|exact Gt].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(Yv q=Yv outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply Yrl;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B & _ & Wide & Rep).
pose proof(Ycu s hp _ _ _ _ Rep B Wide(Yv m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YQX r items).
assert(Group:YcS s hp owns(r::(rest++active))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(Yrl _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yv r<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(YbOj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(row::rest)active
X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))Gt _ _).
* intros b len U;destruct(Bounds b len(or_intror U));lia.
* intros m Im;exists m;auto.
* intros a m[<-|Ia]Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(Yrl _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(Yv a=Yv r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply Yrl;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(Yco3 s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I)))))Run)as Updates.
destruct(YcCJ s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After)Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite Yq in Two by(change(dimword 64)with 18446744073709551616;unfold YbC in Room;lia);lia.
Qed.
End Qc01.

Module Qdv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QjB Qh0 QdvX Qc0Z Qbcj Qc00 Qc01 QaAn Qtj QaOG Q8u Qas QU Qp7 Qr3 QaD QQ QaR Qar QCw.
Open Scope N_scope.


Theorem YjIB {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->Ygj bs pl bo tx log msg fence items item ->
mapped s ->G s ->YEU s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
G t ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
G t /\exists next,Ybs t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
Yb7 t ws bs /\YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(YjIz s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & Saved) & Old & New).
pose proof(YeJ0 s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YeJ1 s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs))State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,YfM registry p ->exists q,List.In q next /\Yv q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p(src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.

Theorem YjIC {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count X:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
mapped s ->G s ->YEU s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
G t ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YZ t bs tx msg fence first X /\exists next,Ybs t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
(forall q,List.In q next ->Yat X q).
Proof.
intros G builder RX Sep M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(YgpS s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & RT & Saved) & Old & New).
pose proof(YeJ0 s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YeJ1 s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs))State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,YfM registry p ->exists q,List.In q next /\Yv q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p(src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qdv1.

Module Qcjb.
Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import QJf QjB Qcum Qh0 Qbcj Qdv1 QvN Qtj Qb9 Qpa Qctk QbOK QcHQ Qctm QaOG QCE Q8u Qas QY QT QU Qan Qp7 Qnl QaD QQ Qsk Qn5 Qai QJ Qcn QeR QbW QaR QN Qar QG QCw QaO Qad Qbm QaT QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YcWL {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YEU s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n msg+176<=lo ->YcL bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->G t /\ (w2n target<=w2n log \/YyN s hp outer target).
Proof.
intros builder G M Gs Rows Selected PL Before After O BA Low Above[Early|Hi]A K T Update.
- split;[|left;lia].
exact(Yecp head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above ltac:(lia)A K T Update).
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & _) & _).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(proj1 Lay)as H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
set(active:=(old++fresh)++warm).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(SizeOuter:Yas outer=20).
{ destruct(Ybg _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yv outer=Yv q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yv q))in Sq;congruence).
rewrite(Ya6 s hp hp outer q(proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
split.
+ refine(YgJp head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above _ A K T Update).
left;rewrite SizeOuter;exact Hi.
+ right;right;rewrite SizeOuter;exact Hi.
Qed.

Theorem Yg44 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->YcL bs target ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
Yba start ws ->Yb7 y ws bs ->
YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\Yb7 z ws bs /\
YbB z ws item kb bs pl rows n bo arr tx log builder msg fence first /\Ygj bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\YeJ y bs target).
{ destruct Position as[Early|Hi].
- exact(YaCh y bs pl rows n bo arr tx log builder msg fence first target
(Ypw y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(Yg9C input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(YcWL head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold Yo in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(YjIB head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T(fun _=>Query)Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(YnS fin z ws bs Frame Pf)|].
split;[exact(YcD fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(YcK fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
Theorem Yk8G input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->YcL bs target ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
YZ y bs tx msg fence first X ->(forall q,List.In q L ->Yat X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
YZ z bs tx msg fence first X /\exists next,R z next /\(forall q,List.In q next ->Yat X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\YeJ y bs target).
{ destruct Position as[Early|Hi].
- exact(YaCh y bs pl rows n bo arr tx log builder msg fence first target
(Ypw y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(Ye9M input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(YcWL head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold Yo in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(YjIC head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X
(Save X RY)Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T(fun _=>Query)Update Gf We)
as(RF & next & Wf & Apart).
split;[exact(Ya1 fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(YcK fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qcjb.

Module QbOW.
Import QaQ5.
Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import QbC8 QJf Q3j QjB QaLP Qh0 Qan5 QPb QaAn QvN Qtj QaZ5 Q84 QaW1 Qcun Qpa Qbez Q8L QbTa QaBX QaFS QaCn Qa4k QCE Q8u QbJU Quw QaV5 QbJ2 Qas QY QT QsA Qce Qt5 Qan Qp7 Qap Qij Qnl QaD QBT QdN QQ Qa6 Qab Qai Qao QJ Qcn QeR QbW Qaa QaG QN Qa3 QG Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).


Lemma Yb2W {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbS s bs tx ->YcL bs target ->Ygi s bs target.
Proof.
intros R Reads Pos.
pose proof R as(hp & _ & _ & _ & H & Al & _).
destruct(Ybn9 s bs target hp H Al(YbgU s bs pl rows n bo arr tx log builder msg fence first target R(proj2 Reads)Pos))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(Ya6 s h h0 r r0(proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
Qed.

Theorem YcWM input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
YcL bs target ->YfO h tx ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
G h ->R h items ->
YbS h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YJ site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\YbS x0 bs tx /\
Yb7 x0 ws bs /\exists next,
YbB x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>Yb7 u ws bs /\exists next,
YbB u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\YbS u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim;lia. }

refine(Ycbz h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Time At0 Here0).
- intros x y Eq(Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(YdD x y bs tx Eq Ix)
(conj(YnS x y ws bs Eq Px) (ex_intro _ row(conj
(YcD x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx)Sx)))))).
- intros x y Mx Op(Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(YgX x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(Yxj ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(YaLd x y bs pl rows n bo arr tx log builder msg fence first kb
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dm B(or_introl W)).
- intros site f args x p ls rt v z Split At Here(Gx & Rx & Ix & Px & row & Cx & Sx)En Body Bound.
assert(Keep:(G z /\ R z items) /\(YbS x bs tx ->YbS z bs tx) ->C z ->Inv z)
by(intros((A & B) & F)Cz;exact(conj A(conj B(conj(F Ix)Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(YgX x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yuj ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(YaLd x z bs pl rows n bo arr tx log builder msg fence first kb
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia. }
+ destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep(conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(Ya95 head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)L
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcK x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(YgX x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(YcD x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(YakU input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh At Here En Body Bound).
* exact(YdPK input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ pose proof(Yb2W x bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix Position)as Kx.
apply Keep.
2:{ exact(YdPL input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(Ydak input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YbgU h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post(fun _=>CurIx)).
Qed.
End QbOW.

Module Qdv2.
Import QaQ5.
Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import Qbid QayB QJf QjB QaLP Qh0 Qcjb Qan5 QbOW QPb QvN Qtj Q84 QaW1 QbzK Qb9 Qpa QcHR Qbez Q8L Qatz QbTa QaBW QaBX QaFS QaCn QaGe Qa4k QaBG QCE Q8u QbJU QbzI Quw Qiw Qas QY QT QsA Qce Qt5 Qan Qp7 Qap Qij Qnl QaD QaV QBT QdN QQ Qa6 Qab Qai QJ Qcn QeR Qac Qaa QmP QaR QN Qar Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YjwH input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
YcL bs target ->YfO h tx ->w2n log+YH<=w2n bo ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
G h ->R h items ->
YbS h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
YZ h bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
G t /\YZ t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->Yat X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>YZ u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->Yat X q)).
refine(Yapj h t ev Inv r lower M Ev Fr _ _(conj Gh(conj RH(ex_intro _ items(conj Rh Away0))))Run Good Time).
- intros x y Mx Op(Gx & RX & L & Rx & Ax).
split;[exact(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(Yx7 x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)Ax)].
destruct Op as(Gl & Dm & B & W).
refine(Yiz x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx & RX & L & Rx & Ax)En Body Bound.
assert(Keep:(G z /\ R z items) /\(YbS x bs tx ->YbS z bs tx) ->Yb1 x z bs tx msg fence first ->Inv z)
by(intros((A & B) & _)Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(YJG x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(Ya95 head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcK x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(Yblv head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v ltac:(lia)Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcK x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body X(Ya1 x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(YakU input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh At Here En Body Bound).
* exact(proj2(Ybw4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+ assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache Yof u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(YakU input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
apply Keep.
2:{ exact(proj2(Ye4g input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YbgU h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix)). }
destruct(Ydak input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YbgU h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post(fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YTt h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(YcWM input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcK x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(Yg44 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YCn y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)
PL Before After LB BA LF Sponge Nib OriginHead(YdD x y bs tx eq_refl Ix)Position Addr KeyArg Work
(YnS x y ws bs eq_refl P0) (YcD x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(Yk8G input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YCn y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)
PL Before After LB BA LF Sponge Nib OriginHead(YdD x y bs tx eq_refl Ix)Position Addr KeyArg
(Ya1 x y bs tx msg fence first eq_refl X RX)Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(YCn z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qdv2.

Module Qcuq.
Import QaQ5 Qlj.
Import Qcs Qdj.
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

Import extra.
Import Qbid QJf QjB QGw Qh0 QctE Qdv2 Qan5 QbOW QciJ QEj QaAn QvN QaSB Qcal Qtj Qb9 Qpa QaGY Qcam QbOK Q8L Qatz Qcad QaBW QaH3 QaGe Qa4k QaBG QaOG QaYO QaRR QbTb Qcan QCE Q8u QaDt Quw QaC7 Qiw Qas QY QT Qah QR6 Qfq FirstDirectRows QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QuH Qij Qnl QaD QacC QdN QQ Qsk Qn5 Qv3 Q0P Qab Qai Qcf Qaf Qc1 QJ QaW Qcn QeR Qac Qag Qaa Q6C QaR QN Qar Qa3 QdO QG Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Theorem YdEP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YfO s tx ->YbS s bs tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
YqB ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
YcL bs target ->Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
YJz ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
Ya0 t ev rec /\YZ t bs tx msg fence first X /\
exists L,Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
(forall q,List.In q L ->Yat X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>YZ t bs tx msg fence first X /\(forall q,List.In q items ->Yat X q)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\Q L t) /\Ya0 t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(YcB8 Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(Ycz s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(YjS input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yb2W h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (YdD s h bs tx Eq Reads)Position)as QueryH.
destruct(YjwH input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell QueryH Ch Sep Position(proj2(Ygl s h tx msg Eq)Marks)O LowFloor Older Above Packet PW
(YnS s h ws bs Eq Placed)Loc Gh Rh(YdD s h bs tx Eq Reads)Eval Good End
(Ya1 s h bs tx msg fence first Eq X RX)Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(YsX y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

enough(Ya0 y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
YbS x bs tx ->account_key_phase true x tx target /\YeJ x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YaCh x bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdD s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(Ycby h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YabD h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(Ya0p x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(Yalu h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(YTV h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 Mh)At)T Here En)as(-> & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(Yb48 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(YpM x c ev rec eq_refl Px)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+ exact(YcZ9 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Yof u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdD s h bs tx Eq Reads)Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(Ybub input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YdEO input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YnS s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YcCa input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(YnS s h ws bs Eq Placed)Loc(proj2(Ygl s h tx msg Eq)Marks)Gh Rh
(YdD s h bs tx Eq Reads)Eval End At Here)as(Gx & Rx & Ix & _).
destruct(YTt h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcK x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\YeJ c bs target).
{ pose proof(YdD x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YaCh c bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(Ydao input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCn c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(YahU h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(YcAU en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T
(WidthLookup(WidthQuery(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)))Fr
(YpM mid en ev rec Frame(KeepQuery ev rec Fr(YpM x c ev rec eq_refl Px)))Update)as(St & Words).
split;[exact(YpM fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qcuq.

Module Qdv3.
Import QaQ5.
Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import Qbid QJf Q3j QjB QaLP Qh0 Qcjb Qan5 QbOW QPb QaAn QvN Qtj QaZ5 Q84 QaW1 Qcun Qpa Qbez Q8L Qatz QbTa QaBW QaBX QaFS QaCn QaGe Qa4k QaBG QCE Q8u QbJU Quw Qiw Qas QY QT QsA Qce Qt5 Qan Qp7 Qap Qij Qnl QaD QaV QBT QdN QQ Qa6 Qab Qai QJ Qcn QeR Qac Qaa QN Qa3 QG Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YjwG input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
YcL bs target ->YfO h tx ->w2n log+YH<=w2n bo ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
G h ->R h items ->
YbS h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
G t /\exists L,R t L /\Yb7 t ws bs /\exists next,
YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence L next /\YjX pl bs msg next /\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun(u:state 64 HostMemory)L=>Yb7 u ws bs /\exists next,
YbB u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence L next /\YjX pl bs msg next /\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim;lia. }

refine(Yapj h t ev Inv r lower M Ev Fr _ _(conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Good Time).
- intros x y Mx Op(Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(Yx7 x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(YgX x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(Yxj ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx & L & Rx & Px & row & Cx & Sx)En Body Bound.
assert(Keep:(G z /\ R z items) /\(YbS x bs tx ->YbS z bs tx) ->C z items ->Inv z)
by(intros((A & B) & _)Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(YgX x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(Yuj ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(Ya95 head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcK x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(YgX x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(YcD x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(YakU input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh At Here En Body Bound).
* exact(YdPK input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache Yof u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(YakU input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
pose proof(Yb2W x bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix Position)as Kx.
apply Keep.
2:{ exact(YdPL input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(Ydak input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YbgU h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post(fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YTt h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(YcWM input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcK x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(Yg44 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YCn y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)
PL Before After LB BA LF Sponge Nib OriginHead(YdD x y bs tx eq_refl Ix)Position Addr KeyArg Work
(YnS x y ws bs eq_refl P0) (YcD x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(YCn z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qdv3.

Module QcaS.
Import QaQ5 Qlj.
Import Qcs Qdj.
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

Import extra.
Import Qbid Qig QJf Q3j QjB QGw Qh0 QctE Qdv3 Qan5 QbOW QciJ QEj QaAn QvN QaSB Qcal Qtj QaZ5 Qpa QaGY Qcam QbOK Q8L Qatz Qcad QaBW QaH3 QaGe Qa4k QaBG QaOG QaYO QaRR QbTb Qcan QCE Q8u QaDt Quw QaC7 Qiw Qas QY QT Qah QR6 Qfq FirstDirectRows QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QuH Qij Qnl QaD QacC QdN QQ Qsk Qn5 Q0P Qab Qai Qcf Qaf Qc1 QJ QaW Qcn QeR Qac Qag Qaa Q6C QN Qa3 QdO QG Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Theorem YcrD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YfO s tx ->YbS s bs tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
YqB ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
YcL bs target ->Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YJz ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
G t /\Ya0 t ev rec /\exists L,Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
Yb7 t ws bs /\exists next,YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence L next /\YjX pl bs msg next /\
(forall base,Yo s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Yb7 t ws bs /\exists next,YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\(forall base,Yo s base ->cache_carry base cache next)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W(Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\Q L t) /\Ya0 t ev rec).
2:{ destruct Result as((L & Rt & (Gt & Qt)) & St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(YcB8 Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(Ycz s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yb2W h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (YdD s h bs tx Eq Reads)Position)as QueryH.
destruct(YjwG input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell QueryH Ch Sep Position(proj2(Ygl s h tx msg Eq)Marks)O LowFloor Older Above Packet PW
(YnS s h ws bs Eq Placed)Loc Gh Rh(YdD s h bs tx Eq Reads)Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(YgX y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yo;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(Yxj ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

enough(Ya0 y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
YbS x bs tx ->account_key_phase true x tx target /\YeJ x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YaCh x bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdD s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(Ycby h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(Ya0p x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(Yalu head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(YTV h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 Mh)At)T Here En)as(-> & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(Yb48 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(YpM x c ev rec eq_refl Px)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+ exact(YcZ9 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Yof u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdD s h bs tx Eq Reads)Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(Ybub input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YdEO input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YnS s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YcCa input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(YnS s h ws bs Eq Placed)Loc(proj2(Ygl s h tx msg Eq)Marks)Gh Rh
(YdD s h bs tx Eq Reads)Eval End At Here)as(Gx & Rx & Ix & _).
destruct(YTt h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcK x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\YeJ c bs target).
{ pose proof(YdD x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YaCh c bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(Ydao input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCn c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(YahU head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(YcAU en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T
(WidthLookup(WidthQuery(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)))Fr
(YpM mid en ev rec Frame(KeepQuery ev rec Fr(YpM x c ev rec eq_refl Px)))Update)as(St & Words).
split;[exact(YpM fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End QcaS.

Module Qdv4.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbKm QdvW Qcuq QcaS QbGI Qan5 Qa05 QaDB Q1H QaeS QEj QaUz Qart Qaf6 Qtj Q4v QbGT QblB QaH3 Q8u Qvg Quw Qas QL4 QT QR6 QeJ Qan QuV QatP QoU QcK QaK QZ Qf7 QaE QaD Qpb QQ QbS QqM Qai QJ QeR QeX QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Theorem YjwK input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YfO s tx ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yxz s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(Ya94 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:YJz ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0 & Live0 & Safe).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YaQ8 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(YdEP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s ev)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(YDs s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(proj2(Ybuc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YxU s ev rec hp _(Yev s ev rec Full)Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(Y6a s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(YdhN s bs tx msg fence first ev rec tail hp Hp C(Res ev E)_ _ Old))|].
exists(YcJ s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae);destruct(YcrD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exact(YbDs s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E)
(proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.

Theorem Ykwv input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(YjwK input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.

- refine(YieW input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
End Qdv4.

Module QbrG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qyr QXo QTg QQ QjA QN Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.

 
Theorem Yent {F}(s t:state 64 F)(tab okeys onodes oord b ev cursor:word 64)ocap size stride value ret:
Ymt s tab okeys onodes oord ocap size stride ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yo s cursor ->Yj s ev 136=Word tab ->Yj t ev 136=Word tab ->
forall base len,Yef t ev base len ->Yef s ev base len \/w2n cursor<=w2n base.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)M T K V Run.
destruct(YavG cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros Ptr Pub Out base len(d & k & n & o & c & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Out in Sl;injection Sl as <-.
assert(Back:forall pos' next' root' tag',
Y76 t tab keys nodes ord pos' next' root' size stride cap(fun i=>0<w2n i<w2n next')tag' ->
Yef s ev k len).
{ intros pos' next' root' tag' (_ & Head' & Lay' & _).
destruct Post as(_ & Head & Lay & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & Nt & _ & Ot).
exists tab,k,n,o,c;refine(conj Pub(conj _(conj _(conj _(conj _(conj Bound(conj Low(conj eq_refl End)))))))).
- rewrite(proj2 Ks),<-(proj2 Kt);exact K0.
- rewrite(proj2 Ns),<-(proj2 Nt);exact N0.
- rewrite(proj2 Os),<-(proj2 Ot);exact O0.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),<-(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));exact C0. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(YdD3 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
left;exact(Back pos' next' root' tag' Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yc15 s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ left;exact(Back pos next root tag Same).
+ right;destruct Post' as(_ & _ & Lay' & _).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & _).
rewrite(proj2 Kt)in K0;injection K0 as <-.
unfold Yo in Ptr;rewrite Ptr in Hpg;injection Hpg as <-;lia.
Qed.
End QbrG.

Module Qdv5.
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
Import Qay7 QbrG QaEg QHw QbeE QCq QdP QcA QY QT QBm Qxo Qyr Qce Qqa QZ Qap Qf7 QaE QBT QQ Qh3 Qab Qbq Qao QJ QjA QN QwF Qa3 QcZ Qhz Qad Qam Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YipS {F}(s h x t:state 64 F)ev rec tx msg hp site args body ls rt ret:
mapped h ->YD h ev ->YG ev ->Yo s hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Yadw x t ev /\
(forall base len,Yef t ev base len ->Yef s ev base len \/w2n hp<=w2n base).
Proof.
intros M Ev Fr H(tab & ok & on & oo & oc & size & stride & Pub & R & Order &
(l & data & n & cap & L & Vec & Low & Gap & _) & BoundRec & Above & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:Yo y cursor)by exact P.
destruct(Sy hp H)as(z & Z & Le & Cover).
pose proof(Yc7 y cursor z Py Z)as Id;subst z.
assert(Ry:Ymt y tab ok on oo oc size stride).
{ apply(YSZ s y tab ok on oo oc size stride R Dom).
- intros low(q & Q & Bound & _);pose proof(Yc7 s hp q H Q)as Eq;subst q.
exists cursor;exact(conj Py(conj(N.le_trans _ _ _ Bound Le)Max)).
- intros p B;exact(Keep tab Pub p(or_intror(or_intror B))). }
specialize(Above l L).
assert(High:forall p,w2n tab+88<=w2n p ->memory t p=memory x p).
{ intros p Roof.
apply(YaqO y t tab ok on oo key p oc size stride(Word val)ret Ry My T K V Run).
- change(w2n Yy)with scratchStart;unfold Yrn in Order;lia.
- unfold YEm,Ysv,Yrn in *;lia. }
assert(Record:forall i,i<=136 ->Yj t ev i=Yj x ev i).
{ intros i Small;unfold Yj;apply High.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[apply Record;lia|].
intros q S i I;unfold Yj in S;rewrite(Keep tab Pub _(or_introl eq_refl))in S.
unfold Yj in L;rewrite L in S;injection S as <-.
unfold Yj;apply High;rewrite Yq by(pose proof(w2n_lt ev);cbn in I;lia);lia.
- intros base len Seg.
destruct(Yent y t tab ok on oo key ev cursor oc size stride(Word val)ret
Ry My T K V Run Py Slot(eq_trans(Record 136 ltac:(lia))Slot)base len Seg)as[Prev|Fresh];[left|right;lia].
destruct Prev as(d & keys & nodes & ord & c & S & K0 & N0 & O0 & C0 & Rest).
change(Yj x ev 136=Word d)in S;rewrite Slot in S;injection S as <-.
assert(Header:forall i,i<88 ->Yj y tab i=Yj s tab i).
{ intros i Small;unfold Yj;apply(Keep tab Pub);right;right;left.
pose proof(w2n_lt ev);rewrite Yq by lia;lia. }
exists tab,keys,nodes,ord,c;rewrite <- !Header by lia;auto 8.
Qed.
End Qdv5.

Module QbYl.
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
Import Qay7 QCq QcA QY QT QU QTi Q9D Qxo Qyr Qqa QZ QQ QjA QN QwF Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yip1 {F}(s:state 64 F)ev hp tab ok on oo oc size stride a:
Yo s hp ->Yj s ev 136=Word tab ->
Yrn tab ok on oo ev stride oc ->
Ymt s tab ok on oo oc size stride ->
w2n a+8<=scratchStart ->
(forall base len,Yef s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
YMc s tab stride a.
Proof.
intros Ptr Pub(Lo & ON & NK & KT & _)R Low Clear keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n Yy)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold Ysv;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(Yc7 s hp top Ptr Pt)as Id;subst top.
assert(Seg:Yef s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
specialize(Clear _ _ Seg).
unfold Ysv;repeat split;lia.
Qed.

Theorem YbFv {F}(s x t:state 64 F)ev tx msg hp a tab ok on oo oc size stride key value ret:
Yo s hp ->
Yj s ev 136=Word tab ->Yrn tab ok on oo ev stride oc ->
Ymt s tab ok on oo oc size stride ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,YOS s tab a ->memory x a=memory s a) ->
mapped x ->Yf4 x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
(exists h,Yo x h /\w2n a+8<=w2n h) ->
(forall base len,Yef s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a.
Proof.
intros H Pub Order R Step Dom Keep M(h & P & Lo & Max & A)T K V Run(h' & P' & Bound)Clear.
pose proof(Yc7 x h h' P P')as Eq0;subst h'.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(Yc7 x h z P Z)as Id;subst z.
assert(Rx:Ymt x tab ok on oo oc size stride).
{ apply(YSZ s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & PriorBound & _);pose proof(Yc7 s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ PriorBound Le)Max)). }
apply(YaUJ x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(Yip1 s ev hp tab ok on oo oc size stride a H Pub Order R
(N.le_trans _ _ _ Bound Max)Clear keys nodes ord cap A1 A2 A3 A4 Small).
Qed.
End QbYl.

Module Qa9L.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QjB QDj Qh0 Qa05 QaDB Qf3 Q1H QaUz Qart QaIP QaEf QblB Q8u Qvg Qas Qel QeJ Qp7 QatP QoU QZ QaE QWz QaD QhE QbS Qbp QqM QeX QaR QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


 
Definition Yb5B kb:Prop:=
forall ws item L,Yb7 s ws bs ->
Ygj bs pl bo tx log msg fence L item ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybs pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
YbB pre ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma YfFR start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YcuN s pre ev bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall a,Yel ev rec a ->(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->Yen ev rec a ->cellP s ev rec a(memory s a) ->
Ykc s pre bs tx msg fence first ev rec a) ->
Yb5B kb ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((Res & Pack) & Clear & Capacity)Tail Watch Step.
pose proof(proj1(proj1 X))as(E & R & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
YeG s t bs tx msg fence first /\memory t x=memory s x /\YD t ev /\
(forall L,Ybs pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,YbB pre w q k bs pl rows n bo arr tx log builder msg fence first ->
YbB t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)as(_ & Hand & _).
exact(Tail rec x Fr Gap Cls Away Hand(Watch x Cls Away Hand Cell)). }
assert(Header:YdW s ev(ev+n2w 88)%w).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer & _ & Et & Row & CacheEnd).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(Y6a s t ev rec Fr Full(fun x A H=>proj1(proj2(Keep x A H))))as Stable.
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items & Rows & Apart).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(SubGap:Ygj bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
destruct(Step ws item L Placed SubGap Common Prefix)as(Preserved & Cached).
pose proof(CacheEnd ws item kb Cached)as Ct.
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full(fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns /\owns data(8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
+ exact(Row L Preserved).
+ intros r I b len c z Alloc Seg;exact(Apart r(proj2(Sub r I))b len c z(Stable b len Alloc)Seg).
- intros e Ae(w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Prefix.
End Qa9L.

Module Qaht.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QjB Qh0 Q1H QblB Q8u Qvg Qas Qp7 QatP QoU QaE Qbp QN Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

 
Definition YcOi {F}(s:state 64 F)bs pl bo tx log msg fence L item:Prop:=
Ygj bs pl bo tx log msg fence L item /\
forall ev,YD s ev ->forall r,List.In r L ->Yat(YcJ s ev)r.

Section Prefix.
Context {F:Type}(s pre:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition YmK kb:Prop:=
forall ws item L,Yb7 s ws bs ->
YcOi s bs pl bo tx log msg fence L item ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybs pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
YbB pre ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma Y5n start ev kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->
exists ws item L,Yb7 s ws bs /\YcOi s bs pl bo tx log msg fence L item /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((_ & Pack) & Clear & _)E.
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items & Rows & Apart).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(SubGap:Ygj bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
exists ws,item,L;refine(conj Placed(conj(conj SubGap _) (conj Common Prefix))).
intros parent A r I.
assert(parent=ev)by(unfold YD in A,E;rewrite E in A;now injection A).
subst parent;exact(Apart r(proj2(Sub r I))).
Qed.
End Prefix.
End Qaht.

Module QazL.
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
Import Qig Q3j Qa9L QHw QPb QaGY QCE Qas QT Qah QU QRN QeO QfF Qce QaK QbF Qap QaE QaD QaV QQ Qbp Qab QaH Qcf Qao QJ QaW Qac Qni QiU QN QEZ Qatl Qa3 Qay Qad.
Import Qaht.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma Y5P(x y:state 64 F):Yk5 x y ->Step x ->Step y.
Proof.
intros(G & D & B & W)Old ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
split.
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+ constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+ intros;now rewrite G.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
Qed.

Lemma layout_same(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply Y5P;apply(YaaV x x y Eq);repeat split;intros;reflexivity.
Qed.

Definition YfPu main(start:state 64 F)lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.

Theorem YisY main(start t:state 64 F)lower ev rec:
mapped start ->Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->YfPu main start lower ->
evaluate(Yz,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,y) ->Yaf r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YbdW h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _;exact(Y5P x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- apply(layout_same s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yapf)by(right;now left).
set(Q:=fun y:state 64 F=>Step y /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y).
set(en:=YaY s(n2w op)).
pose proof(Yis main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W & St).
split;[exact(layout_same x y SF W)|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl s ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(layout_same z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(layout_same last t Fin).
intros ws item L Placed Sep Seed Prefix.
destruct(layout_same z entry eq_refl Qz ws item L Placed Sep Seed Prefix)as(Rows & Cache).
split.
+ apply(YaZC bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last Ymd _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(Ymd,entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros;apply Words;lia.
+ refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
* intros key I;apply Keys;apply in_or_app;now left.
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
* intros;apply Words;lia.
Qed.
End Layout.
End QazL.

Module Qcjc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe QjY Qa9L QazL QaCM Qf3 QctV Qbdq Qvg Qiw Qas QT QU Qan QZ Qaj QaD Qhk QQ QbS Qab Qai Qao QJ QaW Qaa QN Qa3 QG Qae.
Import Qaht.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yhz9 input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>YmK o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(YaN _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y).
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Layout as(w & row & _ & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
split.
- exact(YaIP input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YguB input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Work Sponge target Kp Kb eq_refl Cache). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(Y5P o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem YdrO input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>YmK o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yhz9 input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout
(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Run).
Qed.
End Qcjc.

Module Qcjd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QaCJ QhC Qa9L QazL QaZ8 QaBY Qf3 QJ3 QeD Qb9 QbGS QbOV Qvg Qiw Qas QT QU Qan Qaj QaD Qhk QQ Qa6 Qab Qai Qao QJ Qac Qaa QN Qa3 QG.
Import Qaht.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YdrT input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>YmK o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->Ycx bs tx msg fence first o ev ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(Y8K input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
destruct Layout as(w & row & _ & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
destruct Key as[Sep|New].
- assert(Mode:YdQ y bs tx key).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(YfL y bs tx key(proj2(proj2 I))Mode)as(Kp & Kb).
split.
+ exact(YavV input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound Sponge Before After key Kp Kb A Rows).
+ exact(YaOf input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkJ y bs tx msg fence first key
(Yb2 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx & Bl).
split.
+ exact(Yb85 input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+ exact(YdSe input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
Qed.
End Qcjd.

Module Qcje.
Import asm.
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
Import QjY Qbie Qa9L QazL QaCM QbOD Qas QY QT QU QcK QZ QaD QQ QbS Qab Qao QJ QnA QN Qar Qa3 Qae.
Import Qaht.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YmK o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma YdrY(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rs & Cs).
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before After Rs).
- exact(Yhnk y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End Qcje.

Module QJu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QaA Qig QlV QcH QjB Qbcj Qcup Qcug Qa9x Qa9F Q8u QY QT Qah QU QzN QMO QGT QJB QEb Qp7 QZ QaD QaI QdL QQ Qgr Qab QJ QbW QTr Qbf QaG QN Qaq Qar QG QaO Qad Qcd Qae.
Import QKl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.

 
Definition YuH(log:word 64)L item:=
Yat(fun b len=>(b=log /\len=YH) \/
exists r,List.In r L /\YV r b len)item.

Lemma YcU6 bs pl bo tx log msg fence L item:
Ygj bs pl bo tx log msg fence L item ->YuH log L item.
Proof.
intros Gap b len c k[J|I];apply(Gap b len c k);[do 3 right;left;exact J|do 7 right;exact I].
Qed.

Lemma Yllw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ws item kb:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ->
forall r,List.In r((o2++f2)++w2) ->forall b len c k,YV r b len ->
YV item c k ->YS b len c k.
Proof.
intros(_ & _ & _ & hp & old & fresh & warm & Lay & Sep)Lay2 r I b len c k Sg Seg.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(Yxw s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(Yxw s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(Yxw s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len(or_intror Seg)Sg)as Away.
unfold YS in *;tauto.
Qed.

 
Lemma Yg8r {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb:
let owns:=Yma ws item bs pl rows n bo arr tx log builder fence first in
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->w2n ws+40<=w2n bs ->YuH log items item ->
YtL s bs pl rows n bo arr tx log builder msg fence first items ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS s hp owns(items++(old++fresh)++warm) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Proof.
intros owns C Low Span Gap Ext Lay.
destruct(Ext hp old fresh warm Lay)as((Items & Pair) & _).

split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k[Orig|[(-> & ->)|S]]Seg.
+ exact(A b len c k Orig Seg).
+ assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(A _ _ _ _ Early Seg);unfold YS in *;change(w2n(n2w 88:word 64))with 88 in A;lia.
+ assert(Away:YS c k b len).
{ apply List.in_app_or in I as[Inner|Rest].
- apply(Gap c k b len);[right;exists q;auto|exact S].
- apply(Yllw s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item kb C Lay q Rest c k b len Seg S). }
unfold YS in *;tauto.
- pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj1 C)as(h & P & _ & _ & Base & Ready).
unfold Yo in H;rewrite P in H;injection H as <-.
intros b len[I|I];[exact(Bounds b len I)|exact(Ykw s h ws item Base Ready b len I)].
Qed.
Theorem Yg8b {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated ws item kb prior:
let full:=Yma ws item bs pl rows n bo arr tx log builder fence first in
let owns:=YR bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->w2n ws+40<=w2n bs ->YuH log prior item ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
w2n hp<=w2n top ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yo t top ->
(forall b len a,full b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) ->
YcS t top full(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\Yv q=Yv m) ->
(forall r m,List.In r next ->List.In m items ->Yv r<>Yv m) ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros full owns items Lay Cache Low Span Gap(h & os & fs & warm2 & Post)Ws D B Grow Before After Pt Hold Group Cover Ne.
assert(Keep:forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a)by(intros b len a I;exact(Hold b len a(or_introl I))).
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr & _).
unfold Yo in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
Yj t(owner_record o bs tx msg)(record_offset spec)=Yj s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(Yc0A o spec I)as Fit.
pose proof(w2n_lt hp);unfold Yj;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold YA;rewrite Yq by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold YA;rewrite Yq by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by lia;lia. }
assert(From:forall q,List.In q((os++fs)++warm2) ->exists m,List.In m items /\Yv q=Yv m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(Y9Q s t bs _ _ _ Bl Bo(Cells block_fields)q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(Y9Q s t tx _ _ _ Tl To(Cells transaction_fields)q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(Y9Q s t msg _ _ _ Wl Wo(Cells warm_fields)q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
destruct Cache as((h & H & A & Cap & Base & Ready) & Key & Buf & _).
pose proof(proj1 Lay)as P.
unfold Yo in H,P;rewrite P in H;injection H as <-.
split.
- exists top;split;[exact Pt|].
pose proof Post as(_ & Al & Max & _).
refine(conj Al(conj Max(conj Base _))).
refine(Yh4 s t hp top ws item Ready Grow Ws D B _).
intros b len a Reg Cell;apply(Hold b len a(or_intror Reg));[|exact Cell].
destruct Reg as[(-> & ->)|Seg];[left;lia|].
pose proof(Gap log YH b len ltac:(tauto)Seg);unfold YS in *;tauto.
- split;[exact Key|split;[exact Buf|]].
exists top,os,fs,warm2;split;[exact Post|].
intros q I b len c k Reg Seg.
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
pose proof(Ya6 t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)))as ->.
exact(proj2(proj1 Group r Ir')b len c k(or_intror Reg)Seg).
Qed.
Local Abbreviation js:=(Yh guestFn_jset).

Theorem YgpP {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YyN s hp target key ->
Ya s(strlit "t")(Yv target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(js,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
YaM t top row /\YcS t top owns(row::peers) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yat(fun b n=>b=log /\n=YH)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_ & _ & End).
destruct(YcYg s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away Q M T K V Run)
as(top & row & P & A & Grow & Id & Width & Done & Apart & Keep).
assert(Each:forall q b len,List.In q peers ->YV q b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\YS b len log YH /\
Yat(fun c k=>c=b /\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base & W & Wide & Rep) & Gap).
split;[exact(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YS in *;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L & N & E) & Gap & S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YbHw.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Yki s t hp top owns peers
(Ywe s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+ exact(proj1 Done).
+ intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+ intros q I _.
assert(Gap:Yat(YV q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_ & _ & E) & _ & S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L & N & E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.

Theorem YjZ8 {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
List.In off[16;48;64] ->Yaj s tx off tab ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YuH log L item ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
(forall hp r,Yo s hp ->Yv r=tab ->YaM s hp r ->
YyN s hp r key) ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K Ioff Slot(prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _)Base Span Cache Gap RM V At Run Q.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
destruct(O hp rn H N off Ioff)as(r & Sr & Tr & _).
assert(Ar:Yv r=tab)by(rewrite(proj2 Slot)in Sr;injection Sr;auto).
subst tab.
destruct(Yg8r s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
set(active:=(old++fresh)++warm)in *.
set(rest:=YQX r active).
set(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log YH)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:YcS s hp owns(r::(L++rest))).
{ apply(Ywe s hp owns(L++active));[|exact Gr].
intros q[<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(Yrl _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->Yv r<>Yv q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I)))]. }
assert(Post:forall top row,Yo t top ->w2n hp<=w2n top ->Yv row=Yv r ->
YcS t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\Yv q=Yv m).
{ intros m I;destruct(classic(Yv m=Yv r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply Yrl;auto|reflexivity]. }
assert(G:YcS t top owns(L++row::rest)).
{ apply(Ywe t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(Yg8b s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L(row::rest)ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
pose proof(Q hp r H eq_refl Tr)as Query.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgpP s t hp log r key value ret owns(L++rest)Ms H Fit J Cap Tr Query T K V Group Diff Bounds Log Run)
as(top & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top row Pt(proj1 Grow)Id Gt Keep(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_jset,s)(proj1 Ms)eq_refl _ _ Run)Dom Byte).
Qed.

Theorem YgJk {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
let Rows:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:state 64 F=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.In off[16;48;64] ->Yaj s tx off tab ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
YuH log L item ->
reached QG.entry_call start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n log+YH<=w2n tab ->
(forall hp r,Yo s hp ->Yv r=tab ->YaM s hp r ->YWv hp r key) ->
Rows t /\Cache t /\
(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After T K V Off Slot R Base Span C Gap Site Run Floor Q.
destruct(YeUY start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After Site Run T K V Off Slot R Floor Q)as(Rt & Keep).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(conj Rt(conj _ Keep)).
refine(YjZ8 start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K Off Slot R Base Span C Gap RM V Site Run _).
intros hp r H A Tr;destruct(Q hp r H A Tr)as[High|Res];[now right|left;now right].
Qed.
End QJu.

Module Qnt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qkh QaV9 Qb9 QY Qqa Qnl QXX QeR QbW QS6 Qnu QaG QaR Qar QaO Qad Qbm QaT.
Open Scope N_scope.




 
Definition YiV {F}(x:state 64 F)bs tx msg fence first ca:Prop:=
aligned 3 ca /\
exists owns,YZ x bs tx msg fence first owns /\owns ca 24.

Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>YiV z bs tx msg fence first ca).

Lemma YqK:Yb1 x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al & owns & R & Own);split;[exact Al|exists owns;auto].
Qed.

Lemma Yath:Key x ->YbS x bs tx ->
YeR x tx 8 20 ca /\YeR x bs 72 20 ca.
Proof. intros(Al & R)Ix;exact(YST x bs tx msg fence first ca R Al Ix). Qed.

 
Lemma Yc5K spec hp row:
Key x ->List.In spec tx_rows ->record_key_size spec=20 ->
Yj x tx(record_offset spec)=panSem.Word(Yv row) ->
Yo x hp ->Ybb x hp row ->YHW hp row ca.
Proof.
intros(Al & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _ & Group & _ & Bounds) & Own)
Member Size Slot H Ready.
pose proof(Yc7 x hp top H Ptr)as Eq;subst top.
destruct(Ybg x tx tx_rows fresh spec T Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R & Apart).
assert(Eq:row=actual)by(apply(Ya6 x hp hp row actual Ready R);
pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_ & _ & End).
refine(YazE hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End Qnt.

Module QNS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QaA QjB QhC QJu QeD Q8u QY QT QDp QCT QU Qqa Qp7 QaD QQ Qab QJ QbW QrC Qaa QN Qaq Qar QG QaO Qeu Qbm QaT.
Import Qnl Qnt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.

Lemma YMD bs tx msg fence first(s:S)key:
Ycv bs tx msg fence first s key ->
YcL bs key \/YiV s bs tx msg fence first key.
Proof. intros[K|(Al & _ & O)];[now left|right;exact(conj Al O)]. Qed.

Theorem YcGt(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
YbT s tx ->(YcL bs key \/YiV s bs tx msg fence first key) ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
YuH log L item ->
Rows t /\Cache t /\
(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
pose proof R as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & Al & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & Gr & _).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(YyG en s tx Code Site Ts)as(tab & arg & value & Dom & Slot & T & K & V).
pose proof(Yx3 en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
refine(YgJk start s t 16 tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K V(or_introl eq_refl) (conj Dom Slot)R Base Span C Gap(Yn _ _ _ _ _ _ At Site)Run ltac:(lia)_).
intros top r P Id Tr.
pose proof(Yc7 s hp top H P)as Eq;subst top.
subst tab.
destruct Read as[Sep|Created].
2:{ right;exact(Yc5K s bs tx msg fence first key spec hp r Created Member eq_refl Slot H(proj1 Tr)). }
destruct(Ybg s tx tx_rows fresh spec Bind Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(Ya6 s hp hp r actual(proj1 Tr)(proj1(proj1 Gr actual I)));
pose proof(proj2 Field)as B;change(Yj s tx 16=Word(Yv actual))in B;rewrite Slot in B;now injection B).
subst actual;change(Yas r=20)in Bytes.
destruct Sep as[Small|High].
- right;pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(SmallKey:w2n key+Yas r+7<=w2n(Yv r))by lia.
exact(proj2(YaQ1 s(Yv r)hp _ _ _ pos _ key _ _ Layout End Al(or_introl SmallKey))).
- left;rewrite Bytes;exact High.
Qed.

Theorem YhuH(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
YbT s tx ->Ycv bs tx msg fence first s key ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
Ygj bs pl bo tx log msg fence L item ->
Rows t /\Cache t /\
(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
exact(YcGt start en s t ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key
M Before Low After At Addr Site Run Fields(YMD _ _ _ _ _ _ _ Read)R Base Span C(YcU6 bs pl bo tx log msg fence L item Gap)).
Qed.
End QNS.

Module Qcjf.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbb Qcq Qa9 Qbf QaG QN Qaq Qar Qad Qbm QaT Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Definition Ye3Q {F}(s t:state 64 F)bs tx msg hp owns:=
(forall addr,YA bs 80 addr \/YA tx 72 addr \/YA msg 176 addr ->memory t addr=memory s addr) /\
forall old fresh warm,
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->
forall r b n addr,List.In r((old++fresh)++warm) ->YV r b n ->
YA b n addr ->memory t addr=memory s addr.

Lemma YkXq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->Ye3Q s t bs tx msg hp(YR bs pl rows n bo arr tx log builder fence first) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte(Keep & Group).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;left;split;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;right;left;split;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;right;right;split;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
exact(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte(Group old fresh warm Block Tx Warm Gr)).
Qed.
End Qcjf.

Module QaXX.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbb Qcq Qa9 Qbf QaG QN Qaq Qar Qad Qbm QaT Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.

Import QaO Qcjf QgW Qcj QbW QbA Qap QZ QY.
Import List.
Import ListNotations.

Import Qk2 Qbo QaI QmP.
Definition YHm {F}(s t:state 64 F)msg:=
memaddrs t=memaddrs s /\be t=be s /\
(forall i,i=152 \/i=160 ->Yj t msg i=Yj s msg i) /\
forall hp,Yo s hp ->exists stop,Yo t stop /\w2n hp<=w2n stop /\
forall ws,List.Forall2(YaP s msg)message_access_rows ws ->
(forall r,List.In r ws ->Ybb s hp r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.

Lemma YMJ {F}(s t u:state 64 F)msg:
YHm s t msg ->YHm t u msg ->YHm s u msg.
Proof.
intros(D & B & H & A)(E & C & J & W).
refine(conj(eq_trans E D)(conj(eq_trans C B)(conj(fun i I=>eq_trans(J i I)(H i I))_))).
intros hp P;destruct(A hp P)as(top & Pt & Le & Keep);destruct(W top Pt)as(stop & Ps & Le' & Last).
exists stop;split;[exact Ps|split;[lia|]].
intros ws Rows Live.
specialize(Keep ws Rows Live).
assert(Rows':List.Forall2(YaP t msg)message_access_rows ws).
{ inversion Rows as[|? a ? ? Ha Tail];subst;inversion Tail as[|? b ? ? Hb End];subst;inversion End;subst.
constructor;[|constructor;[|constructor]];unfold YaP,Yaj in *;
rewrite D,H by(cbn;auto);assumption. }
assert(Ready:forall r,List.In r ws ->Ybb t top r).
{ intros r I;destruct(Live r I)as(Base & Width & Wide & Rep).
refine(conj Base(conj Width(conj Wide _))).
exact(Ylh s t hp top _ _ _(table_lanes r)_ Rep Le Width eq_refl D B(Keep r I)). }
intros r I b len a Seg Cell;exact(eq_trans(Last ws Rows' Ready r I b len a Seg Cell)(Keep r I b len a Seg Cell)).
Qed.

Lemma Ybzq {F}(s t:state 64 F)msg:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YHm s t msg.
Proof.
intros E G D B;refine(conj D(conj B(conj _ _))).
- intros i _;unfold Yj;now rewrite E.
- intros hp P;exists hp;split;[unfold Yo;rewrite G;exact P|split;[lia|intros;now rewrite E]].
Qed.

Lemma YliP {F}(s t:state 64 F)msg hp stop:
table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YHm s t msg.
Proof.
intros[Ptr Pt Al Span BG TG D B K]Fit.
refine(conj D(conj B(conj _ _))).
- intros i I;unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h P;unfold Yo in Ptr;rewrite P in Ptr;injection Ptr as <-.
exists stop;split;[exact Pt|split;[lia|]].
intros ws Rows Live r InR b len a Seg[Low End].
pose proof(YOw s h r b len(Live r InR)Seg);apply K;lia.
Qed.
End QaXX.

Module Qcjg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbb QaIo QY QT QU QZ QQ Qmy QaR Qaq Qar QhU QaXX QaO Qad Qbm QaT QaV3.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import lemmas.
Theorem Ydas {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
((List.In spec tx_rows /\Yj s tx(record_offset spec)=Word dst) \/
(List.In spec(block_rows++[YaC]) /\Yj s bs(record_offset spec)=Word dst)) ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YHm s t msg.
Proof.
intros R Owner Hit M T K V Run.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(conj Dom(conj Byte(conj _ _))).
- assert(Target:exists q,List.In q((old++fresh)++warm) /\dst=Yv q).
{ destruct Hit as[(I & Slot)|(I & Slot)].
- destruct(Ybg s tx _ _ spec Tx I)as(xs & q & ys & Eq & (_ & Field) & _).
exists q;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|congruence].
- destruct(Ybg s bs _ _ spec Block I)as(xs & q & ys & Eq & (_ & Field) & _).
exists q;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|congruence]. }
destruct Target as(q & I & ->).
destruct(Bounds _ _ Owner)as(Lo & Size & Hi).
intros i Off;apply(YjU s t hp q key value ret(proj1(proj1 Gr q I))Ptr Max M T K V Run fence _ _ Lo Size Hi
(proj1(YeZ owns q)(proj2(proj1 Gr q I))_ _ Owner)).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(YF6(w2n hp)s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
exists top;split;[exact Pt|split;[exact More|]].
destruct Hit as[(I & Slot)|(I & Slot)].
+ exact(Yhjb s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
+ exact(YcgF s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
Qed.
End Qcjg.

Module QbzO.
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
Import QdV QaA Qbb QY QT QU QlY QQ QfY Qac QaG QN Qar QaXX Qcjg QaO Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YayE {F}(s t:state 64 F)msg:
Yl t=Yl s ->YHm s t msg.
Proof.
intro E;exact(Ybzq s t msg(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.

Lemma Yg9Q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->Ya s(strlit "addr")addr ->evaluate(YdR 8 "addr",s)=(None,t) ->
YHm s t msg.
Proof.
intros R0 M K Run.
pose proof R0 as(h0 & os & fs & ws & H0 & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx0 & _).
destruct(Ybg s tx tx_rows fs(Build_record_table 8 20 24 32)Tx0(or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)TG Slot K Run)
as(en & fin & rv & Tab & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 8=Word(Yv item)).
{ change(Yj(Yl en)tx 8=Word(Yv item));rewrite Entry;exact(proj2 Slot). }
refine(YMJ s en t msg(YayE _ _ _ Entry)
(YMJ en fin t msg _(YayE _ _ _ Exit))).
refine(Ydas en fin bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)
(Build_record_table 8 20 24 32)_ addr(n2w 1)rv
(Ycd s en bs pl rows n bo arr tx log builder msg fence first Entry R0)_
(or_introl(conj(or_introl eq_refl)Cell))Me Tab Key V Body).
right;auto.
Qed.

Lemma Yg9U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YHm s t msg.
Proof.
intros R M Run.
pose proof R as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Bl & _).
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ os YaC Bl Mem)as(pre0 & item0 & post0 & _ & (Slot & _)).
destruct(Yoj s t bs _ ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en bs 72=Word(Yv item0)).
{ change(Yj(Yl en)bs 72=Word(Yv item0));rewrite Entry;exact(proj2 Slot). }
refine(YMJ s en t msg(YayE _ _ _ Entry)
(YMJ en fin t msg _(YayE _ _ _ Exit))).
refine(Ydas en fin bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)
YaC _ key(n2w 1)rv
(Ycd s en bs pl rows n bo arr tx log builder msg fence first Entry R)_
(or_intror(conj Mem Cell))Me T K V Body).
right;auto.
Qed.
End QbzO.

Module Qcjh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QaA QY QT QDp QU QZ QaD QQ QPV Qab Qbn QJ QeR QmF Qie QXG QaG QHK QmP Qaq Qar QaXX QbzO Qcjg QaO Qad Qeu Qng QaT.
Open Scope N_scope.
Lemma YdYP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop buf bytes:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YR bs pl rows n bo arr tx log builder fence first buf bytes ->
w2n buf+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+bytes<=w2n a) ->memory t a=memory s a) ->YHm s t msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & Warm & Gr & _)H P Le Own Before D B Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(conj D(conj B(conj _ _))).
- intros off[->| ->];unfold Yj;apply Keep;try right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg[Low End].
assert(Same:ws=warm)by(exact(Yg8 s hp hp msg _ _ _ Binding Warm Live(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as(Ready & Apart).

specialize(Apart buf bytes base len Own Seg).
pose proof(YOw s hp r base len Ready Seg).
unfold YS in Apart;apply Keep;lia.
Qed.
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem Ylip {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->
YLE z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
YHm s t msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(YyG en s tx(proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(YCk jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\YbS z bs tx).
{ apply(YahA s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).

refine(YMJ s z t msg _(YMJ z last t msg _(YayE last t msg End))).
- exact(YdYP s z bs pl rows n bo arr tx log builder msg fence first hp stop log YH Tables Ptr Stop(proj1 Span)
Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
- refine(Ydas z last bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)
account_row tab key value rv(proj1 Layout)_(or_introl(conj Member Slot))
(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)Tab Key Value Eval).
right;auto.
Qed.
End Qcjh.

Module QbwV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QhC QVT Qb9 Qbuc QTB QY QT QDp QCT QU QaD QaI QQ Qgr QPV Qab Qbn QJ QeR QfY Qac Qag QbW Qh5 Qie QXG QaG QQ3 QbOr Qaq Qar QaO Qad Qeu Qng QaT Qcd.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import Qnt QaXX QbzO Qcjh Qcjg.
Theorem YaZe {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en jset s ->
Ya en(strlit "addr")ca ->YiV s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
Yb1 s t bs tx msg fence first /\
YHm s t msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(YyG en s tx(proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(YCk jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\YbS z bs tx).
{ apply(YahA s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(Yx3 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb1 s z bs tx msg fence first).
{ intros X RX;refine(proj1(Yb8M s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(Yc5K z bs tx msg fence first ca account_row stop row
(YqK s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaM z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 16=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
Yaj z base off(Yv q) ->YaM z stop q ->
Yat(YR bs pl rows n bo arr tx log builder fence first)q ->
Yat(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(Ybyn z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Ye0H z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(YdSk z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(Ycd last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdD last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(Yhg s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YAf last t tx spec(f_equal(@Yx F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY z bs tx msg fence first base X(proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yabr z(Yv row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yati z last bs tx msg fence first account_row(Yv row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & _).
exact(Ya1 last t _ _ _ _ _ End X
(Yd4 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- refine(YMJ s z t msg _(YMJ z last t msg _(YayE last t msg End))).
+ exact(YdYP s z bs pl rows n bo arr tx log builder msg fence first hp stop log YH Tables Ptr Stop(proj1 Span)
Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+ refine(Ydas z last bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)
account_row(Yv row)ca value rv(proj1 Layout)_(or_introl(conj Member Slot))
MapZ Tab Key Value Eval).
right;auto.
Qed.
End QbwV.

Module QbDk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Q3j QjB Qa06 QhC QNS Qbdx QeD QCE Q8u QNR QY QT QCT Qa9A QU Qp7 QaD QQ Qa6 Qab QJz QJ QeR Qac Qag Qei QaDR QaYM QaG QHK QN Qar QG Qaz Qby QaO Qad Qeu Qng QaT QAy.
Import QJu.
Import Qnl Qnt QbwV.
Open Scope N_scope.


Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YfFJ(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
YuH log L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->YbS u bs tx ->YbT u tx ->
(forall spec,List.In spec tx_rows ->YfH u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
Rows v /\Cache v) ->
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")ca ->(YcL bs ca \/YiV en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
(YcL bs ca \/YiV st bs tx msg fence first ca) /\Rows st /\Cache st).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Read & Ru & Cu);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(YqK u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(YuU u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Read & Ru & Cu).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YcGt start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
destruct Read as[Sep|Created].
+ assert(Supported:forall z hp row key,Ya u(strlit "key")key ->
reached jset u(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->YLE z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yx3 en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YaDM en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+ destruct(YaZe en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(YqK u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)].
destruct Read as[Sep|Created];[now left|right].
refine(YqK u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YaqE u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(YYz en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0)))))))as(_ & _ & _ & _ & _ & Result).
exact Result.
Qed.

Theorem Yh6F(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
Ygj bs pl bo tx log msg fence L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->YbS u bs tx ->YbT u tx ->
(forall spec,List.In spec tx_rows ->YfH u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
Rows v /\Cache v) ->
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")ca ->Ycv bs tx msg fence first en ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap.
intros R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
exact(YfFJ start en t floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M At Low Base Span(YcU6 bs pl bo tx log msg fence L item Gap)
R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr(YMD _ _ _ _ _ _ _ CK)Run).
Qed.
End QbDk.

Module QbDl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qig QlV QjB QJu QcGN Qa9F Q8u QT Qah QU Qblp QJB Qqa Qp7 QaD QQ Qab QJ QaG QN Qaq Qar QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Theorem YfQa {F}(start s t:state 64 F)key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "t")address ->Ya s(strlit "key")key ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YuH log L item ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
reached QG.entry_call start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K(prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _)Base Span Cache Gap RM At Run.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(h0 & r & rws & _ & _ & OuterId & Dir & _).
pose proof Dir as(_ & Slot & _ & _ & H0 & _ & J & Cap & (Tr & _) & _).
pose proof(Yc7 s hp h0 H H0)as ->.
assert(Tout:Ya s(strlit "t")(Yv r))by(rewrite OuterId;exact T).
pose proof(YcEt s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 r Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 Tr))as Ir.
destruct(Yg8r s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
set(active:=(old++fresh)++warm)in *.
set(rest:=YQX r active).
set(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log YH)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:YcS s hp owns(r::(L++rest))).
{ apply(Ywe s hp owns(L++active));[|exact Gr].
intros q[<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(Yrl _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->Yv r<>Yv q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I)))]. }
assert(Post:forall top row,Yo t top ->w2n hp<=w2n top ->Yv row=Yv r ->
YcS t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\Yv q=Yv m).
{ intros m I;destruct(classic(Yv m=Yv r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply Yrl;auto|reflexivity]. }
assert(G:YcS t top owns(L++row::rest)).
{ apply(Ywe t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(Yg8b s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L(row::rest)ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
destruct(YeCv QG.entry_call start s t hp log r key rn ret owns(L++rest)M At H Fit J Cap N Tr Tout K Group Diff Bounds Log Run)
as(top & Pt & Grow & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top r Pt Grow eq_refl Gt Keep(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_jdel,s)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run)Dom Byte).
Qed.

Theorem YiuL {F}(start s t:state 64 F)key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "t")address ->Ya s(strlit "key")key ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence L item ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
reached QG.entry_call start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K R Base Span C Gap.
exact(YfQa start s t key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K R Base Span C(YcU6 bs pl bo tx log msg fence L item Gap)).
Qed.
End QbDl.

Module QbzP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import extra.
Import panProps.
Import QaA QY QT Qah QU QbC Qck QOB QNd QbCO Qblp QbSy QJ7 Qqa QagW Qp7 Qb5 QaD Qu7 QbXm QCH QBQ QnD QQ Qab Qbn QJ QbW Qjo QaHq Qim QazE QkQ Qbf QN Qaq Qar Qx2 Qad QeE Qcd Qae.
Import lemmas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YeCu {F} root(start s t:state 64 F)addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")address ->Ya s(strlit "key")addr ->P s ->
(forall hp outer rws,Ym1 s tx hp log kbuf outer rws ->
w2n tx+72<=w2n(Yv outer) /\YzD(Yh guestFn_jdel)s log) ->
P t.
Proof.
intros P Ms Tx Low Before After At Run T K Live Ext.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & FloorKeep).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & Slot & _ & _ & H0 & _ & Jl & Jc & Sd & _).
pose proof(Yc7 s hp h0 H H0)as ->.
destruct(Ext hp outer rws Dir)as(TxO & Ord).
pose proof Sd as(TrO & LogO & _).
set(owns:=YR bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
set(G:=L++items)in *.
assert(Io:List.In outer items)by exact(YcEt s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO)).
assert(IoG:List.In outer G)by(apply in_or_app;right;exact Io).
assert(Fit1:w2n rn+1<dimword 64)by(change YbC with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Tout:Ya s(strlit "t")(Yv outer))by(rewrite Id;exact T).
assert(TgO:YrX s log(w2n rn)(Yvx s tx(Yv outer)rws)).
{ rewrite Id;apply(YdB8 s tx log address prior rws);[intros p0 Rp;apply Reg;exact Rp|exact Tg]. }
destruct(Ygd6 s t bs pl rows n bo arr tx log builder msg fence first hp outer rws kbuf addr ret rn
R Before After TxO M Tout K Dir N Cap TgO Ptr Keys Inner Low Ord Run)
as(top & c & Ht & Le & Nt & Capt & _ & Dir' & Tgt & Ptrt & Keyst & Innert).
set(Region:=fun b len=>(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q G /\Yv q<>Yv outer /\YV q b len).
assert(Ol:owns log YH)by(unfold owns,YR,Yag,Yda,Ybp,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YR,Yag,Yda,Ybp;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YV q c0 k ->88<=w2n c0 /\24<=k /\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YA b len x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+YH)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YR,Yag,Yda,Ybp;left;left;left;split;reflexivity))as(_ & _ & B3).
unfold YA in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_ & _ & B3);unfold YA in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YR,Yag,Yda,Ybp;right;split;reflexivity))as(_ & _ & B3).
unfold YA in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_ & _ & B3).
pose proof(proj2(proj1 Gr q I)log YH b len Ol Sg)as Sp.
unfold YA,YS in *;split;lia. }
assert(OutO:forall b len x,Region b len ->YA b len x ->~YCM outer x).
{ intros b len x Rg Cx(b' & n' & Sg & C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sq)]]].
- pose proof(proj2(proj1 Gr outer IoG)bs 80 b' n' ltac:(unfold owns,YR,Yag,Yda,Ybp;left;left;left;split;reflexivity)Sg)as Sp.
unfold YA,YS in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)tx 72 b' n' Otx Sg)as Sp;unfold YA,YS in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YR,Yag,Yda,Ybp;right;split;reflexivity)Sg)as Sp.
unfold YA,YS in *;lia.
- pose proof(proj2 Gr outer q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YA,YS in *;lia. }
destruct(YffY s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & NDa).
assert(Eo32:Yv outer=Yv f32)by(pose proof(proj2 Slot)as Sl;rewrite S32 in Sl;injection Sl as E0;exact(eq_sym E0)).
set(Q:=fun u:state 64 F=>Yte u tx log /\(forall b len x,Region b len ->YA b len x ->memory u x=memory s x) /\
exists stop,Yo u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\YaM u stop outer).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox & Kx & stop & Px & Ax & Sx & Trx);split;[exact(YcS3 x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yo;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(Yhs x y stop outer Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)TrO)))]]).
destruct(YeCw Q root start s t bs pl rows n bo arr tx log builder msg fence first hp rn address addr ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot & Kt & stop & Pt & At' & Span & Trt).
{ intros en u v Ncap OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaM en top0 outer).
{ apply(YVi en hp top0 outer);[|exact(proj1 S0e)].
apply(Yed s en hp outer TrO DEn BEn).
intros b len cell Sg C;pose proof(Yil s hp outer b len TrO Sg)as Bl.
apply OldEn;[unfold YA in C;lia|].
pose proof(YHK s hp log outer TrO LogO log YH b len(conj eq_refl eq_refl)Sg)as Sp;unfold YS,YA in *;lia. }
assert(Tn':Ya en(strlit "t")(Yv outer))by(rewrite Id;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YH<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbC).
{ rewrite<-(n2w_w2n rn)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;change YbC with 524288 in Ncap;lia]. }
assert(TxCell:forall off,off+8<=72 ->Yj en tx off=Yj s tx off).
{ intros off Lo;unfold Yj.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Wa:w2n(tx+n2w off)%w=w2n tx+off)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(Own:forall off r0,List.In off[16;48;64] ->Yj en tx off=Word(Yv r0) ->YaM en top0 r0 ->Yat(YV r0)outer).
{ intros off r0 Iof Gc Tr0.
assert(Ex:exists f,List.In f fresh /\Yj s tx off=Word(Yv f) /\Yv f<>Yv outer).
{ rewrite Eo32;cbn[List.In]in Iof;destruct Iof as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];
(split;[assumption|split;[assumption|]]);intro E0;rewrite E0 in NDa;
inversion NDa as[|x1 l1 N1 NDb];subst;inversion NDb as[|x2 l2 N2 NDc];subst;inversion NDc as[|x3 l3 N3 NDd];subst;
inversion NDd as[|x4 l4 N4 NDe];subst;cbn in *;tauto. }
destruct Ex as(f & If & Sf & Nf).
assert(IfG:List.In f G)by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;exact If).
destruct(O hp rn H N off Iof)as(r & Sr & Trw & Apl & _).
assert(Erf:r=f).
{ rewrite Sf in Sr;injection Sr as E0;exact(Ya6 s hp hp r f(proj1 Trw)(proj1(proj1 Gr f IfG))(eq_sym E0)). }
subst r.
assert(Trf:YaM en top0 f).
{ apply(YVi en hp top0 f);[|exact(proj1 S0e)].
apply(Yed s en hp f Trw DEn BEn).
intros b len cell Sg C;pose proof(Yil s hp f b len Trw Sg)as Bl.
apply OldEn;[unfold YA in C;lia|].
pose proof(Apl log YH b len(conj eq_refl eq_refl)Sg)as Sp;unfold YS,YA in *;lia. }
rewrite TxCell in Gc by(cbn in Iof;destruct Iof as[<-|[<-|[<-|[]]]];lia).
rewrite Sf in Gc;injection Gc as Ea.
rewrite(Ya6 en top0 top0 r0 f(proj1 Tr0)(proj1 Trf)(eq_sym Ea)).
exact(proj2 Gr outer f IoG IfG(fun E0=>Nf(eq_sym E0))). }
assert(ApTx:Yat(fun b n0=>b=tx /\n0=72)outer)by(intros b n0 c0 k[-> ->]Sg;exact(proj2(proj1 Gr outer IoG)tx 72 c0 k Otx Sg)).
split;[|split].
- exact(Ygsu en u tx log(rn+n2w 1)%w top0 outer addr v true OHen H0e A0e(proj2 S0e)Cen Men(proj1 Tre)Tn' Kn
(fun Hf=>ltac:(discriminate Hf))Tx TxTop Low LogTop Cc
ApTx
(YHK s hp log outer TrO LogO)Own Run2 Cu).
- pose proof(Yu7 en u outer top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x Rg Cx;rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1 & B2);exact(OldEn x B1 B2).
- destruct(Yadt en u top0 outer v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct & Lt).
exists top0;split;[unfold Yo in *;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq & Wq & Wide & _);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
pose proof Dir' as(Ts' & _ & _ & Atp & Htp & Ltp & _).
pose proof(Yc7 t stop top Pt Htp)as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qah.Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ts,Ts';reflexivity).
destruct(Yc7u s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L outer outer top Lay Gr Ne Io Pt At' Span Gbs Gts Dom Byt Kt
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt & Et).
exists prior;split;[exists c|exact FloorKeep];refine(conj Nt(conj Capt(conj _(conj _(conj Rt(conj Ot(conj Et Cv))))))).
- exists top,outer,rws;split;[exact Reg|split;[lia|split;[exact Id|split;[exact Dir'|split;[exact Ptrt|split;[exact Keyst|exact Innert]]]]]].
- rewrite<-Id;apply(YdB8 t tx log(Yv outer)rws prior);[intros p0 Rp;apply Reg;exact Rp|exact Tgt].
Qed.
End QbzP.

Module QbjS.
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
Import QaA QlV QjB Qa6Q QaV2 QaNl QY QT Qa2 QU QqH QEb Qqa Qp7 QaD Qj8 QQ Qa6 Qgr QOR QhJ QbW Qmy Qayq Qbf QaR QQ3 QN Qaq QdY Qar Qaz Qatu QaO Qsz Qad Qa4 Qeu Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yg1N {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_htab_set,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbD _ _(@Yms F key) (Yh guestFn_htab_set)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.




Lemma Yg1W {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 row key tab ret:
YZ s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->Ya s(strlit "t")tab ->Yj s tx(record_offset row)=Word tab ->
Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
List.In(record_offset row) [8;24;40;56] -> Yo s hp0 ->YagJ s t tx hp0.
Proof.
intros Tables Member M T Field Key V Body.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
pose proof(proj2 Slot)as WordAt;rewrite Field in WordAt;injection WordAt as ->.
pose proof(proj1(proj1 Group item In))as Re.
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Yc7 s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YUJ off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(Ybg s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya6 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YNg _ _ ND))as Dist.
assert(Ne:Yv item<>Yv q).
{ rewrite map_app in Dist.
refine(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite <-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(YjU s t hp item key(n2w 1)ret Re H Limit M T Key V Body b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
Qed.

Theorem YdVj {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret:
let buf:=YE bs in
let Rows:=fun st=>Ybs st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>YbB st ws row kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Yah bs tx ->w2n log+YH<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yj s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")buf ->
Ya s(strlit "value")(n2w 1) ->Rows s ->Cache s ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t /\Cache t.
Proof.
intros buf RowsP Cache M Order After(Ready & Index & Floor & Links)Field T K V Rows Prefix Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;now left).
destruct(Links spec Member)as(hp & item & H & Slot & Row).
change(Yj s tx 24=Word(Yv item))in Slot.
rewrite Slot in Field;injection Field as <-.
pose proof Ready as(h & _ & _ & _ & Ptr & Al & Limit & _).
pose proof(Yc7 s hp h H Ptr)as E;subst h.
assert(Size:Yas item=52).
{ destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first spec(Yv item)Ready Member Slot)
as(h & actual & Hp & _ & Addr & Binding & Actual & _).
pose proof(Yc7 s hp h H Hp)as E;subst h.
rewrite <-(Ya6 s hp hp actual item Actual(proj1 Row)Addr).
exact(proj1(proj2 Binding)). }
assert(Query:YIV(Yv item)(array_order(table_arrays_at item))
(YcT(table_arrays_at item))buf hp(Yas item)).
{ left;left;apply(Yb1I s bs tx spec item Floor Member(proj2 Order)Slot);lia. }
split.
2:{ exact(YbDt s t ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields spec item hp buf(n2w 1)ret
Prefix Member Slot Row H Al Limit Query M T K V Run). }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(YaCO s t bs pl rows n bo arr tx log builder msg fence first O transaction_fields spec item hp buf(n2w 1)ret
Tables BsR TxR MsgR Member Slot Row H Al Limit Query M T K V Run)
as(stop & target & Stop & (Grow & _) & _ & _ & _ & Own & Keep).
pose proof(Yg1W s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run
(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(Yc7 t stop top Stop Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(YaBp t stop _ O _(fun b len Own=>or_introl Own)Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yg1N s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YH a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End QbjS.

Module QbDm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qamw QjB QPb QaGd QY QT QaQ9 QaqP QU Qax Qdl Qp7 Qbjx QaD QQ Qa6 Qdc QeV Qd7 Qaf Qao Qaq6 QJ Qblz Qag QN QdY Qaz QaZ4 Qby Qam QAy.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation Yxy := (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaE clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yxy,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.


Theorem YdVl {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L ws item kb:
let Rows:=fun st=>Ybs st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>YbB st ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Rows en ->Cache en ->reached clear_storage en YHn caller ->
(forall z t ret tab,reached clear_storage en table_set z ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
Yj z tx 24=Word tab ->Ya z(strlit "t")tab ->Ya z(strlit "key")(YE bs) ->
Ya z(strlit "value")(n2w 1) ->Rows z ->Cache z ->
evaluate(table_set,z)=(Some(panSem.Return ret),t) ->Rows t /\Cache t) ->
Rows caller /\Cache caller.
Proof.
intros Rows Cache Map(Ready & Reads & Floor & Linked)Order Key High After R0 C0 At Setter.
set(P:=fun s=>Rows s /\Cache s).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Rs & Cs);split.
- refine(Yx7 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rs).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(Ya2G s t ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Cs). }
assert(Seed:P en)by exact(conj R0 C0).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YHn=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(YavQ clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YHn caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(Ydf _(@YbP F 10)p Good s t r
(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(@YbP F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcG s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YR3 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables & Indexes & Ordered & Links & _).
pose proof(Yeb s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YZb en z tx(proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz & Cz).
exact(Setter z t ret tab Entered Tz Field T(YbcF en s p xs(YE bs)ls rt
(proj1 Map)Key Fit Visit Here Enter)V Rz Cz Run).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcG s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en Yxy z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yxy
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(Yjn z t(YE bs)ret Code Installed Fit Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz & Cz).
split.
* exact(YDo z t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
(proj1 Order)High After Names Domain Byte Words Rz).
* exact(Y0N z t ws item kb bs pl rows n bo arr tx log builder msg fence first Cz Order Names Domain Byte Words).
Qed.
End QbDm.

Module Qau2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qamw QjB QbDk QbDl QbzP QbjS QbDm QPb QeD Q8u Qas QY QT QP5 QaQ9 QU QbwT Qp7 QaD QQ Qa6 Qab QJ Qac Qag Qaa QN QdY QG Qaz QaZ4 Qby QaO.
Import QJu.
Import Qnl Qnt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).



 
Theorem Ycij start u t ret L ws item kb:
mapped start ->reached QG.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
YuH log L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall a b:S,Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra & Ca);split.
- refine(Yx7 a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(Ya2G a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yatm u t ret(proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same u t Early Domain Byte(conj Ru Cu)).
- assert(Pre:P caller).
{ refine(YdVl u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YdVj x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).
refine(Same last t(f_equal(@Yx _)Exit)(f_equal memaddrs Exit)(f_equal be Exit)_).
pose proof Init as(Ready & Reads & Floor & Links).
destruct(YR3 u caller YHn(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
pose proof(Yeb caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YVF u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
pose proof Rz as(prior & (rn & State) & _).
pose proof State as(_ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Field) & _) & _) & _).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
destruct(Ydsf z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(path_mapped _ _ _ _ M Path)Before After High T K(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))
as(_ & _ & _ & Updates).
pose proof(YeCu QG.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
M ltac:(lia)ltac:(lia)Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(YfQa start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb
M Before ltac:(lia)After T K Rz Base Span Cz Gap RM Path Eval).
Qed.

Theorem YcLu start u t ret L ws item kb:
mapped start ->reached QG.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
Ygj bs pl bo tx log msg fence L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(Ycij start u t ret L ws item kb
M Visit Base Span(YcU6 bs pl bo tx log msg fence L item Gap)).
Qed.

Theorem Yh6J start u t ret ca L ws item kb:
mapped start ->reached QG.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
YuH log L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
Ya u(strlit "addr")ca ->(YcL bs ca \/YiV u bs tx msg fence first ca) ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After(RM & Index & Floor & All)Key Ru Cu Arg Read Run.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YfFJ start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
exact(Ycij start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
Qed.

Theorem YfFK start u t ret ca L ws item kb:
mapped start ->reached QG.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
YuH log L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
Ya u(strlit "addr")ca ->Ycv bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After Live Key Ru Cu Arg Read Run.
exact(Yh6J start u t ret ca L ws item kb M Visit Base Span Gap Order High After Live Key Ru Cu Arg
(QNS.YMD _ _ _ _ _ _ _ Read)Run).
Qed.

Theorem commit_layout start u t ret ca L ws item kb:
mapped start ->reached QG.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
Ygj bs pl bo tx log msg fence L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
Ya u(strlit "addr")ca ->Ycv bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(YfFK start u t ret ca L ws item kb
M Visit Base Span(YcU6 bs pl bo tx log msg fence L item Gap)).
Qed.
End Loss.
End Qau2.

Module QaNt.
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
Import QaA QjB QcHn QPl QaBF Qas QKl Qqa Qan Qp7 QaD Qj8 QdL Qbf QaG QN Qaq Qar Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YbZz {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,Y5W bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep(stop & Pt & At & Span).
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r & b & len & I & Seg & Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(YbEm s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:YcS t stop(YR bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.

 
Theorem fresh_layout {F}(x z:state 64 F)hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb:
let builder:=BuilderKeyBuffer buf in
fresh_output x z hp stop ->w2n YF<=w2n bs ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybs z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
YbB z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Out Floor WsLow Before After Rows Cache.
split.
2:{ exact(Yf1i x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor ws item kb WsLow Cache). }
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(Yc7 x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(YbZz x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(fresh_globals _ _ _ _ Out(strlit "bs")ltac:(discriminate)) (fresh_globals _ _ _ _ Out(strlit "ts")ltac:(discriminate))_(ex_intro _ stop(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))))).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(fresh_low _ _ _ _ Out);
try solve[unfold YA in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(Ycu x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YA in Cell;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End QaNt.

Module QaeT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaA QaCJ QjB QhC QaBY QeD QbGS QbOV Qbb Qas QT QU Qan Qp7 Qaj QaD Qhk QaI QQ Qa9 Qai Qbn QJ Qcn QeR QbW Qaa Qaf3 QaG QN QdY Qar QG QaO Qad Qbm QaT Qcd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.

Import ListNotations.
Local Opaque evaluate guestAst Yi.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first /\ YbS s bs tx ->w2n key+27<=w2n bs+80 ->YdQ s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaC])old YaC b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Theorem Yffd input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo items key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
let C:=fun x=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yba start ws ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybu y bs pl rows n bo arr tx log builder msg fence first ->
Ya y(strlit "addr")key ->Ycv bs tx msg fence first y key ->
R y ->C y ->R z /\C z.
Proof.
intros D start main builder R C Sys Path U P Run Bound Work Sponge Before After(Tables & Ix & _)A Key Rows Cache.
destruct Key as[Sep|New].
- assert(Mode:YdQ y bs tx key).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key(conj Tables Ix)Low)|now left]. }
destruct(YfL y bs tx key Ix Mode)as(Kp & Kb).
split.
+ exact(YavV input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound Sponge Before After key Kp Kb A Rows).
+ exact(YaOf input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkJ y bs tx msg fence first key
New Ix)as(Tx & Bl).
split.
+ exact(Yb85 input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+ exact(YdSe input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
Qed.
End QaeT.

Module QbzQ.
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
Import QaQn QfI Qbe QaB QY QT QU Qvz QQ QanS Qab Qac Qag Qaf QJ Qbs QN QdY QadL Qad Qbo Qam QawJ Qav Qae.

Open Scope N_scope.

Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y7w(strlit "r"))
(Seq add_amount(Seq(YaqB(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yh guestFn_u256_add,fields)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Ykzp {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YPO _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(YaB(Y7w(strlit "r"))_ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(Yagt before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaB add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(YcW copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(YN _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@YsA F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yl sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in *;rewrite Bind;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YbCk copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(YaB(YaqB(strlit "r"))_ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YbWz sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yaa hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(YbAH sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YP _ _ _ _ Write(YP _ _ _ _ Add(YP _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);intros name Diff;rewrite Names,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaB commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply YoG in Return;subst finish.
destruct(YcW updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(Yai updated _ _ _ _ _ _ _ _(YN _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End QbzQ.

Module QbrH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa6G.
Import QT QBZ QU Qbpv Q6Q QaD QNI QaM QQ Qa6 Qab Qe7 Qd7 Qag Q4K Qaf Qao QJ Qbv Qaa QN QdY Qaz Qby Qam.

Import QbzQ.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target YakY[]move=Some receiver_balance_suffix /\
YakY receiver_balance_suffix=true /\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qav4 Qbpu Qbm1 Qbm0 Qbo Qad Qae Qc5 QeV QaV.
Import alignment.
Local Example move_writer_decls:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
Yeu(strlit "acct_copy")=true /\Yeu(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QjN Qac.
Local Opaque Yi.
Theorem Yd2B {F}(en t:state 64 F)(R:state 64 F->Prop)ret:
mapped en ->R en ->
(forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
(forall p args,YJ p getter args ->YcC move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(YgP _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(YaZs en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ya0V en pre R M Init Same Read At)as Before.
destruct(YaZq en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YP _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(YcG x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(YaZn u y h v Mx Ptr Al Max Body)as Frame.
destruct(Yaur u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YP _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ destruct(YcG x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbQ _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Ykzp s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(Yjy _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbrH.

Module Qcji.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import QjB QaTf Qavl Qay7 Qbci QhC Qbnt Qau2 QaNt Qa9L QawR QazL QPl Qf3 QeD Qa1U QaAE QAs Qb9 Qvg QaeT QbrH QNR QDP Qas QT QBZ QU Qc5 Qan Qaj Qvz Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Qaf QJ Qcn Qaa QN QdY QG Qaz Qby Qam QAy QaJe Q1m.
Import Qaht.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem Yhjs input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Step en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Yb4 en bs tx msg fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Step fin.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>Step x /\ R x /\ YKi en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,QjB.YbB origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qcn.Yba start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
refine(proj1(_:P fin)).
apply(Yd2B en fin P value M(conj Initial(conj Live(YuU en en bs tx msg fence first eq_refl eq_refl eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Old & Tables & Word);split.
{ apply(Y5P origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(YCu en x y bs tx msg fence first Word(YuU x y bs tx msg fence first Same Domain Byte)).
- intros x(_ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My(Old & (Tables & Idx & Floor & Links) & Word)Frame Upper Keys;split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)
Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YCu en x y bs tx msg fence first Word(conj _(Yxg x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y20 x y tx msg hp top Ptr Pt(proj1 Span)
Dom Byte(marked_links x tx Links)_).
exact(Ybjv x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Old & Tables & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb1 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key /\
(YcL bs key \/Yb4 z bs tx msg fence first key)).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\YKi z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(Y0m input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(Ybdb input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(Yaf3 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YbEL input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(Yffd input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YCu en x y bs tx msg fence first Word
(YCu x z y bs tx msg fence first(YuU x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Old & Ready & Word)Run.
assert(Lift:forall key,YcL bs key \/Yb4 en bs tx msg fence first key ->
Yol tx key \/Yb4 u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(Yc38 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
split.
{ pose proof(Ym2 en u move(Yh guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key /\Ycv bs tx msg fence first u key).
{ destruct(YND en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key & A & Read).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(YkR origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
exact(conj New(YCu en u last bs tx msg fence first Word Upper)).
Qed.
End Qcji.

Module Qcjj.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJn QjY Qa9L QazL QE0 QTC QS3 QeD Qb9 Qvg Qcji Qiw Qht QeH Qas QT Qah QU Qau Qan QaK QaU Qaj Qba Qnl QaD Qzu Qb4 Qbk QQ Qa6 Qab Qai Qc8 Qaf Qao Qs2 QJ Qac Qag Qaa QN QdY Qa3 QG Qaz Qby.
Import Qaht.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YjJK input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Step en ->Step t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(Yhjs input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem YdrV input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeb s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YasQ input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(YjJK input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgF x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)).
Qed.
End Qcjj.

Module QaE7.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QahK Qavl Qbci QhC QaCM Qbgo QaZ8 QbDa QayS QbzB QS3 QeD QaAE QbwH QAs QbwI Qb9 QNR Qiw QT QU Qan QaK QZ Qnl Qhk QaM QQ QbZ Qa6 QbS Qab Qai QJ Qac Qag QjA Qaa QN Qaq QdY Qa3 QG Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YacG input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark YafN x opcode h ->
Yrk o x bs tx msg fence first.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yeb o h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
set(Pred:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u /\Yrk o u bs tx msg fence first).
refine(proj2(Ydjm h x ev J M(proj1(proj1(proj1(proj2(proj2 B)))))Fr
(conj Init(Yu6 o h _ _ _ _ _ Eq))_ _ _ At)).
- intros u z E(T & A);split.
* exact(Yeb u z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)T).
* exact(Ypv o u z _ _ _ _ _ A(Yu6 u z _ _ _ _ _ E)).
- intros u z Op _(T & A);split;[exact(Ydc9 u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G & Dm & Byte & W).
pose proof(proj1 T)as(hp & _ & _ & _ & H & Al & Cap & _).
refine(Ypv o u z _ _ _ _ _ A(Yxg u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
* unfold Yo;now rewrite G.
* split;[apply N.le_refl|exact Cap].
* intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.

intros site x f args body ls rt z v At Here Name En Call(Tables & Prev).
enough(Both:Pred z /\Yrk x z bs tx msg fence first)
by exact(conj(proj1 Both)(Ypv o x z _ _ _ _ _ Prev(proj2 Both))).
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|Name].
{ destruct(YaJK input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj T(proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
split;[exact(YbXQ x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)_).
exact(YbA2 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
* exact(YbB4 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
* pose proof(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(YfL y bs tx _(proj1(proj2 Ty))Mode)as(Tx & Bl).
refine(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)_).
exact(Ybnq input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+ destruct(Y8K input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
split.
* exact(YdPB input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
* destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:YKi c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(Ybdb input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)
(Yaf3 input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(YbEL input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl
(Yb2 x c bs tx msg fence first key(Ya1 x c bs tx msg fence first eq_refl)K)Tc)). }
exact(Ypv x c z _ _ _ _ _(Yu6 x c _ _ _ _ _ eq_refl) (proj2 Cov)).
Qed.
End QaE7.

Module QbzR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qaht QbeE QaCL QY QT QoU QZ Qap Qf7 QaE QQ QxN QfB QJ QN Qaq Qar QG Qad Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

 
Lemma YbPI {F}(s x:state 64 F)ev rec l a:
Ycp s ev rec ->YG ev ->Yj s ev 88=panSem.Word l ->
Yadw s x ev ->w2n a+8<=scratchStart ->
(forall data cap,Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->
w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
Yiy x ev(fun p=>p=a \/p=(ev+n2w 88)%w).
Proof.
intros(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Ptr & Len & Cap) & Floor & Gap & Pos & Fit & Top & _) & _)
(_ & Roof & _)Name(Pub & Head)Low Away.
rewrite Name in Slot;injection Slot as <-.
change scratchEnd with 2965299200 in Roof.
specialize(Head l Name).
exists l,data,n,cap;split;[exact(eq_trans Pub Name)|].
split;[unfold YfF;repeat split;rewrite Head by(cbn;auto);assumption|].
refine(conj Floor(conj Gap(conj Pos(conj Fit(conj Top _))))).
intros p Choice Cell.
destruct Cell as[(i & I & ->)|Range].
- assert(Bd:i<=16)by(cbn in I;lia).
destruct Choice as[E|E];apply(f_equal w2n)in E;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct Choice as[->| ->].
+ destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Away data cap Ptr Cap ltac:(pose proof(w2n_lt l);lia)D);lia.
+ rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem Yiz1 input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG ev ->YD s ev ->YD x ev ->Ycp s ev rec ->
Yj s ev 88=panSem.Word l ->Yadw s x ev ->
Yo x hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->
YcOi s bs pl bo tx log msg fence L item ->
List.In r L ->YV r b len ->YA b len a ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit Low(_ & Apart)I Seg Cell Run.
refine(YXr input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit Low _ Run).
refine(YbPI s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
assert(Alloc:YcJ s ev data(8*cap)).
{ right;exists l,cap;auto 8. }
specialize(Apart ev E r I data _ b len Alloc Seg).
unfold YS in Apart;unfold YA in Cell;lia.
Qed.
End QbzR.

Module Qcur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QcH QbeE QbzR QaCL Qf3 Q1H Qvg QDP QY QT Qap Qf7 QaE QQ QJ QN Qaq QG Qad Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Theorem YizO input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item b len:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG ev ->YD s ev ->YD x ev ->Ycp s ev rec ->
Yj s ev 88=panSem.Word l ->Yadw s x ev ->
Yo x hp ->w2n hp<=w2n Yy ->w2n bs<=w2n msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YaA s ws item ->YaA x ws item ->YnD ws item b len ->YA b len a ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit BM
(w & row & L & _ & _ & Placed & Loc & Prefix & _) ((Res & _) & Clear & _)Seed
(h & Ptr & _ & _ & Ws & Cache)Seg Cell Run.
destruct(live_cache_unique s ws item w row Seed(proj1 Prefix))as(-> & ->).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Ykw x hp ws item Ws Cache b len Seg)as(_ & _ & End).
unfold YA in Cell.
refine(YXr input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit ltac:(lia)_ Run).
refine(YbPI s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
destruct(Res ev E l data cap Slot Data Size Small Heap)as(Above & _).
destruct Seg as[(-> & ->)|Seg].
+ destruct(YkR s ws bs item Seed Placed);lia.
+ destruct(Loc b len Seg)as[Before|After];[lia|].
assert(Apart:YS data(8*cap)b len).
{ apply NNPP;intro Bad;apply(Clear ev E).
exists ws,item,data,(8*cap),b,len;split;[exact Seed|split;[right;exists l,cap;auto 8|auto 8]]. }
unfold YS in Apart;lia.
Qed.
End Qcur.

Module QcaT.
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
Import QbeE QbzR QaCL QaBF Qb9 QGm QY QT Qap Qf7 QaE QaD QdL QQ QJ QeX QaG QN Qaq QG.
Open Scope N_scope.

Import ListNotations.

Local Opaque Yi evaluate.

Lemma YcO9 input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG ev ->YD s ev ->YD x ev ->Ycp s ev rec ->
Yj s ev 88=panSem.Word l ->Yadw s x ev ->
w2n log+YH<=w2n tx ->Yjs s bs tx msg fence first ev ->
Yb1 s x bs tx msg fence first ->
Yf5 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Y5W bs tx msg log((old++fresh)++warm)a ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live L Head After Res Pres Lay A Run.
pose proof(Ysq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
pose proof Lay as(Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd).
assert(Low:w2n a+8<=w2n hp)by(destruct A as[Cell|J];[now apply Below|unfold YA in J;lia]).
refine(YXr input ctxt s0 k x t ev hp ret a D M Visit Fr Ex Hp Hi Low _ Run).
refine(YbPI s x ev rec l a Live Fr L Head _ _).
- change(w2n hp<=scratchStart)in Hi;lia.
- intros data cap Data Size Small Heap.
destruct(Res l data cap L Data Size Small Heap)as(Above & owns & Rt & O).
destruct A as[A|J];[|unfold YA in J;lia].
destruct(YaZf x bs tx msg fence first owns data _(Pres owns Rt)O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YZk x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YZk x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YZk x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
End QcaT.

Module QbOX.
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
Import QaA QaBF QKl Qqa Qp7 QaD Qj8 QdL Qbf QaG QN Qaq Qar Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma YclP {F}(s t:state 64 F)stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,Y5W bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->
Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=scratchStart ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r & b & len & I & Seg & Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(YbEm s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:YcS t stop(YR bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QbOX.

Module Qdv6.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qig QcH Qaht Qcur QbeE QaFT QcaT QbOX QbzR QaBF Q1H Qa63 Qvg Qas QY QT Qah Qa2 Qap Qf7 QaE QaD QdL QQ Qab QJ QmP QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Theorem YizU input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG ev ->YD s ev ->YD x ev ->Ycp s ev rec ->
Yj s ev 88=panSem.Word l ->Yadw s x ev ->
w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YYk s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & Align & Lim & BT & TF & FM & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(Y9r x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(YcO9 input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After(proj1(proj1 Packet)ev E) (Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
split.
- refine(YclP x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;destruct I as[<-|[<-|[<-|[]]]].
* exact(YbD _ _(Ybw(strlit "journal_n")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
* exact(YbD _ _(Ybw(strlit "journal")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
* exact(YbD _ _(Ybw(strlit "journal_cap")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+ intros a[[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold Y5W,YhQ;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(YOw x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
exact(Yiz1 input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(unfold YA in Cell;lia)Gap I Seg Cell Run).
- split.
+ pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yh4 x t hp top ws item C0(proj1 Span)_ Dom Byte _).
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_emit_transfer_log,x)(proj1 Mx)eq_refl _ _ Run).
* intros base len a R W.
exact(YizO input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item base len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(lia)Layout Packet(proj1 Prefix)Cx R W Run).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Yqk x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End Qdv6.

Module Qcjk.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qaht QHw QazL QayS QaE7 Qdv6 Qax4 Q1H QaA9 QeD Qb9 Qvg Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YdrQ input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(YacG input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.
refine(YizU input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Layout Good _
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Call).
intros _ owns Rt;exact(Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End Qcjk.

Module Qdv7.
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
Import alignment.
Import SourceSemantics Parameters.
Import QcH Qaht QbOX Qf3 QaBF Q1H QGm Qvg QDP Qas QoU QaE QaD Qj8 QdL QeX QaG QmP QaR QN Qaq Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

 
Theorem Yj1Z {F}(start s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(X:word 64->N->Prop)cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YD s ev ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcJ s ev base len /\w2n msg+176<=w2n base /\
exists owns,YZ x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->Step t.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(Hp & Align & Lim & BT & TF & FM & F4 & F5 & BG & TG & L1 & L2 & L3 & Gr & _).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ysq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YA in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_ & Above & owns & Rt & O).
destruct A as[A|J];[|unfold YA in J;lia].
destruct(YaZf x bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YZk x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YZk x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YZk x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split.
- refine(YclP x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;apply Keys;cbn in I|-*;tauto.
+ intros a[[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold Y5W,YhQ;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(YOw x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
apply Frame;[unfold YA in Cell;lia|].
intros d size Hit.
pose proof(proj2 Gap ev E r I d size b len(proj1(Owned d size Hit))Seg)as Clear.
unfold YS in Clear;unfold YA in Cell;lia.
- split.
+ destruct Layout as(w & row & L0 & _ & _ & _ & Loc & C & _).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 C))as(-> & ->).
pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold Yo in Hp,H0;rewrite Hp in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yh4 x t hp top ws item C0(proj1 Span)_ Dom Byte _).
* apply Keys;cbn;tauto.
* intros base len a R W.
destruct(Ykw x hp ws item Low C0 base len R)as(_ & _ & End).
unfold YA in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc & Above & _).
destruct R as[(-> & ->)|Seg].
-- destruct(YkR s ws bs item(proj1 Prefix)Placed);lia.
-- destruct(Loc base len Seg)as[Before|High];[lia|].
assert(Off:YS d size base len).
{ apply NNPP;intro Bad;apply(proj1(proj2 Packet)ev E).
exists ws,item,d,size,base,len;exact(conj(proj1 Prefix)(conj Alloc(conj Seg(conj Above(conj High Bad))))). }
unfold YS in Off;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Yqk x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End Qdv7.

Module Qdv8.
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
Import Qay7 QaEg QbYl Qaht QHw QazL Q1H Qdv7 Qb9 Qvg QdP QcA QY QT Qa2 QBm Qce Qap Qf7 QaE QaD QBT QQ Qh3 Qab Qbq Qao QJ QeX QjA QN QhU Qa3 QcZ Qhz Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YipT {F}(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>YmK s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->Yb1 s x bs tx msg fence first ->Q x ->
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Q t.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:Yo y cursor)by exact P.
destruct(YF6(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(YYJ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(Yj1Z start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb(Yef s ev)cursor top
Es After Layout Packet(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Py Pt Al(conj More Cap)D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ exact(YbD _ _(Ybw(strlit "journal_n")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "journal")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "journal_cap")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "ws")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own & Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya1 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(YbFv s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End Qdv8.

Module Qcjl.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qdv8 QaH2 Qaht QHw QayS QaE7 Qax4 QauF Q1H Qa8v QaA9 QaFF QeD Qb9 Qa8w Qvg Quw Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QmP QN QdY Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YdrP input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yq4 msg tx s ->YfO s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yiz u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YacG input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Ybjh input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YipT boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End Qcjl.

Module QbpG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qa9L Qcjc Qcjd QazL Qcje QeD Qvg Qas QT Qfq Qan QaK Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac QN Qa3 QG.
Import Qcjj Quw QauF.
Import Qaht.
Import Qcjk Q1H.
Import Qcjl.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem YcOk input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yq4 msg tx s ->YfO s tx ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->
Step t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(YisY s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec
M(proj1 St)Site Fetch Fr Gap(Ycz s ev rec St)Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YdrY s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YdrO input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(YdrT input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(YdrV input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrQ input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrP input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbpG.

Module Qdv9.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcH Qa9L Qa05 Qf3 Q1H QaUz QGm QblB Q8u Qvg Qas QatP QoU QaE Qbp QmP QN Qad.
Import Qaht.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

 
Lemma Yitk {F}(start s t:state 64 F)ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->YD t ev ->Yo s hp ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->
Yjs t bs tx msg fence first ev ->YaPc t ->
YmK s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old E Et Hp Origin Log Capacity Step.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old E)
as(ws & item & L & Placed & Gap & Common & Prefix).
destruct(Step ws item L Placed Gap Common Prefix)as(Preserved & Cached).
pose proof(proj2 Gap ev E)as Apart.
pose proof(proj1(proj2 Old))as Clear.
split;[split|split;[|exact Capacity]].
- intros e Ae;rewrite(Id e Ae);exact Log.
- intros e Ae;rewrite(Id e Ae).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Preserved _).
intros r I b len c k Alloc Seg.
destruct(Origin b len Alloc)as[Prev|Fresh];[exact(Apart r I b len c k Prev Seg)|].
destruct Common as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct Prefix as(_ & _ & _ & h & old & fresh & warm & Lay & _).
pose proof(proj1 Lay)as H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
right;refine(N.le_trans _ _ _ _ Fresh).
exact(YOw s hp r c k(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg).
- intros e Ae(w & q & b & len & c & k & Cache & Alloc & Seg & Low & Above & Bad);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Cached)Cache)as(-> & ->).
destruct(Origin b len Alloc)as[Prev|Fresh].
+ apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj(proj1 Prefix)(conj Prev(conj Seg(conj Low(conj Above Bad))))).
+ destruct(proj1 Prefix)as(h & H & _ & _ & Ws & C0).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Ykw s hp ws item Ws C0 c k(or_intror Seg))as(_ & _ & End).
apply Bad;right;lia.
Qed.
End Qdv9.

Module QbeI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjY Qa9L QbpG Qdv9 QauF Q1H QbrD Q4v Qa63 Qvg Qas QY QT Qan QaK QaE Qaj QuH QaD QQ Qbp Qab Qai QJ QjA Qaa QaG QaR QN QG Qad.
Import Qaht.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Loss.
Context(s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(YmK s t bs pl rows n bo arr tx log buf address msg fence first lo kb).

Definition YaUR ev(hp:word 64):Prop:=
(forall b len,Yef t ev b len ->Yef s ev b len \/w2n hp<=w2n b) /\
forall l data cap,Yj t ev 88=panSem.Word l ->Yj t l 0=panSem.Word data ->
Yj t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(Yj s ev 88=panSem.Word l /\Yj s l 0=panSem.Word data /\Yj s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data /\2<=cap /\
exists owns,YZ t bs tx msg fence first owns /\owns data(8*cap)).

Lemma Yi2Z start ev hp:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->YD t ev ->Yo s hp ->w2n msg+176<=w2n hp ->
YYk s t bs pl rows n bo arr tx log builder msg fence first ->
YaUR ev hp ->Step ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old Act Et Hp Low Pres(Del & Vector)Keep.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old Act)
as(ws & item & L & Placed & Gap & Rows & Prefix).
destruct(Keep ws item L Placed Gap Rows Prefix)as(_ & _ & _ & _ & top & prev & fresh & warm & Lay & _).
assert(Tables:Yak t bs pl rows n bo arr tx log builder msg fence first)
by(exists top,prev,fresh,warm;exact Lay).
specialize(Pres Tables).
refine(Yitk start s t ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout Old Act Et Hp _ _ _ Keep).
- intros b len[D|(l & c & S0 & Data & Size & Small & Heap & Len)].
+ destruct(Del b len D);[left;now left|now right].
+ destruct(Vector l b c S0 Data Size Small)as[(A & B & C)|(Above & _)];[left;right;exists l,c;auto 8|now right].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A & B & C)|(Above & _ & Own)].
+ destruct(proj1(proj1 Old)ev Act l data cap A B C Small Heap)as(Floor & owns & T & O).
split;[exact Floor|exists owns;exact(conj(Pres owns T)O)].
+ split;[lia|exact Own].
- intros e E l data Slot Data Tiny.
assert(e=ev)by(unfold YD in E,Et;rewrite Et in E;now injection E).
subst e;destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))
as[(A & B & C)|(_ & Impossible & _)];[exact(proj2(proj2 Old)ev Act l data A B C)|lia].
Qed.






End Loss.
End QbeI.

Module Qdwa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbOb QaMW Qlb QlG QY QT Qah QaEB QbaV Qax Qce QZ Qap QaE QQ QxN Qab Qf1 QfB Qaf Qao QJ QN QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.

Lemma Yiz3 input ctxt s0 k en t ev l hp top rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->Yo t top ->
Yj en ev 88=panSem.Word l ->
Yiy en ev(fun p=>p=(ev+n2w 88)%w) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
Yj t ev 88=panSem.Word l /\Yauh en t l(w2n hp)top.
Proof.
intros D start M Enter Fr Ev H Hi Pt Slot Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Ybef en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- unfold Yj,Yauh;unfold Yj;rewrite(f_equal fst Same:memory t=memory en).
split;[exact Slot|intros;now left].
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QaEB.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QaEB.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QaEB.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YaNE input ctxt s0 k en x ProofBatch0082.QaEB.log_site ProofBatch0082.QaEB.log_args p D(proj1 M)Enter High At(conj eq_refl eq_refl)). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Layout as(q & data & n & cap & Pub & (Data & Len & Size) & Above & Gap & Rest).
rewrite Slot in Pub;injection Pub as <-.
assert(Sx:Yj x ev 88=panSem.Word l).
{ unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot. }
assert(Vx:YfF x l data n cap).
{ unfold YfF,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).

set(y:=set_locals ls(dec_clock x)).
assert(Pz:Yo z top)by(unfold Yo in *;rewrite(f_equal snd Same:globals t=globals z)in Pt;exact Pt).
assert(Owned:Yiy y ev(fun p=>p=(ev+n2w 88)%w)).
{ exists l,data,n,cap;exact(conj Sx(conj Vx(conj Above(conj Gap Rest)))). }
split.
+ unfold Yj;rewrite(f_equal fst Same:memory t=memory z).
rewrite(proj2(YcfF y z ev entry h v(fun p=>p=(ev+n2w 88)%w)Mx Fr Ptr(proj2 Bound)
ltac:(intros p Eq;right;rewrite Eq,Off;lia)eq_refl Owned Name Log Ex)_ eq_refl);exact Sx.
+ refine(YcE4 en z t l(w2n hp)top top _(N.le_refl _)_).
2:{ intros;unfold Yj;now rewrite(f_equal fst Same:memory t=memory z). }
refine(Yfhn en y z ev l(w2n hp)h top(fun _=>False)entry v
Mx Fr Name Log Sx(proj1 Bound)_ _ Pz Ex).
* exists data,n,cap;refine(conj Ptr(conj(proj2 Bound)(conj Vx _))).
destruct Rest as(Pos & Fit & End & _);repeat split;try assumption;contradiction.
* refine(YcE4 en en y l(w2n hp)hp h(YbAR _ _ _ _) (proj1 Bound)_).
intros i I;change(Yj x l i=Yj en l i);unfold Yj.
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);reflexivity.
Qed.
End Qdwa.

Module QcaU.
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
Import alignment.
Import SourceSemantics Parameters.
Import QbeE QaFT QcaT Qdwa QbX6 QaBF Qb9 QGm QY QT Qa2 Qap Qf7 QaE QaD QdL QQ QxN Qab QfB QJ QaG QaR QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Definition Ybmq {F}(s t:state 64 F)ev l(hp:word 64)bs tx msg fence first:Prop:=
Yj t ev 88=panSem.Word l /\
forall data cap,Yj t l 0=panSem.Word data ->Yj t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(Yj s l 0=panSem.Word data /\Yj s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data /\2<=cap /\
exists owns,YZ t bs tx msg fence first owns /\owns data(8*cap)).

Lemma Ydeb {F}(s x t:state 64 F)ev l hp bs tx msg fence first:
Ybmq s x ev l hp bs tx msg fence first ->Yadw x t ev ->
Yb1 x t bs tx msg fence first ->Ybmq s t ev l hp bs tx msg fence first.
Proof.
intros(Slot & Post) (Pub & Head)Keep.
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Head l Slot)in Data,Size by(cbn;auto).
destruct(Post data cap Data Size Small)as[Prev|(Above & Big & owns & Rt & O)];[now left|right].
exact(conj Above(conj Big(ex_intro _ owns(conj(Keep owns Rt)O)))).
Qed.

Theorem YfSR input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log builder msg fence first cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG ev ->YD s ev ->YD x ev ->Ycp s ev rec ->
Yj s ev 88=panSem.Word l ->Yadw s x ev ->
w2n log+YH<=w2n tx ->
QGm.Yjs s bs tx msg fence first ev ->
Yj s l 16<>panSem.Word(n2w 1) ->
Yb1 s x bs tx msg fence first ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
Yo x cursor ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
Ybmq s t ev l cursor bs tx msg fence first.
Proof.
intros D start M Visit Fr E Ex Live Slot Head After Res Big Pres(hp & old & fresh & warm & Lay)Ptr Run.
assert(cursor=hp)by(unfold Yo in Ptr;rewrite(proj1 Lay)in Ptr;now injection Ptr).
subst cursor.
pose proof Lay as(H & Align & Lim & BT & TF & FM & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(Y9r x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(YcO9 input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After Res Pres Lay Cell Run). }

pose proof(Yqk x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K)))as Post.
destruct Head as(Pub & Fields).
assert(Owned:Yiy x ev(fun p=>p=(ev+n2w 88)%w)).
{ destruct Live as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & Low & Gap & Pos & Fit & End & Clear) & _).
rewrite Slot in S;injection S as <-.
exists l,data,count,cap;split;[exact(eq_trans Pub Slot)|].
split;[unfold YfF;repeat split;rewrite(Fields l Slot)by(cbn;auto);assumption|].
refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p Eq;apply Clear;now left. }
destruct(Yiz3 input ctxt s0 k x t ev l hp top ret D M Visit Fr Ex H Lim Pt(eq_trans Pub Slot)Owned Run)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[(D0 & C0)|(Floor & End & Wide & BigCap)].
- left;rewrite(Fields l Slot)in D0,C0 by(cbn;auto);auto.
- right;split;[exact Floor|split;[exact Wide|]].
destruct BigCap as[Large|Tiny];[|rewrite(Fields l Slot)in Tiny by(cbn;auto);contradiction].
exact(proj2(Yb8Z x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data(8*cap)
Lay Post Floor ltac:(lia)End)).
Qed.
End QcaU.

Module Qcus.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QHw QbeI QayS QaE7 QcaU Qax4 Q1H QaA9 QeD Qb9 Qvg Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac QjA Qaa QN QdY Qa3 QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YfPd input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s hp ->Ybmq s z ev l hp bs tx msg fence first.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(YacG input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.

destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables & Cov & _).
destruct(Cov hp Hp)as(cursor & Ptr & Grow & _).
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & _) & _).
rewrite Slot in S;injection S as <-;exact(proj2(proj2 Good)ev Ev l data Slot V0). }
destruct(YfSR input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After
(proj1(proj1 Good)ev Ev)Big
(fun owns Rt=>Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt)))
(proj1(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
Ptr Call)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above & Rest)];[now left|right;split;[lia|exact Rest]].
Qed.

Lemma Yi2X s t ev l hp bs tx msg fence first:
Yj s ev 88=panSem.Word l ->
(forall b len,Yef t ev b len ->Yef s ev b len \/w2n hp<=w2n b) ->
Ybmq s t ev l hp bs tx msg fence first ->
YaUR s t bs tx msg fence first ev hp.
Proof.
intros Slot Back(End & Post);split;[exact Back|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as <-.
destruct(Post data cap Data Size Small)as[Old|New];[left;auto|now right].
Qed.
End Qcus.

Module QbOY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcus QbeI QcaU Qax4 Qb9 QY QZ Qf7 Qbp QjA QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Headers.
Context(s:S)(ev l hp bs tx msg fence first:word 64).
Definition YaHG(x:S):Prop:=
Yj x ev 136=Yj s ev 136 /\
(forall b len,Yef x ev b len ->Yef s ev b len \/w2n hp<=w2n b) /\
Ybmq s x ev l hp bs tx msg fence first.

Lemma Yi2r:Yj s ev 88=panSem.Word l ->YaHG s.
Proof.
intros Slot;split;[reflexivity|split;[auto|]].
split;[exact Slot|intros;now left].
Qed.

Lemma YexU x:Yj s ev 88=panSem.Word l ->YaHG x ->
YaUR s x bs tx msg fence first ev hp.
Proof. intros Slot(_ & Back & Post);exact(Yi2X s x ev l hp bs tx msg fence first Slot Back Post). Qed.

Lemma Yi2q x y rec:
Ycp s ev rec ->YaHG x ->
(forall p,Yb6M ev rec l p ->memory y p=memory x p) ->
Yb1 x y bs tx msg fence first ->YaHG y.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & _ & Rec & _) (Slot & Back & Post)Keep Own.
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Keep;right;now left).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(Ydeb s x y ev l hp bs tx msg fence first Post _ Own).
apply(YE1 x y ev l(proj1 Post));intros p I;apply Keep;now left. }
intros b len(d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite Pub,Slot,Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Keep;right;right;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End QbOY.

Module Qc02.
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
Import Qay7 QaEg Qdv5 QbYl Qcus QHw QbeI QcaU Qb9 Qa8w QON QdP QcA QY QT QBm Qce Qap Qf7 QaE QBT Q8s QQ Qh3 Qab Qbq Qao QJ QeX QSr QN QhU Qa3 QcZ Qhz Qad Qam.
Import QbOY QbDj QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YfNT(s h x t:state 64 HostMemory.HostMemory)l ev rec tail bs tx msg fence first hp site args body ls rt ret:
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Yj s ev 88=Word l ->Yb1 s x bs tx msg fence first ->
Ybmq s x ev l hp bs tx msg fence first ->
YaHG s ev l hp bs tx msg fence first t.
Proof.
intros M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run SlotL Pres Old.
destruct(YipS s h x t ev rec tx msg hp site args body ls rt ret
M Ev Fr H Packet Step Dom Keep Heap At Here En Run)as(Header & Back).
split.
{ destruct(YcNV s h x t ev rec tail bs tx msg fence first hp site args body ls rt ret
M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run)as(_ & Words).
destruct Packet as(tab & keys & nodes & ord & cap & size & stride & Pub & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 136)%w=w2n ev+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
unfold Yj;rewrite Words by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))). }
split;[exact Back|refine(Ydeb s x t ev l hp bs tx msg fence first Old Header _)].
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _).
destruct En as(vs & Args & Look & Tick).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:Yo y cursor)by exact P.
destruct(YF6(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(YYJ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(YA5 y t ret My Run)as Keys.
intros owns Rt.
pose proof(Ya1 x y _ _ _ _ _ eq_refl owns Rt)as Tables.
refine(YaDG y t bs tx msg fence first cursor top owns Tables Py Pt Al(conj More Cap)
(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))D Byte _).
intros old fresh warm Bl Tr W G a A0.
assert(Fz:YaOb y cursor bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(Ybfc y cursor bs tx msg fence first owns Tables Py a Fz)as Bound.
refine(YbFv s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
(ex_intro _ cursor(conj Py Bound))_).
intros base len Seg;destruct Res as(more & R0 & Reg).
destruct(Reg ev rec(or_introl eq_refl)base len Seg)as(Own & Above).
exact(Ye4h s y bs tx msg fence first cursor owns more base len a
(YeA s x y _ _ _ _ _ Pres(Ya1 x y _ _ _ _ _ eq_refl))
R0 Own Above Fz).
Qed.
End Qc02.

Module Qc03.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaH2 Qc02 Qcus QHw QbeI QbeE QayS QaE7 QcaU Qax4 QauF Q1H Qa8v QaA9 QaFF QeD Qb9 Qa8w Qvg Quw Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ QaW Qac Qaa QmP QN QdY Qa3 QG Qad.
Import QbOY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YfPa input ctxt initial k address lo kb cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yq4 msg tx s ->YfO s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s cursor ->YaHG s ev l cursor bs tx msg fence first z.
Proof.
intros D boot main builder Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yiz u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YacG input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Ybjh input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

assert(cursor=hp)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YfNT s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YazO h x site args(fun u=>Ybmq s u ev l hp bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(Ydeb s u w ev l hp bs tx msg fence first Pre _ _).
+ unfold Yadw,Yj;rewrite(f_equal fst Data:memory w=memory u);auto.
+ intros owns Rt;refine(Yiz u w bs tx msg fence first owns Rt Dm By _ _).
* intros name _;now rewrite(f_equal snd Data:globals w=globals u).
* intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YIK input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YE1 s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub & Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(YfPd input ctxt initial k address lo kb hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ A)C Ent)as Into.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End Qc03.

Module Qc04.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaLS QaLT Qcus QaIt QayS QbOY Qax4 Q1H QaA9 QaFF QeD Qvg Qas QY QT Qan QaK QZ Qf7 QaE QaD QQ Qa6 QbS Qai Qao QJ Qac Qaa QN QdY Qa3 QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YfPc input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s hp ->YaHG s ev l hp bs tx msg fence first z.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(YBH h x site args At Here)as Path.
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(hp=top)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YbOk s ev rec bs tx msg fence first hp Fr Packet(proj1(proj1 Good)ev Ev)Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YaUI s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YcNW s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base & len & Seg & Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(YYt input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YcNX input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header
(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call Pre)as(_ & _ & Keep).
split;[|split].
- destruct Packet as(tab & keys & nodes & ord & max & size & stride & Pub & _).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))).
- intros base len(d & keys & nodes & ord & c & S0 & K & N & O & C & Rest).
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & _ & (_ & _ & _ & _ & Roof) & _).
assert(Sz:Yj z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _(or_intror(or_introl eq_refl)))Pub).
rewrite Sz in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->Yj z tab i=Yj s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(YfPd input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End Qc04.

Module Qdwb.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QaCM Qbgo QE0 QaZ8 QbjL Qax4 QJ3 QbwQ QeD Qbig Qb9 Qiw QT QU Qan QaK QZ Qnl Qhk QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yitr input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,Yb6M ev rec l p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(YaJ _ _ _(proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(Ydy0 input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaOa y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
exact(Keep addr High).
- destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(YfL y bs tx _(proj2(proj2 Ty))Mode)as(Tx & Bl).
exact(YaVW y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(Y8K input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(Yh2 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(YbwY input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key
(YgF x c bs tx msg fence first key(Ya1 x c bs tx msg fence first eq_refl)Key)
eq_refl High Safe Call).
- destruct(YaJK input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(Keep addr High Safe).
Qed.
End Qdwb.

Module QcH6.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QaCM Qdwb Qbgo QaZ8 QbOY QJ3 QeD QbwH QAs QbwI Qiw QT QU Qan QaK QZ Qf7 Qnl Qhk QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yeop input ctxt initial k main start hp(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YaHG o ev l hp bs tx msg fence first x ->YaHG o ev l hp bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound Old.
destruct(YaJ _ _ _(proj1 Bo))as((Fr & Gap & _) & _).
assert(Packet:Ycp o ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 Bo)))))).
refine(Yi2q o ev l hp bs tx msg fence first x z rec Packet Old _ _).
{ exact(Yitr input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound). }
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
3:{ destruct(YeWO input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(Pass & _).
intros owns Rt;exact(Pass owns Rt). }
all:enough(Rel:Yrk x z bs tx msg fence first)by
(intros owns Rt;exact(proj1(Rel owns Rt))).
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)_).
exact(YbA2 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(YfL y bs tx _(proj2(proj2 Ty))Mode)as(Tx & Bl).
refine(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)_).
exact(Ybnq input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+ destruct(YaJK input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(proj2 Cov).
Qed.
End QcH6.

Module Qdwc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qh1 QHw QPb QaH3 QaPe Qiw QT Qce Qap QaF QbV QaV QBT Qqw QQ QbZ Qab Qd7 Qao QJ Qac Qag Qj6 Qis QN Qa3 Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YisV {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
(forall x y,mapped x ->Yk5 x y ->
(forall a,YJz ev a ->w2n a+8<=w2n ev+240 ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YLi ->
lreach opcode h site x ->YJ site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs L))Ev). }
refine(YEG opcode h P YO2 YDh M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx);[|intros;now rewrite(f_equal fst Eq:memory y=memory x)].
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YaUS h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)_ Px).
intros a Slots MaskRange.
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z o(YcV _ _ _ _ C L)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Active A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YDh in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))_ Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ refine(Move x z Mx(Y6K x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)_ Px).
intros a Slots _;exact(Ycbv x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow a Slots).
+ apply bool_decide_spec in Mask;subst f.
refine(Move x z Mx(YW9 x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)_ Px).
intros a Slots MaskRange.
destruct En as(vs & _ & Look & _);set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(Ywr en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YaqR f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qdwc.

Module Qdwd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcaU QbOY Qax4 Qb9 QaH3 QY Qel QZ Qap Qf7 Qbp QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Headers.
Context(s:S)(ev l hp bs tx msg fence first:word 64).

Lemma YexT x y rec:
YG ev ->Yj s ev 88=panSem.Word l ->
Ycp s ev rec ->YaHG s ev l hp bs tx msg fence first x ->
(forall p,YJz ev p ->w2n p+8<=w2n ev+240 ->Yen ev rec p ->memory y p=memory x p) ->
Yb1 x y bs tx msg fence first ->YaHG s ev l hp bs tx msg fence first y.
Proof.
intros(_ & Roof & _)Read(tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (l0 & data & n0 & count & Read0 & _ & High & Gap & _) & Rec & Head & _) (Slot & Back & Post)Keep Own.
rewrite Read in Read0;injection Read0 as <-;specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;[|lia|split;[|intro E;apply(f_equal w2n)in E;lia]];
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;rewrite Off by lia;lia).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(Ydeb s x y ev l hp bs tx msg fence first Post _ Own).
apply(YE1 x y ev l(proj1 Post));intros p[->|(i & I & ->)];apply Kp.
- rewrite Off by lia;lia.
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros b len(d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite Pub,Slot,Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End Qdwd.

Module QcH7.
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
Import QHw Qdwc Qdwd QbOY Qb9 QY QT Qah QU QRN QeO Qce QaK QbF Qap Qf7 QaE QaV QQ Qbp Qab QaH Qcf Qao QJ QaW Qac Qni QiU QmP QN QEZ Qatl Qa3 Qay QhH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Context(s:S)(ev rec l hp bs tx msg fence first:word 64).
Local Abbreviation Step:=(YaHG s ev l hp bs tx msg fence first).

Theorem YexL main(start t:S)lower:
mapped start ->Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yj s ev 88=panSem.Word l ->Ycp s ev rec ->
lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z) ->
evaluate(Yz,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Slot Packet Time Writers Call.
assert(Same:forall x y,Yl y=Yl x ->Step x ->Step y).
{ intros x y Eq Pre;refine(YexT s ev l hp bs tx msg fence first x y rec Fe Slot Packet Pre _
(Ya1 x y _ _ _ _ _ Eq));intros;now rewrite(f_equal(@memory 64 _)Eq:memory y=memory x). }
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,y) ->Yaf r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YisV h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _(G & D & B & W)H Pre.
refine(YexT s ev l hp bs tx msg fence first x z rec Fe Slot Packet Pre _ _).
+ intros p I J _;exact(H p I J).
+ intros owns Rt;exact(Yiz x z bs tx msg fence first owns Rt D B(fun key _=>f_equal(fun gs=>FLOOKUP gs key)G)W).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(Same s h Eq(Yi2r s ev l hp bs tx msg fence first Slot)). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yapf)by(right;now left).
set(Q:=fun y:S=>Step y /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y).
set(en:=YaY s(n2w op)).
pose proof(Yis main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W & St).
split;[exact(Same x y SF W)|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl s ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(Same z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).

apply(Same last t Fin).
refine(YexT s ev l hp bs tx msg fence first z last rec Fe Slot Packet Qz _ _).
+ destruct(Ynl entry last ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(_ & Foot).
intros p _ _ Hand;exact(Foot p Hand).
+ intros owns Rt;refine(Yiz z last bs tx msg fence first owns Rt Dom Be Keys _).
intros p H0;apply Words;lia.
Qed.
End Dispatch.
End QcH7.

Module Qdwe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjY Qc03 Qc04 QbpG QbeI QcH6 QcH7 QbOY QauF Q1H QbrD Q4v Qvg Quw Qas QT Qfq Qan QaK Qaj QuH QaD QQ QbS Qbp Qab Qai QJ Qaa QN QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Loss.
Context(s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem Yiti input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Yq4 msg tx s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
forall root stack ev rec tail l aa ak,
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->
~Yfj t bs pl rows n bo arr tx log buf address msg fence first lo ->
False.
Proof.
intros D start main Root Site U P Time Floor Orders Before After Old Layout
root stack ev rec tail l aa ak B Fetch Call Saved Bad.
pose proof(proj1(proj1 Old))as Res.
pose proof Saved as(Loc & Marks & _).
pose proof B as(_ & _ & ((Ev & _) & L) & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YcxE input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as(Pres & Et & Ct & SavedCells).
pose proof(YcOk s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Old Layout
B(Loc ev Ev)Order Fetch Call)as Keep.

apply Bad;refine(Yi2Z s t bs pl rows n bo arr tx log buf address msg fence first lo kb start ev hp Layout Old Ev Et Hp ltac:(lia)Pres _ Keep).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2 B)))as(St & (Packet & _) & _ & Slot).
refine(YexU s ev l hp bs tx msg fence first t Slot _).
refine(YexL s ev rec l hp bs tx msg fence first main sys t lower
Ms(proj1 St)Site Fetch Fr Gap(Ycz s ev rec St)Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
change(List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Yeop input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(YfPc input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Old Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(YfPa input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Old Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
End Loss.
End Qdwe.

Module Qdwf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbYj QaJh QLy Q0F Q1H QaE6 Qa9J Q4v QaIP Qvg QVK Q7p Qke QeJ QaK Qa1 QbF QaE QaD QUu QaM QQ QbS Qab QJ Qac QeX QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

 
Lemma YihD(s d h t y:S)second r start kb root stack parent cont tail l:
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached YU s Yz d ->Yl d=Yl s ->
reached Yz d(creation_body second)h ->Yl h=Yl s ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
Ycn s bs tx msg fence first((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
~Yfj y bs pl rows n bo arr tx log buf address msg fence first lo ->
YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call End Before After Nest X Chain Layout Old Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->
Yl t=Yl pre ->
YasR bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev & rec & _ & _ & Stack & _ & _ & _ & Ok & _).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YD in Act,Parent;rewrite Parent in Act;injection Act as <-.
destruct End as[(v & V & _)|(exn & z & u & _ & Ez & Err & Catch & Ey)];[congruence|].
assert(Mp:mapped pre)by(change(mapped(Yl pre));rewrite <-Back;exact(YP _ _ _ _ Call M)).
apply Lost.
exact(YdNP s pre parent bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack cont tail l kb Before After Nest X Chain Layout Old
(YcKV s pre y z u parent bs pl rows n bo arr tx log buf address msg fence first lo exn
Before After Mp(eq_trans Ez Back)Err Catch Ey)Ok). }
assert(Result:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(YO0 h t second r M Result Call)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path & Entry & Site & Out)].
{ destruct Result as[(v & V)|(e & E)].
- subst r.
assert(Cut:prefix_target YiY[] (creation_body second)=Some(YBE second))
by(destruct second;[exact create2_cut|exact Yau3]).
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u & last & Path & _).
destruct(Yz9 _ _ _ _ _ Path)as(z & Z & _).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail0 & root0 & stack0 & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e & E0 & Run0 & _)|(v & w & Run0 & _)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YD in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.


End Loss.
End Qdwf.

Module Qc05.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0F QhC QVd QbeF Qa9I QatA QbOQ Qct5 QaRb Q4v Qb9 QbwE Qvg Qas QY Qgg QU Qan QaK QaD QQ Qa6 Qai QJ Qac Qag QN Qaq QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

Theorem YfKd(y:S)input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YaDt s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
YGE y ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
exists en ca z last o m,
Yb7U bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
Y5d en z /\YXl en z /\Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
Ya z(strlit "contract_address")ca /\YiE z(strlit "csnap"::Yfw) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca /\
reached Yz d YRI z /\
Tables z /\Key z ca /\Yb1 en z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory en a) /\
Yl t=Yl last /\
(exists x,r=Some(Exception(strlit "EvmErr")x) /\Yl t=Yl z /\Yek bs tx msg fence first t).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss Shape End.
destruct(YgM1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & Init & Loc & Keys & Cm & Kind & Addr & Args & Ptr & Low & High &
Keep & Target & Reach & Tb & K & Preserve & Msg & Back & [Thrown|
(v & depth & w & ev & rec & sp & R & _ & _ & _ & _ & _ & _ &
open_en & opened & child & cr & entry & final & out &
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Safe) & _)]).
- exists en,ca,z,last,o,m;repeat first[assumption|split].
- destruct End as[(val & _ & Same)|(ex & E)];[|congruence].
exfalso;exact(Safe(Ybh1 y t(f_equal(@Yx _)Same)Shape)).
Qed.
End Entry.
End Qc05.

Module QbGU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QDj QaVk QZi Q0F QPW QaEf QeL Qke QCD Qbr QQ Qer Qac QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma Ya64(s t:S)ev:
Yl t=Yl s ->Yrj s t ev.
Proof.
intros E orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_frame orig s t _ _ _ _ _ _ _ _ E W)(YAR s t E)).
Qed.

Lemma YaI2(s t u:S)ev:
Yrj s t ev ->Yrj t u ev ->Yrj s u ev.
Proof.
intros A B orig bs tx msg fence first rec a Fr Gap Cls Away W.
destruct(A orig bs tx msg fence first rec a Fr Gap Cls Away W)as(Wt & Path).
destruct(B orig bs tx msg fence first rec a Fr Gap Cls Away Wt)as(Wu & Rest).
exact(conj Wu(refund_trans _ _ _ Path Rest)).
Qed.

Lemma YeO3(s t:S)ev stmt fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaU r ->Yrj s t ev.
Proof.
intros Check M Run Flow orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_stack stmt orig s t ev rec fuel r bs tx msg fence first a Check M Fr Gap Cls Run Flow W)
(refund_stack _ s t ev rec fuel _ Check M Fr(proj1(proj1(proj2 W)))Run Flow)).
Qed.

Lemma Ygcv(s t:S)ev r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->Yrj s t ev \/YaqI s t r.
Proof.
intros M Flow Run.
destruct(Ydae _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
assert(Check:Yd9(effect_function YcE 1)YaBm=true)by(vm_compute;reflexivity).
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
exact(YaI2 s u t ev(Ya64 _ _ _ Eq)
(YaI2 u last t ev(YeO3 _ _ ev _ 1 _ Check Mu Rej Fl)
(Ya64 _ _ _ Exit))).
Qed.

Lemma creation_packet_exit(u en mid t post last:S)ev r:
mapped en ->YaU r ->
YZf u en mid t r ->Yl mid=Yl last ->
Yrj post last ev ->Yrj post t ev.
Proof.
intros M Flow[(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)]E A.
- exact(YaI2 post last t ev A(Ya64 _ _ _(eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
assert(Mv:mapped v)by exact(YP _ _ _ _ Run M).
exact(YaI2 post last t ev A(YaI2 last v t ev(Ya64 last v ev E)
(YaI2 v w t ev(YeO3 _ _ ev _ 1 _ started_tail_checked Mv Tail Flow)
(Ya64 _ _ _ Exit)))).
Qed.
End QbGU.

Module Qdwg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QaKI QbDf Qa5x QPY QZi QbGU QRK QWp QPW QaEf Qas QY QU Qap QWz QaD QQ Qab QJ Qaa QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).





End Loss.
End Qdwg.

Module Qcut.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB Qaa3 QaUD QbGU QFO QPb QPW QaEf QY Qqs QaJ QaF QbV Qak Qaim QQ QeV QgR Qqk QN Qajf Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Example collision_shape:nonce_tail true=
Seq(Yt5 184 "create_gas")(Seq Yo2 YHU).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.


Lemma Yh6j(s t:S)ev:
evaluate(Yt5 184 "create_gas",s)=(None,t) ->Yrj s t ev.
Proof.
intros Run orig bs tx msg fence first rec a Fr Gap Cls Away(R & X & Apart & Old).
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Yt5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq[184] (Yfl(strlit "ev")184)
(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)
as(i & scalar & [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbE _ _ _ _ _ _ A V Run)))as Keep.

pose proof(YdnP s t ev rec Fr Gap X Run)as((Live & _) & _).
assert(Heap:Yk5 s t).
{ refine(conj Gl(conj D(conj B _)));intros q Low;apply Keep.
apply Ypy;[exact Fr|lia|lia]. }
refine(conj(conj(YTG orig s t _ _ _ _ _ Heap R)(conj Live(conj _ _)))(refund_memory s t Heap)).
- intros b c L8 L232;unfold Yj in L8,L232.
rewrite Keep in L8,L232 by(intro H;apply Ydg in H;change(dimword 64)with 18446744073709551616 in *;lia).
exact(Apart b c L8 L232).
- rewrite Keep;[exact Old|apply(proj2(proj1 Cls));cbn;auto 8].
Qed.

Theorem YfFu(s t:S)ev r:
mapped s ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->Yrj s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yt5 184 "create_gas",s)=(None,u) /\
evaluate(Yo2,u)=(None,v) /\evaluate(YHU,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(YaB(Yt5 184 "create_gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB Yo2 _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(YEM(Yt5 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM _ _ u t ex(proj1(YP _ _ _ _ A M))credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(YP _ _ _ _ A M)as Mu.

refine(YaI2 s u t ev(Yh6j _ _ ev A)(YaI2 u v t ev _ _)).
- intros orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(Yd4P orig u bs tx msg fence first ev rec a Fr Gap Away u v Mu
(conj W(YAR u u eq_refl))B).
- refine(YeO3 v t ev _ 2 _ reject_push_effect(YP _ _ _ _ B Mu)C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qcut.

Module QbzS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYj QDj QbJ9 QaPZ QhC QbGU Q1H QJ3 QWp QarQ QeD QaIP QPW QaEf Qa9H Qvg Qas QT QU Qke Qel Qb8 QeJ Qan QaK Qap QaE QWz QaD Qhk QhE QQ Qa6 QbS QgR Qai QJ Qac QeX Qaa QmP QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Theorem YfKw input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
forall q,Yel ev rec q ->(forall i,List.In i Yjf ->q<>(ev+n2w i)%w) ->
Qel.Yen ev rec q ->cellP s ev rec q(memory s q) ->
Live ev rec q post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post
(Watch & _)q Cls Away Hand Cell.
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).

pose proof(Watch rec q Fr Gap Cls Hand Cell)as W.
destruct Frame as(G & Dom & Byte & Words).
assert(Wxq:Ykc s x bs tx msg fence first ev rec q).
{ refine(proj1(Ybmx s pre bs tx msg fence first ev rec q Fr Gap Away pre x G Dom Byte _
(conj W(YAR pre pre eq_refl)))).
intros b Free;apply Words;intros i I;apply Free;cbn[Yjf List.In]in *;tauto. }
destruct Lx as((_ & Rest) & X).
assert(Cx:Live ev rec q x)by exact(conj(conj Wxq Rest)X).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q x g
Fr Gap Cls Before After eq_refl eq_refl eq_refl Cx)as Le.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
refine(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q z post
Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
destruct Mode as[Mode|Mode].
{ assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(Yasl input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr KeyArg Le Run). }
assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yiz en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros loc B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_ & Lz & High).
exact Lz.
Qed.

Lemma Yiih start kb root stack ev rec tail l(post t y:S) (r:option(result 64)):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall q,Yel ev rec q ->(forall i,List.In i Yjf ->q<>(ev+n2w i)%w) ->
Yen ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post) ->
Yrj post t ev ->mapped t ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)) ->
Yfj y bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Layout Old LivePost Reject M End.
refine(YdNP s s ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After N X C Layout Old _ _).
2:{ split;[|split;auto].
intros a q Fr Gap Cls Hand Cell;split;[intros owns R;exists owns;auto|exact Cell]. }
intros other q Fr Gap Cls Away Hand(_ & Cell).
pose proof(proj1(proj2(proj1(proj1 X))))as Cur.
pose proof(proj1(proj2(proj1(proj1 Cell))))as Cur'.
rewrite Cur in Cur';injection Cur' as <-.
destruct(LivePost q Cls Away Hand Cell)as((Watch & ((Rows & Cache) & _) & _) & _).
assert(Tail:YcuN s post ev bs pl rows n bo arr tx log buf address msg fence first lo y).
{ destruct End as[(v & _ & Y)|(ex & z & u & _ & Z & Err & Catch & Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(YaI2 post t y ev Reject(Ya64 t y ev Y)s bs tx msg fence first cont a
Fr0 Gap0 Cls0 Away0 W)as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+ intro L;exact(YFZ post y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+ intros ws item key;exact(YFY post y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(Yd9C s post t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject
(YcKV s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
destruct(Tail rec q Fr Gap Cls Away Hand Watch)as(Reg & Eq & Act & R & K).
exact(conj Reg(conj Eq(conj Act(conj(fun L H=>R L(Rows L H))(fun w i k H=>K w i k(Cache w i k H)))))).
Qed.

Definition creation_watched ev rec(post:S):Prop:=
forall q,Yel ev rec q ->(forall i,List.In i Yjf ->q<>(ev+n2w i)%w) ->
Yen ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post.

Definition YcM8(t:S):Prop:=
forall ev rec post,Yaw s ev rec ->creation_watched ev rec post ->Yrj post t ev ->False.

Lemma YfKL start kb root stack parent cont tail l(t y:S) (r:option(result 64)):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
Ycn s bs tx msg fence first((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
~Yfj y bs pl rows n bo arr tx log buf address msg fence first lo ->
mapped t ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)) ->
YcM8 t.
Proof.
intros Before After N X C Layout Old Bad M End ev rec post St Watch Refund.
pose proof(proj1 St)as(E & R & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold YD in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
exact(Bad(Yiih start kb root stack ev rec tail l post t y r Before After N X C Layout Old Watch Refund M End)).
Qed.
End Loss.
End QbzS.

Module Qcjm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QPY QbzS QWp Qa9J Q4v QbKf QeD Qvg Qas QY QT QU Qb8 Qan QZ Qap QWz QaD QQ Qa6 Qai QJ Qac QaR QN QG Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).


Lemma Yckf(post v:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->
Live ev rec(ev+n2w 112)%w v ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->Watch ev rec v.
Proof.
intros Fr Gap Old(((Reg & St & _) & Rest) & Data)Keep q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_ & _ & Apart & Eq) & _) & _).
refine(conj(conj(conj Reg(conj St(conj _ _)))Rest)Data).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in *.
+ rewrite <-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.

Lemma creation_watch_gas(post v:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->
Live ev rec(ev+n2w 112)%w v ->
gas_step post v ev ->Watch ev rec v.
Proof.
intros Fr Gap Old(((Reg & St & _) & Rest) & Data) (_ & _ & _ & Keep)q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_ & _ & Apart & Eq) & _) & _).
refine(conj(conj(conj Reg(conj St(conj _ _)))Rest)Data).
- intros b c L8 L232;apply(Apart b c);unfold Yj in *;
rewrite <-Keep;try assumption;intros i I E;apply Qa7.Ydg in E;
change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
- rewrite Keep;[exact Eq|intros i I;apply Away;cbn[Yjf List.In]in *;tauto].
Qed.

Theorem YijR input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->
Watch ev rec x ->Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u /\Ya u(strlit "addr")addr /\
Ycv bs tx msg fence first u addr /\Watch ev rec u /\Live ev rec a u /\(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode Old L Own Run.
destruct(YeWQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x t rv addr ca
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L Own Run)
as(u & last & v & Reach & A & Key & Lu & Held & High & Commit & Exit).
exists u,last,v.
refine(conj Reach(conj A(conj Key(conj _(conj Lu(conj Held(conj High(conj Commit Exit)))))))).
exact(Yckf x u ev rec Fr Gap Old Lu High).
Qed.
End Loss.
End Qcjm.

Module QcH8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe Qkh Q7M QDj QbJ8 QJ3 QWp QarQ QSD Qaw8 QblJ QeD QKJ Qa9H QR9 QUK Qvg Qas Qxq QY QT QU Qkb Qan QZ Qap Qap0 Qbu QaE Qgx Qaj QaD Qhk QhE Qkl QQ Qa6 QOR Qab Qai Qao QJ QaW Qac Qag Qaa QN QkW QG Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Section Slot.
Context(off:N)(Small:off<=232).
Theorem Yewl input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\Yj z ev off=Yj en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
destruct(Y4R input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R & High).
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem YjSU input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\Yj z ev off=Yj en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YaXu input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem YhAf input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\Yj z ev off=Yj en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(YjSU input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as(Mid & Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ transitivity(Yj y ev off);[exact(f_equal(fun m=>m(ev+n2w off)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold Yj.
transitivity(memory y(rec+n2w i)%w);[exact(f_equal(fun m=>m(rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yj2b input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\Yj z ev off=Yj x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(YbwX bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter
(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(Y8T input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Yewl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+ exact(Yc04 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(YhAf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Slot.
End QcH8.

Module Qcuu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbJ9 QPY QaPZ QhC QaeS QJ3 QWp QarQ QeD Qa9H QcH8 Qvg Qas QY QT QU Qke Qb8 Qan QZ Qap QaD Qhk Qa6 QgR Qai QJ Qac Qaa QmP QN QG Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YgEF input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
forall i,i=16 \/i=232 ->Yj post ev i=Yj pre ev i.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
intros i J;unfold Yj;transitivity(memory x(ev+n2w i)%w).
2:{ apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia. }
change(Yj z ev i=Yj g ev i).
destruct Mode as[Mode|Mode].
{
assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
exact(proj2(Yewl i ltac:(lia)input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run)). }
assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yiz en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros j I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_ & Lz & High).
apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YcRL(post v t:S)ev(rec:word 64):
YG ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj t ev i=Yj post ev i).
Proof.
intros(_ & End & _)Gap High(_ & _ & _ & Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+ apply High;lia.
+ intros j J Eq;subst q;cbn in J;rewrite Yq in I by lia;lia.
- intros i I;unfold Yj;rewrite Keep.
+ apply High;rewrite Yq by lia;lia.
+ intros j J Eq;apply Qa7.Ydg in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

End Loss.
End Qcuu.

Module Qcuv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbrA QDj QaKI QbDf Qa5x QPY QZi QaV9 QbzS QbGU Qcjm Qa07 QbX3 QbX2 QRK QaeS QFO QWp QarQ QeD QPW QaEf QbX4 Qvg Qbdv Qas QY QT QU Qke Qb8 Qan Qap QWz QaD QQ Qa6 QOR Qab Qai QJ Qac Qag Qaa QaR QN QG Qa7.
Import Qcuu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yfip(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YFg v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\
Watched ev rec v /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj v ev i=Yj post ev i) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YFg,v)=(o,final) /\Yl last=Yl final.

Theorem YlK9 post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Watched ev rec post ->
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\reached after_sender post YRv v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\Yrj v last ev) \/
Yfip post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old(v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(YPc post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Rec(conj Fields(conj At(conj High _))))).
refine(YaI2 v final last ev _(Ya64 _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(Ybmx orig v b t m f i ev cont a Frame Space Away v final G D B _
(conj Watch(YAR v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[Yjf List.In]in *;tauto.
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YcRL post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap
(Yckf s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High)Lu Move).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
Definition YhoC(post last:S)ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\Ya x(strlit "addr")ca /\
Live ev rec(ev+n2w 112)%w x /\
Watched ev rec x /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj x ev i=Yj post ev i) /\
(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit /\reached after_sender post gc_t2 z /\
Ya z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YhoD input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yfip post last ev rec ca o ->
YhoC post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Watch & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(YbO1 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YenF input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YcRL w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj(Yckf s bs pl rows n bo arr tx log buf address msg fence first lo w x ev rec Fr Gap Watch Lx Keep)(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YhoF(post last:S)ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\Ya z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec(ev+n2w 112)%w z /\
Watched ev rec z /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj z ev i=Yj post ev i) /\
(exists owns,YZ z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YhoE input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
YhoC post last ev rec ca o ->
YhoF post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Watch & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I & H & Keep).
refine(conj(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(YgR a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YcRL x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj(Yckf s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec Fr Gap Watch Lz Keep)(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
Definition YhoK(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en /\
Ya en(strlit "addr")addr /\Ycv bs tx msg fence first en addr /\
Live ev rec(ev+n2w 112)%w en /\
Watched ev rec en /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj en ev i=Yj post ev i) /\
(exists owns,YZ en bs tx msg fence first owns /\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\Ya after(strlit "contract_address")ca /\
Ya after(strlit "sender_address")addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem YhoH(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhoF post last ev rec ca o ->
YhoK post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Watch & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(Ybpo x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YawX u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(YcRL p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re & Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Yk7 bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo p en ev rec Fr Gap Watch Le G)(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qcuv.

Module QbOZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QGw QIQ QZi QbzS Qcuv Qcjm QE0 QFO QWp QbKf Qci1 QeD Qb9 Qvg Qas QY QT QU Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG.
Open Scope N_scope.





Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



 
Definition YdeA(post u after:S)ev rec addr:Prop:=
creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec u /\
reached after_sender post(Yh guestFn_modify_state_commit)u /\
Ya u(strlit "addr")addr /\Ycv bs tx msg fence first u addr /\
exists v t,evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) /\
Yl after=Yl t.

Definition Ybmz(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,
YdeA post u after ev rec addr /\
Live ev rec(ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj u ev i=Yj post ev i) /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
Ycv bs tx msg fence first after addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem YgLa input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YhoK s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
exists hit,Ybmz post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Watch & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YijR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key Watch L R Run)
as(u & t & v & At & A & KeyU & Wu & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(Ybw0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split.
{ refine(conj Wu(conj(Yn _ _ _ _ _ _ Site At)(conj A(conj KeyU _)))).
exists v,t;exact(conj Edit E). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgF u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.


Lemma YlLa post last ev rec ca o hit:
Ybmz post last ev rec ca o hit ->
Yc35 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit.
Proof.
intros(u & after & stop & addr & _ & L & R & W & Run);exists u,after,stop,addr.
split;[exact L|split;[exact R|split;[intros i I;apply W;tauto|exact Run]]].
Qed.
End Loss.
End QbOZ.

Module Qcjn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbDf QciO Qcax QaVk Qa5x QZi QaJh Qa5y QLy Qcay Qbrw Q0F QaPZ QaPg Qbrx QUL Qbry QaXW QWp Qaxv QaE6 QbjQ Qa9J Q4v Qci1 QeD Qvg Qas QY QT QU Qke Qau Qb8 Qqa Qan QaK QZ Qa1 QbF Qap Qca QaE Qaj QaD QawO QbY QUu QaM QQ Qa6 Qab Qai QJ Qac QbA Q9n Qaa QN QG Qad Qae.
Import QaEf QbGU Qdwg Qcut QaKI QFO Qbr.
Import QbzS Qcuv QbOZ.
Import Qcuu.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).

Definition YelH(h t:S)second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby en /\YZf u en mid t r /\
Ready s h pre second /\evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YD pre ev /\YG ev /\w2n rec+104<=w2n ev /\Yaw pre ev rec /\
caller_path account_mark QaJh.sender_site x Yby en /\
reached Yby en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached Yby en after_sender post /\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec(ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\YaqI post last o /\
(forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec(ev+n2w 112)%w prior /\Yo prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(Yaa ca(n2w 24)) /\w2n(Yaa ca(n2w 24))<=w2n Yy /\
Ya post(strlit "contract_address")ca /\YHA en x ev /\
Yo pre(Yaa ca(n2w 24)) /\Ywu post(Y8(memory post)ev 168)ca /\
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
((exists v,Live ev rec(ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\reached after_sender post YRv v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\Yrj v t ev) \/
exists hit,Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit /\
(hit=true ->forall after stop,reached after_sender post(nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->Yrj after t ev))))).

Theorem YelI pc h t second r input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached YU s Yz(Ybj(Ya2 s)pc) ->
reached Yz(Ybj(Ya2 s)pc)(creation_body second)h ->
Yl h=Yl s -> Launch h ->YaU r ->
YcM8 s bs pl rows n bo arr tx log buf address msg fence first lo t ->
YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
YelH h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Site Via E Good Result SafeRefund.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Iter Site)Via)as Handler.
intros(pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & Slot & _ & Quiet & _ & (Current & _) & _ & _ & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ pose proof(YmY bs tx msg fence first h s(eq_sym E)Good)as Initial.
destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold Yj in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
pose proof(YgEF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->
Yj(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yj pre ev i).
{ intros i[old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yj pre rec i).
{ intros i I;apply Record;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(YfKw s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
destruct(Ygcv _ _ ev o Mp Flow Tail)as[Reject|Warm].
{ exfalso;exact(SafeRefund ev rec _ Stack WatchPost(creation_packet_exit u _ mid t _ last ev r Me Result Out Exit Reject)). }
assert(Cap:Yj x ev 216=panSem.Word(n2w 0)).
{ refine(YaUv _ _ _(proj1 Me)_ _ Caller).
- unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap))))))_).
destruct(YaT9 h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(Yc3H s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
split;[exact Alive|].
destruct(YlK9 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow WatchPost Alive)as[(v & Lv & RecV & FieldsV & PathV & HiV & Reject)|Done].
{ left;exists v;exact(conj Lv(conj RecV(conj FieldsV(conj PathV(conj HiV
(creation_packet_exit u _ mid t v last ev r Me Result Out Exit Reject)))))). }
right.
enough(exists hit,Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo
(set_var(strlit "sender")val(set_locals(locals x)z))last ev rec ca o hit)as(hit & Nonce).
{ exists hit;split;[exact Nonce|intros ->].
intros after stop Reach Eval Stop.
exact(creation_packet_exit u _ mid t after last ev r Me Result Out Exit
(YaI2 after stop last ev(YfFu after stop ev o(path_mapped _ _ _ _ Mp Reach)Flow Eval)
(Ya64 _ _ _ Stop))). }
refine(YgLa s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys(Yn _ _ _ _ _ _ Iter Site)
(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(YhoH s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(YhoE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(YhoD s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done).
Qed.
End Loss.
End Qcjn.

Module QcH9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0F QhC QVd QbeF Qdwf Qc05 Qa9I QatA Q1H QbOQ QaE6 QaRb Qa9J Q4v Qb9 Qvg Qas QY Qgg QT QU QabB QeJ Qan QaK Qa1 Qgx QaD QQ Qa6 QbS Qab Qai QaH QJ Qac QeX QiU QN Qaq QdY QG Qay.
Import Qcjn Qca QbzS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Definition Yelj(s d y:S)op:Prop:=
exists second h t r,op=(if second:bool then 245 else 240) /\
reached Yz d(creation_body second)h /\Yl h=Yl s /\
evaluate(creation_body second,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)) /\
YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r /\
YelH s bs pl rows n bo arr tx log buf address msg fence first lo h t second r /\
(YaDt s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
Yb7U bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
Y5d en z /\YXl en z /\Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
Ya z(strlit "contract_address")ca /\YiE z(strlit "csnap"::Yfw) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca /\
reached Yz d YRI z /\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yb4 z bs tx msg fence first ca /\Yb1 en z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory en a) /\
Yl t=Yl last /\
(exists x,r=Some(Exception(strlit "EvmErr")x) /\Yl t=Yl z /\Yek bs tx msg fence first t)).

Lemma Yihd(s d u y:S) (b:word 8)pc sys input ctxt s0 k lower kb root stack parent cont tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YU s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
d=Ybj(Ya2 s)pc ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yah bs tx ->Yek bs tx msg fence first s ->mapped d ->(w2n b=240 \/w2n b=245) ->
eval d Yan=Some(ValWord(w2w b)) ->evaluate(Yz,d)=(None,u) ->Yl y=Yl u ->
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached YU s Yz d ->Yl d=Yl s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
Ycn s bs tx msg fence first((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
~Yfj y bs pl rows n bo arr tx log buf address msg fence first lo ->
YGE y ->Yelj s d y(w2n b).
Proof.
intros D start Site Sys Iter TimeSys Disp U P Time Floor SK Fresh M Kind Fetch Call End Prepare Local Frame Before After Nest X Chain Layout Old Lost Shape.
set(op:=w2n b)in *.
assert(Use:forall h t r,reached Yz d(Yh(Yaz op))h ->
Yl h=Yl d ->evaluate(Yh(Yaz op),h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)) ->Yelj s d y op).
{ intros h t r Via Eq Run Out.
assert(Which:exists second,op=(if second:bool then 245 else 240) /\Yh(Yaz op)=creation_body second).
{ destruct Kind as[->| ->];[exists false|exists true];split;reflexivity. }
destruct Which as(second & Num & Body);rewrite Body in Via,Run.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof(YihD bs pl rows n bo arr tx log buf address msg fence first lo s d h t y second r start kb root stack parent cont tail l
Prepare Local Frame Via(eq_trans Eq Frame)Mh Run Out Before After Nest X Chain Layout Old Lost)as Sender.
exists second,h,t,r;refine(conj Num(conj Via(conj(eq_trans Eq Frame)(conj Run(conj Out(conj Sender(conj _ _))))))).
- assert(Fl:Qbr.YaU r)by(destruct Out as[(val & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
subst d;exact(YelI s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P TimeSys Floor SK Before After Layout Local Via(eq_trans Eq Frame)
(YmY bs tx msg fence first s h(eq_trans Eq Frame)Fresh)Fl
(YfKL s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l
t y r Before After Nest X Chain Layout Old Lost(YP _ _ _ _ Run Mh)Out)Sender).
- intro Loss;refine(YfKd s bs pl rows n bo arr tx log buf address msg fence first lo y input ctxt s0 k d kb h t second r lower
D Site Via U P Time Floor Frame Layout SK Before After Mh Loss Shape _).
destruct Out as[V|(ex & z & w & E & _)];[now left|right;now exists ex]. }
destruct(YaQ YI Yz d)as(j & W).
pose proof(Yis _ d d u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY d(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY d(n2w op))=Yi)by exact(proj1 M).
destruct(YgY d u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(Yajb _ d _ z op rv Kind Cen Hop DL Run)as(h & t & v & At & En & Hr & Fin).
refine(Use h t _ At En Hr _);left;exists v;split;[reflexivity|now rewrite End].
- destruct(Yaja _ d _ z op exn Kind Cen Hop DL Run)as(h & t & At & En & Hr & Fin).
refine(Use h t _ At En Hr _);right;exists exn,(set_var(strlit "err")exn(set_locals(locals d)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.
End Loss.
End QcH9.

Module QcIa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbDf QaVk QZi QaJh QLy Q0F QaPZ QaPg Qcjn Qcjm QbOZ QbzS QFO QWp Qaxv QbOQ Qa9J Q4v Qci1 QaEf Qas QY QT QU Qke Qb8 QZ Qap QaE QUu QaM QJ Qac QbA Q9n QN Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yif3(h t:S)second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby en /\YZf u en mid t r /\
Ready s h pre second /\evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YD pre ev /\YG ev /\w2n rec+104<=w2n ev /\Yaw pre ev rec /\
caller_path account_mark QaJh.sender_site x Yby en /\
reached Yby en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached Yby en after_sender post /\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec(ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\YaqI post last o /\
(forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec(ev+n2w 112)%w prior /\Yo prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(Yaa ca(n2w 24)) /\w2n(Yaa ca(n2w 24))<=w2n Yy /\
Ya post(strlit "contract_address")ca /\YHA en x ev /\
Yo pre(Yaa ca(n2w 24)) /\Ywu post(Y8(memory post)ev 168)ca /\
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true /\
(forall after stop,reached after_sender post(nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->Yrj after t ev)))).



End Loss.
End QcIa.

Module Qcjo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJf QjB QZi QbDk QbOZ Qh0 QWp QCE Q8u Quw QDP Qas QT Qp7 QaK Qaj QGB QaD QQ Qa6 Qab QJ QeR Qaa QaG QN QdY QG Qaz Qby Qeu Qng QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).

 
Definition YcMT(en:S)L ws item kb:Prop:=
exists u v value,reached commit en clear_storage u /\
Ybu u bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\
Rows L u /\Cache ws item kb u /\evaluate(clear_storage,u)=(Some(panSem.Return value),v) /\
~(Rows L v /\Cache ws item kb v).

Theorem YhoG input ctxt s0 k d post u after ev rec addr L ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d after_sender post ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Rows L s ->Cache ws item kb s ->Yb7 s ws bs ->
Ygj bs pl bo tx log msg fence L item ->
YdeA s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->
Live ev rec(ev+n2w 112)%w u ->
(Rows L after /\Cache ws item kb after) \/YcMT u L ws item kb.
Proof.
intros D start Site Body Order Before After Seed Prefix Placed Gap
(_ & At & Arg & Read & v & t & Run & E)
((_ & ((Keep & CacheKeep) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct(classic(YcMT u L ws item kb))as[Lost|Safe];[now right|left].
pose proof(Yn _ _ _ _ _ _ Body At)as Path.
pose proof(Yn _ _ _ _ _ _ Site Path)as Visit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkR s ws bs item(proj1 Prefix)Placed)as(Base & Span).
pose proof(Keep L Seed)as Ru.
pose proof(CacheKeep ws item kb Prefix)as Cu.
destruct(Y16 u bs pl rows n bo arr tx log buf address msg fence first lo L Ru Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof Ru as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Clear:forall x y value,reached commit u clear_storage x ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
YbS x bs tx ->YbT x tx ->
(forall spec,List.In spec tx_rows ->YfH x tx spec) ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
Rows L x ->Cache ws item kb x ->evaluate(clear_storage,x)=(Some(panSem.Return value),y) ->
Rows L y /\Cache ws item kb y).
{ intros x y value A R I F LinksX Sk Rx Cx Eval.
apply NNPP;intros Bad;apply Safe;exists x,y,value.
exact(conj A(conj(conj R(conj I(conj F LinksX)))(conj Sk(conj Rx(conj Cx(conj Eval Bad)))))). }
destruct(Yh6F start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first v addr
M0 Visit ltac:(lia)Base Span Gap Ru Cu Clear(path_mapped _ _ _ _ M0 Visit)RM Index Floor All Order K Before After J Cap Arg Read Run)as(Rt & Ct).
split.
- exact(YcK t after bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After E Rt).
- exact(YcD t after ws item kb bs pl rows n bo arr tx log builder msg fence first E Ct).
Qed.
End Loss.
End Qcjo.

Module QcIb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjB QbYj QZi QbOZ QbGU Qa9L Qcjo Qh0 Q1H QFO QWp QPW QaEf Q8u Qvg Qas QY QeJ Qp7 QaK QZ QaD QQ Qa6 QbS QJ Qac QeX QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Definition YfFq(post:S)ev rec kb:Prop:=
exists u after addr ws item L,
YdeA s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr /\
Live ev rec(ev+n2w 112)%w u /\
Yb7 s ws bs /\Ygj bs pl bo tx log msg fence L item /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
YcMT bs pl rows n bo arr tx log buf address msg fence first lo u L ws item kb.

Theorem Yh6k input ctxt s0 k d kb root stack ev rec tail l(post last t y:S)ca o(r:option(result 64)):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d after_sender post ->
Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post(nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->Yrj after t ev) ->
mapped t ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)) ->
~Yfj y bs pl rows n bo arr tx log buf address msg fence first lo ->
YfFq post ev rec kb.
Proof.
intros D start Site Body Order Before After N X C Layout Old
(en & post' & stop & addr & Witness & Lu & _ & _ & _ & _ & St & Keep & (Pass & _) & _ & _ & _ & Next & Run & Finish)
Refund M End Bad.
pose proof(Refund post' stop Next Run Finish)as Reject.
apply NNPP;intro Safe;apply Bad.
refine(YfFR s post' ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After N X C Layout Old _ _ _).
{ destruct End as[(v & _ & Y)|(ex & z & u & _ & Z & Err & Catch & Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(YaI2 post' t y ev Reject(Ya64 t y ev Y)s bs tx msg fence first cont a
Fr0 Gap0 Cls0 Away0 W)as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+ intro L;exact(YFZ post' y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+ intros ws item key;exact(YFY post' y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(Yd9C s post' t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject
(YcKV s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
{ intros q Clear Away Hand Cell.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in *.
+ rewrite <-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(YhoG s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb
D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End QcIb.

Module Qdwh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3j QjB Qcjo QCE Qas QY QT QaQ9 Qp7 QaD QQ Qa6 Qab QJ Qac Qag QN QdY Qaz QaZ4 Qby Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).

Lemma Yh3P en L ws item kb:
mapped en ->Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YcMT bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->
exists u caller z last value,
reached commit en clear_storage u /\Tables u /\
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\
Rows L u /\Cache ws item kb u /\
reached clear_storage u YHn caller /\
reached clear_storage u jdel z /\Yl z=Yl caller /\
Tables z /\Yj z tx 32=Yj u tx 32 /\
evaluate(jdel,z)=(Some(panSem.Return value),last) /\
(~(Rows L caller /\Cache ws item kb caller) \/
(Rows L z /\Cache ws item kb z /\~(Rows L last /\Cache ws item kb last))).
Proof.
intros M Order Before After(u & t & ret & Site & Init & Key & Ru & Cu & Run & Bad).
pose proof(path_mapped _ _ _ _ M Site)as Map.
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall x y:S,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros a b Data Dom Byte(Ra & Ca).
assert(G:globals b=globals a)by exact(f_equal snd Data).
assert(E:memory b=memory a)by exact(f_equal fst Data).
split.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 a b hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Ra _ _ Before After).
+ constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
+ intros;now rewrite G.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first a b _ _ Dom Byte _ Ca).
all:intros;first[now rewrite G|now rewrite E]. }
destruct(Yatm u t ret(proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(False_rect _(Bad(Same u t Early Domain Byte(conj Ru Cu)))).
- exists u,caller,z,last,value.
refine(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At(conj Seen(conj Entry _)))))))).
destruct Init as(Ready & Reads & Floor & Links).
destruct(YR3 u caller(YHn)(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
split.
+ exact(Yeb caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked)))).
+ split.
* change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)).
* split;[exact Eval|].
destruct(classic(P caller))as[Good|Lost];[right|now left].
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Good)as(Rz & Cz).
split;[exact Rz|split;[exact Cz|]].
intros Finish;exact(Bad(Same last t(f_equal(@Yx _)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Finish)).
Qed.
End Loss.
End Qdwh.

Module Qdwi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjB Qdwh QbDl QbzP Qcjo Q8u Qas QT QP5 QbwT Qp7 QaD QQ Qa6 Qab QJ Qaa QN QdY QG Qaz QaZ4 Qby QaO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).


Theorem Yh4g start en L ws item kb:
mapped start ->reached QG.entry_call start commit en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
Ygj bs pl bo tx log msg fence L item ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YcMT bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->
exists u caller,
reached commit en clear_storage u /\Tables u /\
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\
Rows L u /\Cache ws item kb u /\
reached clear_storage u YHn caller /\
~(Rows L caller /\Cache ws item kb caller).
Proof.
intros M Vis Base Span Gap Order Before After Loss.
destruct(Yh3P bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb
(path_mapped _ _ _ _ M Vis)Order Before After Loss)
as(u & caller & z & last & value & Site & Init & Key & Ru & Cu & At & Seen & Entry & Tz & Eq & Eval & [Bad|(Rz & Cz & Bad)]).
- exists u,caller;exact(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At Bad)))))).
- exfalso;apply Bad.
pose proof(Yn _ _ _ _ _ _ Vis Site)as Visit.
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YVF u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
pose proof Rz as(prior & (rn & State) & _).
pose proof State as(_ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Field) & _) & _) & _).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
destruct(Ydsf z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(path_mapped _ _ _ _ M Path)Before After High T K(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))
as(_ & _ & _ & Updates).
pose proof(YeCu QG.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
M ltac:(lia)ltac:(lia)Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(YiuL start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb
M Before ltac:(lia)After T K Rz Base Span Cz Gap RM Path Eval).
Qed.
End Loss.
End Qdwi.

Module QcIc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZi QcIb Qdwi QbjS QbDm QDP Qas QaK QaD QQ Qa6 Qab QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Theorem YfFt(s start d post:S)ev rec kb:
mapped start ->reached QG.entry_call start Yz d ->
reached Yz d after_sender post ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YfFq s bs pl rows n bo arr tx log buf address msg fence first lo post ev rec kb ->False.
Proof.
intros M Site Path Order High After
(en & after & addr & ws & item & L & (_ & Visit & _) & _ & Placed & Gap & _ & Prefix & Loss).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Visit))as At.
destruct(YkR s ws bs item(proj1 Prefix)Placed)as(Base & Span).
destruct(Yh4g bs pl rows n bo arr tx log buf address msg fence first lo start en L ws item kb
M At Base Span Gap Order ltac:(pose proof(proj1 Order);lia)After Loss)
as(u & caller & Clear & Tables & Key & Ru & Cu & Call & Bad).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Clear))as Mu.
apply Bad.
refine(YdVl u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Mu Tables Order Key High After Ru Cu Call _).
intros z t ret tab Entered Tz Field T K V Rz Cz Run.
exact(YdVj z t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab ret
(path_mapped _ _ _ _ Mu Entered)Order After Tz Field T K V Rz Cz Run).
Qed.
End Loss.
End QcIc.

Module QbYm.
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
Import QdV QaA QaB QlV QcH QJf QjB QhC QbjS Qa6Q QaV2 Qb9 QCE QTB QY QT Qah QU QqH Qqa Qp7 QaD QQ Qac Qag Qayq QN Qaq QdY Qar Ql2 Qmd QaO Qad Qbm QaT Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Lemma YidJ {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first spec dst key value ret hp stop:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop<=w2n Yy ->
Yabr s dst key ->mapped s ->Ya s(strlit "t")dst ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field H Ptr(Grow & Cap)Sup M T K V Run.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yati s t bs tx msg fence first spec dst key value ret O
BsR TxR MsgR M Tables Member Sup Field T K V Run)as(Post & Keep & _).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yo in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ D B _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
Theorem YieO {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret buf:
let Rows:=fun st=>Ybs st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>YbB st ws row kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Yb4 s bs tx msg fence first buf ->w2n log+YH<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yj s tx 56=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")buf ->
Ya s(strlit "value")(n2w 1) ->Rows s ->Cache s ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t /\Cache t.
Proof.
intros RowsP Cache M Order After(Ready & Index & Floor & Links)Field T K V Rows Prefix Run.
set(spec:=Build_record_table 56 20 24 8).
assert(Member:List.In spec tx_rows)by(do 6 right;now left).
destruct(Links spec Member)as(hp & item & H & Slot & Row).
change(Yj s tx 56=Word(Yv item))in Slot.
rewrite Slot in Field;injection Field as <-.
pose proof Ready as(h & _ & _ & _ & Ptr & Al & Limit & _).
pose proof(Yc7 s hp h H Ptr)as E;subst h.
assert(Query:Yabr s(Yv item)buf).
{ exists hp,item;refine(conj H(conj eq_refl(conj Row _))).
exact(Yajc s bs tx msg fence first buf spec hp item Order Member eq_refl Slot H(proj1 Row)). }
destruct(Yoy s t hp ret M H Al Limit Run)as(_ & stop & Stop & _ & Span).
pose proof(proj1 Span)as Grow.
split.
2:{ exact(YidJ s t ws row kb bs pl rows n bo arr tx log builder msg fence first spec _ buf(n2w 1)ret hp stop
Prefix Member Slot H Stop Span Query M T K V Run). }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(Yati s t bs tx msg fence first spec _ buf(n2w 1)ret O
BsR TxR MsgR M Tables Member Query Slot T K V Run)as(Own & Keep & _).
pose proof(Yg1W s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run
(or_intror(or_intror(or_intror(or_introl eq_refl))))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(Yc7 t stop top Stop Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(YaBp t stop _ O _(fun b len Own=>or_introl Own)Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yg1N s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YH a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Theorem Ycsf {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb addr ret:
let Rows:=fun st=>Ybs st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>YbB st ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Yb4 s bs tx msg fence first addr ->
Rows s ->Cache s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R C Map Before After Ready Addr Safe Rs Cs Run.
rewrite created_mark_shape in Run.
destruct(YaB created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YoG in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:Yv stored=Yv row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yv stored))in Stored;
change(Yj s tx 56=Word(Yv row))in Cell;congruence).
rewrite Val in Slot.
destruct(YkP s mid 56 "addr" tx(Yv row)addr(proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yv row))
by(change(Yj(Yl en)tx 56=Word(Yv row));rewrite Entry;exact Cell).
pose proof(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
destruct(YieO en fin bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
(Yv row)value addr Me
(Yb2 s en bs tx msg fence first addr(Ya1 s en _ _ _ _ _ Entry)Safe)
After LiveE Ce T K V
(YcK s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Entry Rs)
(YcD s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Cs)Body)as(Rf & Cf).
split.
- exact(YcK fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Rf).
- exact(YcD fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Cf).
Qed.
End QbYm.

Module Qcuw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbL QJf QjB QhC QaNt QYd Qb9 QcHm Qao2 QCE Qas QT QU Qau Qan Qp7 Qaj QaD QQ Qc2 Qab Qai QL2 QJ QaW Qcn QeR Qe4 Qaa QN QoD QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Ydpo input ctxt s0 k sys en z ret lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Rows:=fun x=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->Ya en(strlit "addr")target ->
YbS en bs tx ->Yb4 en bs tx msg fence first target ->
Rows en ->Cache en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
Rows z /\Cache z.
Proof.
intros D start main builder Rows Cache Sys Visit U P Time Sponge Before After Work Addr Index Key Ren Cen Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
destruct(Yahb input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc2.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
destruct(YkJ e bs tx msg fence first target(Yb2 en e _ _ _ _ _ _(Ya1 en e _ _ _ _ _ eq_refl)Key) (YDv en e bs tx Index eq_refl eq_refl eq_refl eq_refl))as(Tk & Bk).
pose proof(YaN _ _ _ _ ReadSite)as Bound;change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
pose proof(Yax1 input ctxt s0 k e y result lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D(Yn _ _ _ _ _ _ Sys ReadSite)U P Get0(N.le_trans _ _ _ Time Bound)Sponge Before After target Tk Bk K
(YcK en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Ren))as Ry.
pose proof(Ye0B input ctxt s0 k sys e y result lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys ReadSite U P Get0(N.le_trans _ _ _ Time Bound)Work Sponge target Tk Bk K
(YcD en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cen))as Cy.
pose proof Ry as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _) & _) & _).
destruct(YclU start sys y(set_var(strlit "a")result(set_locals(locals en)y))last z main hp ret
M0(Qau.Yad _ _ _ D)Sys Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop & Out).
exact(fresh_layout y z hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Out Sponge(proj1 Work)Before After Ry Cy).
Qed.
End Qcuw.

Module QcaV.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QJf QjB QhC Q2R Qcuw Qau2 QaNt QazK QAs Qb9 QCE Q8u Qas QT QU Qan Qp7 QaK Qaj Qvz QGB QaD QQ QbZ Qa6 Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).

Theorem YfKh input ctxt initial k sys d(s t:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->Yba boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ygj bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaN _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Yb1 s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya1 s g bs tx msg fence first E)as Pass.
pose proof(Yb2 s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ydpo input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K
(YcK s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(YcD s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb1 s u bs tx msg fence first)by
(intros X H;exact(proj1(Yxg z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru & Cu).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(Ylm input ctxt initial k d _ u D Sd(Yn _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
destruct(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb
M0(Yn _ _ _ _ _ _ Site At)Base Span Gap Order High After New K Ru Cu A
(or_intror(Yb2 s u _ _ _ _ _ _ Pass Key))Body)as(Rt & Ct).
split.
- exact(YcK last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rt).
- exact(YcD last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ct).
Qed.
End QcaV.

Module Qc06.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QJf QjB QhC Qau2 QbYm QzY QcaV Qa8s QaRb QaJT QCE Q8u Qvg Qas QT Qan Qp7 QaK Qaj QGB QaD QQ Qa6 Qab Qai QJ Qcn Qac Qaa QN QdY QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlzW input ctxt initial k sys d(s z:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(Yh guestFn_start_child)s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->Yba boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ygj bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
Rows z /\Cache z.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(Yn _ _ _ _ _ _ Path Del)as Da.
pose proof(Yn _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(YcK x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(YcD x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(Ylm input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(YcLu bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(YbpY input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd(Yn _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ycsf c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(Yb2 c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(Yn _ _ _ _ _ _ Path Inc)as De.
destruct(YfKh input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as(Rf & Cf).
exact(Frame f z F Rf Cf).
Qed.
End Qc06.

Module Qb3I.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QZi QbOZ QcIc Qa9L Qcjo QWp Qb9 Qas QY Qel Qb8 QaK QZ Qap Qaj QWz QaD QhE QQ Qa6 QJ QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Definition YaT4(pre:S)ev rec kb:Prop:=
(forall a,Yel ev rec a ->(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->Yen ev rec a ->cellP s ev rec a(memory s a) ->
Ykc s pre bs tx msg fence first ev rec a) /\
Yb5B s pre bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem YfFM input ctxt s0 k d kb ev rec(post en post':S)addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d after_sender post ->
Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->YG ev ->w2n rec+104<=w2n ev ->
YdeA s bs pl rows n bo arr tx log buf address msg fence first lo post en post' ev rec addr ->
Live ev rec(ev+n2w 112)%w en ->
Yaw post' ev rec ->
(forall q,w2n rec<=w2n q ->memory post' q=memory en q) ->
Yb1 en post' bs tx msg fence first ->
YaT4 post' ev rec kb.
Proof.
intros D start Site Body Order Before After KeyGap Fr Bound Witness Lu St Keep Pass.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YfFt bs pl rows n bo arr tx log buf address msg fence first lo s start d post ev rec kb
M0 Site Body Order KeyGap After)as Safe.
split.
{ intros q Clear Away Hand Cell.
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in *.
+ rewrite <-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(YhoG s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb
D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End Qb3I.

Module QbzT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbDf QaVk QZi QaJh QLy Q0F QaPZ QaPg Qcjn QbOZ QcIa QbzS Qcjm QWp Qaxv QbOQ Qa9J Q4v Qas QY QT QU Qke Qb8 Qap QaE QUu QaM QJ Qac QbA Q9n QN Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yazl(h t:S)second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby en /\YZf u en mid t r /\
Ready s h pre second /\evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YD pre ev /\YG ev /\w2n rec+104<=w2n ev /\Yaw pre ev rec /\
caller_path account_mark QaJh.sender_site x Yby en /\
reached Yby en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached Yby en after_sender post /\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec(ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\YaqI post last o /\
(forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec(ev+n2w 112)%w prior /\Yo prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(Yaa ca(n2w 24)) /\w2n(Yaa ca(n2w 24))<=w2n Yy /\
Ya post(strlit "contract_address")ca /\YHA en x ev /\
Yo pre(Yaa ca(n2w 24)) /\Ywu post(Y8(memory post)ev 168)ca /\
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false))).

Theorem Yfis(h t:S)second r:
YcM8 s bs pl rows n bo arr tx log buf address msg fence first lo t ->
YelH s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
Yif3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r \/
(YaDt s bs pl rows n bo arr tx log buf address msg fence first lo h t second r /\
Yazl h t second r).
Proof.
intros Safe(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & Old & Warm & prior & ca & Cut & Before & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & [(v & Lv & _ & _ & _ & Hi & Refund)|(hit & Nonce & Reject)]).
- exfalso;refine(Safe ev rec v _(Yckf s bs pl rows n bo arr tx log buf address msg fence first lo _ v ev rec Fr Gap Old Lv Hi)Refund).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold YD in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-;exact Stack.
- pose proof Warm as Weak.
destruct Warm as(W1 & W2 & W3 & W4 & W5 & W6).
assert(OldFields:forall i,(i=168 \/i=176) \/i=88 ->
Yj(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yj pre ev i)by(intros;apply W5;tauto).
pose proof(conj W1(conj W2(conj W3(conj W4(conj OldFields W6)))))as Warm.
destruct hit.
+ left;exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19(split;[assumption|]).
split;[exact Old|split;[exact Warm|]].
exists prior,ca;do 12(split;[assumption|]);exact(Reject eq_refl).
+ right;split.
* exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19(split;[assumption|]).
split;[exact Warm|];exists prior,ca;do 10(split;[assumption|]);exact(YlLa s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o false Nonce).
* exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19(split;[assumption|]).
split;[exact Old|split;[exact Weak|]].
exists prior,ca;do 11(split;[assumption|]);exact Nonce.
Qed.
End Loss.
End QbzT.

Module QbpH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY Qb8 Qap QaV QQ QQy QiY QJ Qbv Qag QxF Qvf QN Qbh QB3 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YXB {F}(x z:state 64 F)ev:
Yh3 x ev ->(forall i,i=16 \/i=232 ->Yj z ev i=Yj x ev i) ->Yh3 z ev.
Proof. unfold Yh3,Ybh;intros Fit K;rewrite !K by auto;exact Fit. Qed.

Lemma YgEh {F}(x z:state 64 F)ev rec args p ls rt rv:
mapped x ->YG ev ->Yaw x ev rec ->
QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
Yh3 z ev.
Proof.
intros M Fr((E & _ & _ & b & h & c & fp & top & B & H & C & Size & Lim & _) & _) (vs & A & L & _)Body.
assert(Bounds:YahW x ev)by(unfold YahW,Ybh;rewrite H,C;cbn;lia).
set(mid:=set_var(strlit "gasv")rv(set_locals(locals x)z)).
destruct(YctN x mid(strlit "gasv")(strlit "stack_pop")args ev 1 eq_refl M Fr E Bounds
ltac:(exists vs,p,ls,rt,rv,z;auto))as(_ & _ & Count & Cap).
change(Yh3 mid ev);unfold Yh3,YahW in *;lia.
Qed.

Lemma YgD7 {F}(x z:state 64 F)ev rec args p ls rt r:
mapped x ->YG ev ->Yaw x ev rec ->
QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yh3 x ev ->Yh3 z ev.
Proof.
intros M Fr St Enter Run Flow Fits.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
- exact(YgEh x z ev rec args p ls rt v M Fr St Enter Run).
- destruct Enter as(vs & _ & L & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QB3.YEh L)as ->.
pose proof(YNo(set_locals ls(dec_clock x))z tag ex(proj1 M)Run)as Eq.
apply(YXB x z ev Fits);intros;unfold Yj;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
Qed.

Lemma YdY1 {F}(e y:state 64 F)key sh args q ev rec(I:state 64 F->Prop):
let stmt:=DecCall key sh(strlit "stack_pop")args q in
mapped e ->YG ev ->Yaw e ev rec ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->I x ->I z) ->
YcC stmt e I stmt(strlit "stack_pop")args ->
YdX stmt e(fun x=>I x /\Yh3 x ev)q ->
I e ->evaluate(stmt,e)=(None,y) ->I y /\Yh3 y ev.
Proof.
intros stmt M Fr St Same Pop Next Seed Run.
unfold stmt in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock e=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call e(strlit "stack_pop")args p ls rt)by(exists vs;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |rv| |]|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh in Run;[|discriminate Run];apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
lazymatch type of Run with context[evaluate(q,?st)]=>set(en:=st)in Run end.
destruct(evaluate(q,en))as[r u]eqn:Body in Run;injection Run as -> <-.
assert(At:reached stmt e q en)by(eapply reached_child;[exact(reached_root _ _)|unfold stmt;eapply continuation_run;eassumption]).
pose proof(Pop _ _ _ _ _ _(reached_root _ _)Seed Enter B Logic.I)as K.
destruct(Next en None u At(conj(Same z en eq_refl eq_refl eq_refl K)
(YgEh e z ev rec args p ls rt rv M Fr St Enter B))Body Logic.I)as(Final & Fit).
split;[apply(Same u);try reflexivity;exact Final|exact Fit].
Qed.
End QbpH.

Module Qc07.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0F QhC Qb3I QblI QaHA QEr QWL QbzT QFO QeD Qb9 Qas QY Qgg QT QU Qb8 QaK Qap Qbg QaD QQ Qa6 Qab QJ Qac Qaa QmP QN QdY QaE QG Qaz Qbl.
Import Qma QKJ QaIQ QZ.
Import lemmas.
Import QbpH QxF QLy.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Theorem Yj0V input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,YaqG t r stop o /\
reached(creation_body second)h(nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Ya after(strlit "sender_address")sender /\Ycv bs tx msg fence first after sender /\
Ya after(strlit "contract_address")ca /\Yb4 after bs tx msg fence first ca /\
Yaw s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yh3 pre ev) ->Yh3 after ev) /\
record_words s after rec /\YoX s after ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
PrefixRun & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & _ & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
_ & entry & after & stop & sender & Witness & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ya3p _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p & c & _ & _ & Original & Old & _ & _ & _ & _ & _ & _ & (tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & _).
pose proof(proj1 Pre)as(E0 & C0 & _);pose proof(proj1 Old)as(E1 & C1 & _).
unfold YD in E0,E1;rewrite E0 in E1;injection E1 as <-;rewrite C0 in C1;injection C1 as <-.
split;[exact Original|].
split.
{ intro Fit;apply(YXB pre after ev(Fit pre PrefixRun));intros i I.
transitivity(Yj entry ev i).
- unfold Yj;apply High.
destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Fields by tauto;apply Log;tauto. }
split.
{ intros i I;unfold Yj.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up)i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hi) & _);exact(Hi q H). }
exact(YfFM s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender
D Site(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))SK Before After HighGap Fr Gap Witness LiveU Stack High(proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Theorem Yj01 input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
mapped h ->Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,YaqG t r last o /\
reached(creation_body second)h(nonce_tail false)after /\
reached(nonce_tail false)after YTa site /\
Yp7 o /\evaluate(YTa,site)=(o,last) /\
Ya site(strlit "cm")m /\Ya site(strlit "contract_address")ca /\
Ya site(strlit "child_mark")sp /\Ya site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender /\Yj site m 32=panSem.Word ca /\
Yj site m 152=Yj after ev 168 /\Yj site m 160=Yj after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first after sender /\Yb4 site bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Yaw s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yh3 pre ev) ->Yh3 after ev) /\
record_words s after rec /\YoX s after ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(Yj0V s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(Ybdk a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ybdl x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Sp(conj Fp Family))))))))).
refine(Yb2 a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yiz a site bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.

Theorem YgyK input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
mapped h ->Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
Yl t=Yl fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h(nonce_tail false)after /\
reached(nonce_tail false)after(Yh guestFn_start_child)en /\
Yp7 o /\evaluate(Yh guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m /\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca /\Ya en(strlit "child_mark")sp /\
Ya en(strlit "child_mem_mark")fp /\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiE en Yfw /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender /\Yj en m 32=panSem.Word ca /\
Yj en m 152=Yj after ev 168 /\Yj en m 160=Yj after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YG ev /\w2n rec+104<=w2n ev /\Yaw after ev rec /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first after sender /\Yb4 en bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Yaw s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yh3 pre ev) ->Yh3 after ev) /\
record_words s after rec /\YoX s after ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(Yj01 input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YbE2 site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yj;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(Yb2 site en bs tx msg fence first ca(Ya1 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qc07.

Module QcId.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QJf QjB QhC Qau2 QbYm QzY QcaV Qa8s QaRb QaJT QCE Q8u Qvg Qas QT Qan Qp7 QaK Qaj QGB QaD QQ Qa6 Qab Qai QJ Qcn Qac Qaa QN QdY QG Qaz.
Import Qc06 Qa9L Q3j Qf3 QDP Q8y Qad Qbo Qbl Qbg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YewP input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>Yb5B s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(Yh guestFn_start_child)en ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->Yl t=Yl z ->Step a ->Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Old ws item L Placed Gap Seed Prefix.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra & Ca).
pose proof Layout as(w & q & _ & Work & _ & _ & _ & C & _).
destruct(live_cache_unique s ws item w q(proj1 Prefix)(proj1 C))as(-> & ->).
destruct(YkR s ws bs item(proj1 Prefix)Placed)as(Base & Span).
pose proof(YbN _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(YlzW input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(YiR boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- exact(conj(YcK z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End(proj1 Result))
(YcD z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End(proj2 Result))).
Qed.
End QcId.

Module QbwW.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QhC Qbch QciX QzY QVd Qa8s QaRb Qb9 QaJT Qvg QeH Qas QT Qan QaK QFC QGB QaD QQ Qa6 Qab Qai QJ QaW Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ybl0 input ctxt s0 k d kb(entry z:S)ca lower m
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_start_child)entry ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped entry ->Ybu entry bs pl rows n bo arr tx log builder msg fence first ->
Yb4 entry bs tx msg fence first ca ->
FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
creation_trace entry ca z ->
Ybu z bs pl rows n bo arr tx log builder msg fence first /\
Yb4 z bs tx msg fence first ca /\
YXl entry z /\Yb1 entry z bs tx msg fence first /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q).
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp
(a & b & c & v0 & e & f & A & (Del & _ & rv & Done) & B & (Mark & Addr0 & val & Mk) & E & (Visit0 & Arg & ret & Run) & F).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(YbpY input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site(Yn _ _ _ _ _ _ Dispatch Del)eq_refl Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(YQZ c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)
as(Tv & Pass0 & Hi0 & _).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv
(Yb2 c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te & Ke).
assert(Keys:YXl entry e).
{ intros key H;rewrite(f_equal globals E:globals e=globals v0),
(Y93 c v0 guestFn_mark_account_created val(proj1 Mc) (or_intror(or_introl eq_refl))Mk key H),
(f_equal globals B:globals c=globals b),(Y93 a b guestFn_destroy_storage rv(proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl)Done key H).
now rewrite(f_equal globals A:globals a=globals entry). }
pose proof(Yn _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(YaN _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(Ydpv input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite Block in BG;injection BG as <-.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(Ya3n en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by
(rewrite Keys;[exact Sp|cbn[frame_keys List.map List.In];auto 8]).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (Yb2 en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
split;[exact Tz|split;[exact Kz|]].
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(Y93 en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
- intros X H;apply(Ya1 fin z _ _ _ _ _ Final X),Keep,Own.
apply(Ya1 v0 e _ _ _ _ _ E X),Pass0.
apply(Ya1 b c _ _ _ _ _ B X).
exact(proj1(proj2 Step X(Ya1 entry a _ _ _ _ _ A X H))).
- intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above),(f_equal memory E:memory e=memory v0),Hi0 by exact Low.
rewrite(f_equal memory B:memory c=memory b),High by exact Low.
now rewrite(f_equal memory A:memory a=memory entry).
Qed.
End QbwW.

Module QcIe.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QJf QjB QhC Qau2 QbYm QzY QcaV Qa8s QaRb QaJT QCE Q8u Qvg Qas QT Qan Qp7 QaK Qaj QGB QaD QQ Qa6 Qab Qai QJ Qcn Qac Qaa QN QdY QG Qaz.
Import Qc06 Qa9L Q3j Qf3 QDP Q8y Qad Qbo Qbl Qbg.
Import Qc07 QcId QbwW QbzT Qb3I QaVn QSX QbwO QDj Qb8 QkW QZ QY QmP Q0F.
Import Qma QKJ Qag.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YewM input ctxt initial k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->mapped h ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(Exception(strlit "EvmErr")x)) ->
exists ev rec,Yaw s ev rec /\
Yaw t ev rec /\record_words s t rec /\YoX s t ev /\
YaT4 s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x & Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YgyK s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a & ev & rec & ca & sender & sp & fp & m & en & fin & o &
Back & Result & At & Next & Flow & Run & Cm & Kind & _ & _ & _ & _ & _ & _ & Low & Bound & Room & _ &
Gl & _ & Cell & _ & _ & Outside & Fr & Gap & Stack & T & _ & K & Sp & Fp & Orig & _ & Saved & Above & Watch & Step).
destruct Result as[(v & w & _ & Ret)|(ex & Err & _)];[congruence|].
pose proof(YafB a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YaNj en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)
as(z & last & Loc & Trace & Guard & Rest & Exit).
destruct(YaAu en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)
as[(_ & _ & Finish)|(v & depth & Ret & _)];[|congruence].
pose proof(eq_trans Back(eq_trans Exit Finish))as End.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor(YiR boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Order Before After Me Te K Gm Trace)as(_ & _ & Keys & Pass & Keep).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q H;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ybfm a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
exists ev,rec;split;[exact Orig|].
split;[exact(Yei z t ev rec(f_equal(@Yx _)End)Ready)|].
assert(Upper:forall q,w2n rec<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite(f_equal(@memory 64 _)End:memory t=memory z);exact(Hi q I). }
split.
{ intros i I;unfold Yj;rewrite Upper by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(Saved i I). }
split;[intros q I;rewrite Upper by lia;exact(Above q I)|].
split.
2:exact(YewP input ctxt initial k sys d s a en z t ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low(fun q H=>Outside q(or_introl H))Trace End Step).
intros q Clear Away Hand Cell0.
refine(watch_frame s z t _ _ _ _ _ _ _ _ End _).
destruct(Watch q Clear Away Hand Cell0)as(Reg & _ & Apart & Eq).
refine(conj _(conj Ready(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & Tm & Add).
exists more;split;[apply Pass|exact Add].
refine(Yiz a en bs tx msg fence first more Tm(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros b Small;apply Outside;left;lia.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
intros b c L8 L232;apply(Apart b c);unfold Yj in *.
+ rewrite <-Hi;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Hi;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Hi;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.
End QcIe.

Module Qdwj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0F QhC QVd QbeF QcH9 QcIa QbzS Qa9I Q1H QbOQ QaE6 QaRb Q4v Qb9 Qvg Qas QY Qgg QU QeJ QaK QaD QQ QbS Qab QJ Qac QeX QN Qaq QdY.
Import QcIb QZi Qa6 QG Qb8 QaE Qaa.
Import QcIc Qaz Qaj Qau.
Import QT QcIe Qa9L QbYj QbzT Qai Qan.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Theorem Yijt(s d y:S)op input ctxt s0 k kb root stack parent cont tail l sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->
Yl d=Yl s ->w2n YF<=w2n bs ->Yah bs tx ->
w2n(YE bs)+64<=w2n log ->mapped d ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
Ycn s bs tx msg fence first((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
~Yfj y bs pl rows n bo arr tx log buf address msg fence first lo ->
Yelj bs pl rows n bo arr tx log buf address msg fence first lo s d y op ->
False.
Proof.
intros D start main Sys Dispatch U P Clock Time Frame Floor Order KeyGap M Before After Nest X Chain Layout Old Lost(second & h & t & r & Num & Via & Eq & Run & Out & Sender & Cases & Guard).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(YfKL s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l
t y r Before After Nest X Chain Layout Old Lost(YP _ _ _ _ Run(path_mapped _ _ _ _ M Via))Out)as Safe.
destruct(Yfis s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss & Witness)].
- exfalso.
destruct Hit as(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & EqPre & Origin & Entry & At & Outcome & Setup & Body & Flow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & OldWatch & Warm & prior & ca & Cut & PriorLive & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & Nonce & Reject).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold YD in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold YD in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
pose proof(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))as Path.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(YfFt bs pl rows n bo arr tx log buf address msg fence first lo s start d _ ev rec kb
M0 Site Path Order KeyGap After _).
exact(Yh6k s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k d kb root stack ev rec tail l _ last t y ca o r D Site Path Order Before After Nest X Chain Layout Old
Nonce Reject(YP _ _ _ _ Run(path_mapped _ _ _ _ M Via))Out Lost).
- pose proof(Guard Miss)as G.
destruct G as(en & ca & z & last & o & m & G).
repeat match type of G with _ /\ _ => destruct G as(_ & G)end.
destruct G as(ex & Err & _).
pose proof(path_mapped _ _ _ _ M Via)as Mh.
destruct(YewM input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Frame Mh Floor Order KeyGap After Witness(ex_intro _ ex Err))
as(ev & rec & Stack & _ & _ & _ & Watch & Step).
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold YD in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
destruct Out as[(v & Ret & _)|(exn & a & u & _ & Z & LocalErr & Catch & Y)];[congruence|].
apply Lost.
exact(YfFR s t ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After Nest X Chain Layout Old
(YcKV s t y a u ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After
(YP _ _ _ _ Run Mh)Z LocalErr Catch Y)Watch Step).
Qed.
End Loss.
End Qdwj.

Module Qdwk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QctJ QcG8 QctK Qor QJ QG Qdi Qak Qpx QbDe QbJ6 Qa4l QY Qjf Qfq QZ Qa1 Qca QaE QQ QbS Qbp QaH QcO Qzr Qac QaG QN Qay.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ylw0 input ctxt s0 k(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU s ->
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YU,s)=(None,t) ->Yu1 s msg bs ->~Yu1 t msg bs ->
YfgK s t.
Proof.
intros D start Site M((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & _)
(hp & _ & _ & _ & H & _ & Max & _ & _ & _ & Msg & Bound & _)Run Located Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaQ YI YU s)as(j & W).
exists j;split;[exact W|].
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & Grade & End & Cost)];[now left|].

set(en:=Ybj(Ya2 s)pc)in *.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(classic(YbM s t j))as[Cleanup|Non];[now left|right].
exists pc,op;refine(conj Pc(conj Fetch _));intro Price.
assert(Kept:YD u ev /\Yj u ev 112=Yj s ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory u a=memory s a)).
{ destruct Price as[Simple|Short].
2:{ exact(Ye7S en u ev rec op Short Fetch M Fr Gap(proj1 Xs)Call). }
destruct(Ykgy op Simple)as[Check|LoadCase].
- destruct(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Check Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call)as(Y & Ptr & Upper & _).
exact(conj(proj1(proj1(proj1 Y)))(conj Ptr Upper)).
- exact(YeGo input ctxt s0 k en u root stack ev rec tail l op D
(YlC _ _ _ _ j pc(proj1 M)Site Run W Non Pc)LoadCase Fetch M Nest Xs Call). }
destruct Kept as(New & Ptr & Upper).
exfalso;apply Bad;intros child Act.
change(YD(Yl t)child)in Act;rewrite End in Act.
change(YD u child)in Act;unfold YD in Act,New;rewrite New in Act;injection Act as <-.
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;unfold Yj;rewrite(f_equal memory End:memory t=memory u).
refine(conj(eq_trans Ptr Slot)(conj _(conj Key Place))).
destruct Place as[->|High];[|rewrite Upper by exact High;exact Field].
pose proof(Ycz s ev rec(proj1 Xs))as Low.
destruct(YEK en u ev rec hp op
Price Fetch M Fr Low Gap(proj1(proj1 Xs))H Max Call)as(_ & _ & Keep).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);exact Field.
Qed.
End Qdwk.

Module Qdwl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qcar QbpB Q2Q Qcap QDj QbX1 QaW0 Qci2 QLW Qazo Qpx QbrC Qa4l QdA Qas QY QT Qel Qjf Qb8 Qan QaK QZ Qa1 Qap Qca QaE QuH QaD Qpb QhE Qp1 Qbp Qai QJ Qac Qaa QN QG Qk5 Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.




Import QaeS.

Theorem Yih3 input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->Yu1 s msg bs ->((op=49 \/op=63 \/op=59) \/op=60 \/op=71) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
YwM s ->YwM t.
Proof.
intros D start main builder Copy Loc Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

destruct(YjR s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
assert(Clear:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Pair:Ydo s t ev rec /\ Yj t ev 112=Yj s ev 112).
{ destruct Pair as((((A & T & _) & _) & Obs) & Ptr).
exact(YaUp s t ev rec tail root stack Spill N A T Obs Ptr(Saved ev rec tail(conj Ev(conj Cur Spill)))). }
destruct Kind as[Acc|[->| ->]].
- split.
+ destruct(YbBD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as((((Xt & _) & _ & Obs) & _) & _);exact(conj Xt Obs).
+ exact(YbTf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Acc Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- split.
+ destruct(YbGv input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as((((Xt & _) & _ & Obs) & _) & _);exact(conj Xt Obs).
+ exact(proj2(YbYK input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell)).
- pose proof(Loc ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
pose proof(Ycaa input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak)as W.

destruct(W _ D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call(or_intror Clear)Hand Cell)as(Bank & _ & Keep).
exact(conj Bank Keep).
Qed.

Theorem Yifs input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo(R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(forall en:S,Yl en=Yl s ->YdU en) ->Yu1 s msg bs ->
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
YwM s ->~YwM(dec_clock t) ->
YaGq s t R ->
YaGq s t(fun en op=>R en op /\~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71)).
Proof.
intros D start main builder Copy Loc Root At U P Time Floor Before After KeyGap Sep Bank Live Old Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
exact(Yih3 input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo
D(Copy en eq_refl)Loc Hit Root(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log builder msg fence first s en eq_refl Live)
Fetch Call(creation_frame s en eq_refl Old)).
Qed.
End Qdwl.

Module Qdwm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbX1 QaW0 Qci2 Qatc Qavd Quj Qug Qazo Qpx QdA Qga QcK Qa1 Qca QaE QbQ QQ QbS Qbp Qab Qt3 QJ Qac Qaa QN QG Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.



Theorem Yifr(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(R:S->word 8->Prop):
mapped start ->reached QG.entry_call start YU s ->
Y7 s ->log_ready s bs tx msg fence first ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
(forall en:S,Yl en=Yl s ->YdU en) ->
YwM s ->~YwM(dec_clock t) ->
YaGq s t R ->YaGq s t(fun en op=>R en op /\~160<=w2n op<=164).
Proof.
intros M At Arena Res Sep Bank Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
pose proof(Yn _ _ _ _ _ _ At Site)as Reach.
pose proof(path_mapped _ _ _ _ M Reach)as Men.
pose proof(Ytk start s en eq_refl(N.le_refl _)Bank)as Bn.
destruct(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:Yab en ev).
{ destruct Bn as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold YD in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(Yub en ev Buf Arena(Copy en eq_refl ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(Ybo en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydp en ev)as Al.
destruct(YarU start en u root stack ev rec tail l(w2n op)_ _
M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((((A & C & _) & _) & Obs) & _).
refine(YaUp en u ev rec tail root stack Spill N A C Obs _
(creation_frame s en eq_refl Saved ev rec tail(conj Ev(conj Cur Spill)))).
assert(Pen:YtC en ev rec[])by
(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]).
assert(Tail:YSa en ev[])by(intros l' d c _ _ _ _ _ p r b len[]).
pose proof(Ysf s en bs tx msg fence first ev eq_refl(Res ev Ev))as ResE.
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _).
pose proof(YaoN en ev rec[]l bs tx msg fence first hp P Pen(proj2(proj2(proj2 X)))ResE Tail Rt Ptr Hi)as Storage.
destruct(Y3N start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage
M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & _ & _ & _ & Slots & _).
exact(Slots 112(or_introl eq_refl)).
Qed.
End Qdwm.

Module Qdwn.
Import Qlj Qtj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qkh QbX1 QaW0 Qci2 QaeS QcG0 QauF QbGI Qan5 Quj Qug QaLQ QEj Qazo Qpx Qpa Qa4o Qc0M QaBZ QanK Qcua Qbud QbwJ Qto QbGJ Qbt9 Qvg Q8y Qa4l Quw QctL QdA Qas QY QT Qau QR6 Qjf Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb Qp1 QQ QlT Qbp Qab Qai QJ Qac Qaa QN QG Qaz Qeu QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.

Theorem YijG input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock sys ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log builder msg fence first t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
YwM s ->YwM t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
Ydo s t ev rec /\YeG s t bs tx msg fence first /\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(Yzf ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YQ5 ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ycae input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(YIO s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & Reg & _).
destruct(proj1 Xt)as(A & Cnew & _).
refine(YaUp s t ev rec tail root stack Spill N A Cnew Obs _(Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(YjR s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
exact(proj2(proj2(Yd20 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _
D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call(conj Cls Rx)Hand Cell))).
Qed.

Theorem Yifx input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
(forall en:S,Yl en=Yl s ->YdU en) ->
YwM s ->~YwM(dec_clock t) ->
YaGq s t R ->YaGq s t(fun en op=>R en op /\w2n op<>93).
Proof.
intros D start main Sys At U P Time Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(YijG input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(Copy en eq_refl)Sys(Yn _ _ _ _ _ _ At Site)U P Cut After Fields Key Kpl PL
(YiR start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
Fetch Call(creation_frame s en eq_refl Saved)).
Qed.

Theorem Yii4 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n(YE bs)+64<=w2n log ->
Yu1 s msg bs ->YfO s tx ->Ybx s msg ->
Yabn s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log builder msg fence first t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->
YwM s ->YwM t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks Warm(head & cell & dir & floor & packet & stop & G & O & BA & Low & _)After Fields Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(YaWd input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt & Obs) & _).
destruct(proj1 Xt)as(A & Cnew & _).
refine(YaUp s t ev rec tail root stack Spill N A Cnew Obs _(Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(YjR s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
exact(Ybf5 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
Qed.

Theorem Yifv input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n(YE bs)+64<=w2n log ->
Yu1 s msg bs ->YfO s tx ->Ybx s msg ->
Yabn s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
(forall en:S,Yl en=Yl s ->YdU en) ->
YwM s ->~YwM(dec_clock t) ->
YaGq s t R ->YaGq s t(fun en op=>R en op /\w2n op<>84).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks Warm G Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:Yabn en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(Yii4 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(Copy en eq_refl)Sys(Yn _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y3O s en tx eq_refl eq_refl eq_refl Marks)Warm Ge After Fields Key Kpl PL
(YiR start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
Fetch Call(creation_frame s en eq_refl Saved)).
Qed.

Theorem Yii7 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n(YE bs)+64<=w2n log ->
Yu1 s msg bs ->YfO s tx ->
Yabn s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+YH<=w2n tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log builder msg fence first t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->
YwM s ->YwM t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks(head & cell & dir & floor & packet & stop & G & O & BA & Low & Older)After Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
pose proof(YjS input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:Ybq s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(YdUS input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres & Et & Ct).
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(Ya94 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))
as(cm & target & Ptr & Cell & Slot & Lookup).
destruct(Loc ev Ev)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w ->
(forall i,i<=192 ->i<>112 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(Ybuc input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low
Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call
_ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(YaUp s t ev rec tail root stack Spill N Et Ct _ _(Saved ev rec tail(conj Ev(conj Cur Spill)))).
- intros a(Obs & Diff).
assert(Bound:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- unfold Yj;apply Keep.
+ rewrite Off by lia;lia.
+ intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+ intros m Im A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.

Theorem Yifw input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n(YE bs)+64<=w2n log ->
Yu1 s msg bs ->YfO s tx ->
Yabn s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
(forall en:S,Yl en=Yl s ->YdU en) ->
YwM s ->~YwM(dec_clock t) ->
YaGq s t R ->YaGq s t(fun en op=>R en op /\w2n op<>85).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks G Before After Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:Yabn en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(Yii7 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(Copy en eq_refl)Sys(Yn _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y3O s en tx eq_refl eq_refl eq_refl Marks)Ge After Key Kpl PL
(YiR start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
Fetch Call(creation_frame s en eq_refl Saved)).
Qed.

Theorem Yigg input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Yu1 s msg bs ->YfO s tx ->Yq4 msg tx s ->
log_ready s bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log builder msg fence first t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->
YwM s ->YwM t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Marks Orders Res Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YfPs input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as(Pres & Et & Ct & Keep).
destruct(Yeol input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as(_ & _ & Ptr & High).
refine(YaUp s t ev rec tail root stack Spill N Et Ct _ Ptr(Saved ev rec tail(conj Ev(conj Cur Spill)))).
intros a([(i & I & ->)|HiA] & Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
Qed.

Theorem Yifq input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yu1 s msg bs ->YfO s tx ->Yq4 msg tx s ->
log_ready s bs tx msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
YwM s ->~YwM(dec_clock t) ->
YaGq s t R ->YaGq s t(fun en op=>R en op /\w2n op<>255).
Proof.
intros D start main Sys At U P Time Floor Loc Marks Orders Res Before After Layout Post Sep Bank Live Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(Yigg input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Loc(Y3O s en tx eq_refl eq_refl eq_refl Marks)
(Y56 msg tx s en eq_refl Orders)
(fun e A=>Ysf s en bs tx msg fence first e eq_refl(Res e A))
(YiR start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
Fetch Call(creation_frame s en eq_refl Saved)).
Qed.
End Qdwn.

Module Qcjp.

Import Qlj.
Import Qdu6 QcHM QciZ Qdvv Qug.
Import Qazo QanK QdvA QbzN Qbnu QbpE Qbnv QbYg QbYh QblL QbrE Qci7 Q8i Qc0S Qave Qcc QcHk Qtj.
Import Qad QcO.
Import QbwU Qr2 Qoc.
Import Qa8r.
Import QlT QdZ QR6.
Import QdvN.
Import QCE.
Import QbwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbpA Qan QuH Qaz QblF Qas Qau QcL QdA QaE QUK QbYj QaIP Q8y QaD QcZM QbZ Qai Qpx QbS Qcy Qaj Qab QQ QG Qc6 QaQ Qor Qaa QJ Qag.
Import QbwR QatA Q1H Qvg QaK Qdi Qa1 Qbj Qca Qak QbE Qa5 Qbp QaH QN Qay.
Import Qbgj.
Import Qac QaEf Qgx QbpD QdvO Qxq Qbu Qbr.
Import QbpC QarQ Qaf6 QWp Qbt8 Quw QdvP QcH4 QbwE.
Import Qbrz QciQ QbwM.
Import Qctu QaLQ QcG8 QbS7 QY.
Import Qc0l.
Import QciU Qc0m Qc0n QbKe.
Import QciY QcHJ.
Import QdvQ Qaw8 QblJ QeD QDj QaeS Qa7.
Import Qc0y Q4v.
Import Qc0A.
Import QdvR QaIM Qm4 Qeg Qsl QeJ Qeu.
Import QdvS Qpa Qpb.
Import Qdv4.
Import Qdwe QjY Qp1.
Import QcH9 Qdwj QaW Qa9J.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Import Quj QhR QiF Qa4l Qdwk QcHc QcZ0 QcZ1 QGw QbQ.
Import Qa6 QaW0 QbX1 Qci2 Qho Qdwl Qdwm Qdwn Qa4n Qa9G QcO Qsg QBL Qer Qd6.
Import QcHF QctZ QcaF QciW Qb3D QbOO QXH Qj3 Qaw QbZ QfO.

Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).



Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Definition Yf2E(s d y:S)op:Prop:=
let f:=Yaz op in
exists ev h t r,YD s ev /\reached Yz d(Yh f)h /\Yl h=Yl s /\
evaluate(Yh f,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z v,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,v) /\Yl y=Yl v)) /\
((YevS s bs pl rows n bo arr tx log buf address msg fence first lo h f ev /\
(YfO s tx ->
Ycu1 s bs pl rows n bo arr tx log buf address msg fence first lo h f ev /\
~Ycx bs tx msg fence first s ev)) \/
(YcRI f h t r ev /\exists pre,
evaluate(before_mark YbU(Yh f),h)=(None,pre) /\
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
~paid_ready bs pl rows n bo arr tx log buf msg fence first h pre ev /\
(YfO s tx ->~Ycx bs tx msg fence first s ev))).

Lemma YjwE s d y op:
YfO s tx ->(forall ev,YD s ev ->Ycx bs tx msg fence first s ev) ->
~Yf2E s d y op.
Proof.
intros Links Loc(ev & h & t & r & Active & _ & _ & _ & _ & Cases).
destruct Cases as[(_ & Failed)|(_ & pre & _ & _ & _ & Failed)].
- exact(proj2(Failed Links)(Loc ev Active)).
- exact(Failed Links(Loc ev Active)).
Qed.

Definition creation_writers(_:S)(op:word 8):Prop:=
(List.In(w2n op)Yfi /\~160<=w2n op<=164) /\
~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71).

Definition YelV(s:S)(op:word 8):=creation_writers s op /\w2n op<>93.
Definition YelM(s:S)(op:word 8):=YelV s op /\w2n op<>84.
Definition YelP(s:S)(op:word 8):=YelM s op /\w2n op<>85.

Lemma creation_boundary(s t:S):
YaGq s t(fun en op=>YelP en op /\w2n op<>255) ->YSr s t.
Proof.
intros(pc & op & u & Pc & Fetch & Site & Call & End & (_ & Early & Short) & Other).
destruct Other as((((((Bytes & Logs) & Accounts) & Store) & LoadNo) & Sstore) & Kill).
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes Accounts Store LoadNo Sstore Logs Kill.
unfold Yfi in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try(cbn[YED YJL]in *;lia).
exact(YeEj op Launch Test).
Qed.

 
Definition YePD(head:S)cut C G:Prop:=
YfKc head msg bs tx fence first YSr cut C G \/
Yg0M bs tx msg fence first head(fun s t=>YSr s t /\YwM s)cut C G \/
Yhhe head msg bs(fun s t=>YSr s t /\YfO s tx /\Yban head t msg /\
Yok bs tx msg fence first s /\YwM s)cut C G \/
Ygnd head tx(fun s t=>YSr s t /\Yu1 s msg bs /\
Yok bs tx msg fence first s /\YwM s)cut C G.

 
Local Abbreviation launch_facts:=(YBf bs tx msg fence first).
Definition YbI9(start x:S):Prop:=
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x /\
YbL start x /\Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x).

Definition YeEg(start head:S)cut(C G:S->Prop):Prop:=
exists x y,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
YbI9 start x /\YbI9 start y /\Yln x /\Good x /\
launch_facts(dec_clock x) /\Yxq(dec_clock x)y(Ydpk(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo) /\
Yc34 bs tx msg fence first y /\~Yu1 y msg bs.

Lemma YggG input ctxt s0 k lower(head:S)cut C G:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=cut ->mapped head ->reached QG.entry_call start driver head ->
(forall en,reached QG.entry_call start Ybm en ->cut<=clock en ->Y7 en) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<=clock x ->YbI9 start x) ->
Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->cut<clock x ->Good x) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
C x ->G x ->YbI9 start x ->launch_facts(dec_clock x) ->YeEr bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) /\
YdKW bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) /\
creation_setup bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) /\
Yf3r(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo /\
(forall y,Yxq(dec_clock x)y(Ydht(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo) ->
Yxq(dec_clock x)y(Ydpk(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo))) ->
YePD head cut C G ->YeEg start head cut C G.
Proof.
intros D start U P Floor M At Arena Past Credit Earlier Setup Loss.
assert(Build:forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<=clock y ->clock y<clock x ->C x ->G x ->C y ->G y ->
Yu1(dec_clock x)msg bs ->YfO(dec_clock x)tx ->
Yok bs tx msg fence first(dec_clock x) ->YwM(dec_clock x) ->
YSr(dec_clock x)y ->~launch_facts y ->YeEg start head cut C G).
{ intros x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch Bad.
pose proof(Past x Tr On ltac:(lia))as Pre.
pose proof(Past y(QbE.prefix_next head x y Tr On Run)Next Bound)as Post.
pose proof(Credit x Tr On ltac:(lia))as Meter.
pose proof(Earlier x Tr ltac:(lia))as Packet.
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Tr))as Loop.
destruct(YeF x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
assert(Arenas:forall en,reached YU(dec_clock x)Ybm en ->Y7 en).
{ intros en R;apply(Arena en(Yn _ _ _ _ _ _ Iter R)).
pose proof(YwH _ _ _ _ R)as Time;rewrite Run in Time;cbn[snd]in Time;lia. }
pose proof(YjpB start(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M(Ycf head x Tr))Launch(proj1 Post)Arenas
(conj Loc(conj Marks(conj Saved Links)))Bad)as Handler.
pose proof(Setup x Tr On ltac:(lia)Cx Gx Pre(conj Loc(conj Marks(conj Saved Links))))as(Ready & PaidReady & CreateReady & Bridge & Success).
pose proof(Qb3D.Yjqk x(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M(Ycf head x Tr))Meter eq_refl
(QNK.YJR(dec_clock y)y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2(proj2 Post))))
Arenas Ready Handler)as Gap.
pose proof(YiE4 input ctxt s0 k(dec_clock x)y bs tx msg fence first D Iter Gap)as Rest.
pose proof(Yj3Y start(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M(Ycf head x Tr)) (proj1 Post)Arenas Bad Rest)as Cases.
pose proof(Yhw0 input ctxt s0 k lower(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo D U P Iter ltac:(rewrite Run;cbn[snd];lia)Arenas
(path_mapped _ _ _ _ M(Ycf head x Tr))PaidReady Cases)as ActiveLaunch.
pose proof(Yj4n input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Iter ltac:(rewrite Run;cbn[snd];lia)PaidReady ActiveLaunch)as Paid.
pose proof(Yigy(dec_clock x)y bs tx msg fence first
(path_mapped _ _ _ _ M(Ycf head x Tr))Paid)as Switch.
pose proof(Ykr8 bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y CreateReady Switch)as Generic.
pose proof(YktD bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y
(path_mapped _ _ _ _ M(Ycf head x Tr))Generic)as Sender.
pose proof(Success y(Bridge y start(proj1 Post)Bad Sender))as Created.
pose proof(YkuW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo y Created)as NewHead.
exists x,y;exact(conj Tr(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy
(conj Pre(conj Post(conj Meter(conj Packet(conj(conj Loc(conj Marks(conj Saved Links))) (conj Created NewHead)))))))))))))))). }
destruct Loss as[Creation|[Suspended|[Target|Mark]]].
- destruct Creation as(x & y & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Marks & Saved & Links & Bad & Launch).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & _ & _ & Good);exact(Bad(creation_frame y(dec_clock y)eq_refl Good)).
- destruct Suspended as(x & y & rec & p & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Marks & Saved & (Launch & Links) & Edge & Lost).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & _ & Good & _);exact(Lost(Good rec p Edge)).
- destruct Target as(x & y & ev & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Active & Bad & (Launch & Marks & _ & Saved & Links) & _).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(Good & _);exact(Bad(Good ev Active)).
- destruct Mark as(x & y & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Marks & Bad & _ & Launch & Loc & Saved & Links).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & Good & _);exact(Bad Good).
Qed.

Lemma YgzZ input ctxt s0 k sys lower bound head kb(G:S->Prop)dst x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yq7 head bound ->lower<=bound ->bound<clock x ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg) ->YfO head tx ->
YwM(dec_clock(YcY head)) ->
Yok bs tx msg fence first(dec_clock(YcY head)) ->
QbE.driver_prefix head x ->Yal Yap x=true ->
(forall z,QbE.driver_prefix head z ->clock x<=clock z ->Layout start kb z /\G z) ->
(forall z,QbE.driver_prefix head z ->clock x<=clock z ->Good z) ->
(forall z,G z ->YbT z tx) ->
(forall v,G v ->Ybx v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+YH<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+YH<=floor /\
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock v)) ->
(forall v,G v ->Yabn(dec_clock v)bs pl rows n bo arr tx log buf address msg fence first) ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)Yd2=Some(ValWord kb)) ->mapped head ->
(forall z,QbE.driver_prefix head z ->Yal Yap z=true ->clock x<=clock z ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo z /\YbL start z /\
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)) ->
~Yek bs tx msg fence first(dec_clock x) ->
Yah bs tx ->YePD head(clock x) (Layout start kb)G /\
YeWN bs tx msg fence first head(clock x).
Proof.
intros D start At Sys Route Time U P Credit LeBound Lt Sponge LogStart KeyGap JournalEnd To End HeadSlot SeedMarks CreationSeed SavedSeed Prefix On States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey M Past Fail StorageOrder.
assert(Filter:forall z out,QbE.driver_prefix head z ->Yal Yap z=true ->clock x<=clock z ->
evaluate(YU,dec_clock z)=(None,out) ->YfO(dec_clock z)tx ->
((Yu1(dec_clock z)msg bs /\~Yu1 out msg bs) \/Ybut(dec_clock z)out tx) ->
YdSm(dec_clock z)out /\
(Ydgl(dec_clock z)out ->Yfe(dec_clock z)out tx msg) /\
(Yu1(dec_clock z)msg bs ->YeTW(dec_clock z)out ->
Yfe(dec_clock z)out tx msg /\Yu1 out msg bs) /\
(Yu1(dec_clock z)msg bs ->~Yu1 out msg bs ->
Ye2R(dec_clock z)out msg)).
{ intros z out Path Guard Bound Run MarkSeed Loss.
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(Yn _ _ _ _ _ _ At(Ycf head z Path))as Loop.
destruct(YeF z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(path_mapped _ _ _ _ M(Ycf head z Path))as MapZ.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Tick.
pose proof(proj1(proj1(proj1 J)))as Rt.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YlZ start z Ycc lower M0(Qau.Yad guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
assert(Buffer:forall e,YD(dec_clock z)e ->Yab(dec_clock z)e).
{ intros e Active;destruct Bank as(ev & rec & tail & root & stack & Live & _ & _ & _ & _ & Buf & _).
change(YD z e)in Active;unfold YD in Active;rewrite(proj1(proj1 Live))in Active;injection Active as <-;exact Buf. }
split.
2:{ pose proof(Yn _ _ _ _ _ _ Route(Ycf head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
split.
- exact(Yhva input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo
D Sys SysIter U P Time Sponge MapZ Tick J Run).
- destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & Rows) & Gz).
split;[exact(Ykjp input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log msg fence first buf address lo items kb
D Sys SysIter U P Time Sponge MapZ Tick J Arena
(proj1(YpZ z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl))Buffer KeyGap JournalEnd(Orders z Gz)
(YcK z(dec_clock z)bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items LogStart JournalEnd eq_refl Rows)SP Nib Kpl PL
(StableKey _ _(Ycf head z Path))
(YiR start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl(proj1(States z Path Bound)))
(Storage z Gz) (WarmOrd z Gz)MarkSeed
(fun e A=>Ysf z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))Run)|].
exact(YhvC input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo
D Sys SysIter U P Time Sponge MapZ Tick J Arena
(proj1(YpZ z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl))Buffer Run). }
refine(Yh2e input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo
D Iter MapZ Tick Rt(Orders z(proj2(States z Path Bound)))Sponge Arena
(proj1(YpZ z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl))
(fun e A=>Ysf z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))
(proj2(proj2(YpZ z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl)))Buffer Run Loss _).
destruct Loss as[(Before & After)|Damage].
- exact(Ylw0 input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo
D Iter MapZ Tick Rt Run Before After).
- exact(Yilt start(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo
MapZ Tick Rt Run Damage). }
assert(Restore:forall z,QbE.driver_prefix head z ->clock x<=clock z ->
forall mid ep,Yl mid=Yl(dec_clock z) ->evaluate(epilogue_call,mid)=(None,ep) ->Yfe mid ep tx msg).
{ intros z Path Bound mid ep Frame Epi.
destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base) & Gz).
destruct(Storage z Gz)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Addr).
assert(Mid:mapped mid).
{ change(mapped(Yl mid));rewrite Frame;exact(path_mapped _ _ _ _ M(Ycf head z Path)). }
assert(Live:YgG bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
exact(YaFz bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid
(Yxi bs pl rows n bo arr tx log buf address msg fence first lo z mid Frame Live)
LogStart JournalEnd ltac:(change(2701132496<=w2n bs)in Sponge;lia)Addr Epi). }
assert(Boundary:forall z out,QbE.driver_prefix head z ->Yal Yap z=true ->clock x<=clock z ->
evaluate(YU,dec_clock z)=(None,out) ->Yal Yap out=true ->clock x<=clock out ->
Yb8O(dec_clock z)out ->Yc4J(dec_clock z)out tx msg bs \/YSr(dec_clock z)out).
{ intros z out Path Guard Cut Run Next TimeOut.
destruct(Past out(QbE.prefix_next head z out Path Guard Run)Next TimeOut)as(_ & _ & J).
apply(YkzO(dec_clock z)out tx msg bs(path_mapped _ _ _ _ M(Ycf head z Path))Run Next(Restore z Path Cut)).
- destruct J as(_ & (ev & rec & aa & ak & Fr & Lo & Gap & Stack & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))).
- destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B & _).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
assert(BothLoss:forall z out,QbE.driver_prefix head z ->Yal Yap z=true ->clock x<=clock z ->
evaluate(YU,dec_clock z)=(None,out) ->Yal Yap out=true ->clock x<=clock out ->
Yek bs tx msg fence first(dec_clock z) ->
((Yok bs tx msg fence first(dec_clock z) /\
(Yok bs tx msg fence first(dec_clock out) ->YfO out tx ->Yu1 out msg bs ->YwM(dec_clock out) ->False)) \/
~Yek bs tx msg fence first out) ->
Yb8O(dec_clock z)out ->YSr(dec_clock z)out).
{ intros z out Path Guard Bound Run Next TimeOut Live Loss Dmg.
pose proof Live as(Located & Links & _ & Matched).
destruct(Boundary z out Path Guard Bound Run Next TimeOut Dmg)as[Pop|Launch];[exfalso|exact Launch].
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base) & Gz).
destruct(Storage z Gz)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Addr).
destruct(PopState z Gz)as(cell & dir & floor & packet & stop & Len & Fit & _ & Output & Array & Height & Gpre).
assert(LiveZ:YgG bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
rewrite Len in Sep,LiveZ.
apply(YaGp _ Matched).
destruct(YeF z Guard)as(w & Enter & Pos & Cl).
pose proof(Yn _ _ _ _ _ _ Route(Ycf head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Yg0K input ctxt s0 k lower sys head(dec_clock z)out
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M0(Qau.Yad guestAst _ s0 D)Sys SysIter U P Time PL LogStart JournalEnd
Output Array Height SP Nib(YjS input ctxt s0 k sys driver head D Sys Route)StorageOrder
(Ytk start z(dec_clock z)eq_refl ltac:(change(clock z-1<=clock z);lia)Bank)
Located _).
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B & _);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Placed:Yce out).
{ destruct(Past out(QbE.prefix_next head z out Path Guard Run)Next TimeOut)
as(_ & _ & _ & (ev & rec & aa & ak & Fr & Lo & Gap & Stack & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))). }
destruct Loss as[(Saved & Lost)|Lost].
- exact(YkZr bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop
(path_mapped _ _ _ _ M(Ycf head z Path))Gpre LiveZ Fit LogStart JournalEnd
ltac:(change(2701132496<=w2n bs)in Sponge;lia)Addr PlFence BoFence Sep Bank J Links Limit Placed Matched Saved Lost Pop).
- exact(YkvX bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop
(path_mapped _ _ _ _ M(Ycf head z Path))Gpre LiveZ Fit LogStart JournalEnd
ltac:(change(2701132496<=w2n bs)in Sponge;lia)Addr PlFence BoFence Sep Bank J Links Limit Placed Live Lost Pop). }
split.
2:{ intros z out Path Guard Bound Run Next TimeOut Live Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut Live(or_intror Lost)). }
assert(AtLoss:forall z out,QbE.driver_prefix head z ->Yal Yap z=true ->clock x<=clock z ->
evaluate(YU,dec_clock z)=(None,out) ->Yal Yap out=true ->clock x<=clock out ->
Yu1(dec_clock z)msg bs ->YfO(dec_clock z)tx ->Yok bs tx msg fence first(dec_clock z) ->
YwM(dec_clock z) ->
(Yok bs tx msg fence first(dec_clock out) ->YfO out tx ->Yu1 out msg bs ->YwM(dec_clock out) ->False) ->
Yb8O(dec_clock z)out ->
YSr(dec_clock z)out).
{ intros z out Path Guard Bound Run Next TimeOut Located Links Saved Matched Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut
(YgNp bs tx msg fence first(dec_clock z)(conj Located(conj Links(conj Saved Matched))))
(or_introl(conj Saved Lost))). }
unfold YePD.
refine(YiNb head msg bs tx _ _ _ _(clock x) (Layout start kb)G pl rows n bo arr log(BuilderKeyBuffer buf)fence first
CreationSeed SavedSeed(YjwI head msg bs dst HeadSlot To End)SeedMarks States _ _ _ _ _ x Prefix On(N.le_refl _)_).
- intros z Path _ Bound.
destruct(proj1(States z Path Bound))as(ws & item & L & _ & _ & _ & _ & _ & _ & prior &
(rn & _ & _ & _ & _ & Runtime & _) & _);exact Runtime.
- intros z out Path Guard Cut Run Next TimeOut Before Links Saved Matched After.
destruct(Filter z out Path Guard Cut Run Links(or_introl(conj Before After)))as(A & Records & Self & B).
split.
+ refine(AtLoss z out Path Guard Cut Run Next TimeOut Before Links Saved Matched(fun _ _ H _=>After H)_).
apply YgSg;[exact(YjWM _ _ tx msg A(B Before After)Records)|].
intro Hit;exact(After(proj2(Self Before Hit))).
+ split;[exact Links|split;[|exact(conj Saved Matched)]];apply NNPP;intro Stable;apply After;intros ev Active.
exact(YgYJ head out ev msg bs dst To End Stable Active).
- intros z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched Lost Damage.
destruct(Filter z out Path Guard Bound Run Links(or_intror Damage))as(A & B & Self & _).
split;[|exact(conj Loc(conj Saved Matched))].
assert(Dmg:Yb8O(dec_clock z)out).
{ apply YgSg;[split;[exact A|intro Hit;exact(Lost(proj2(B Hit)Links))]|].
intro Hit;exact(Lost(proj2(proj1(Self Loc Hit))Links)). }
refine(AtLoss z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched(fun _ L _ _=>Lost L)Dmg).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
split;[|exact Matched].
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(Yn _ _ _ _ _ _ At(Ycf head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YlZ start z Ycc lower M0(Qau.Yad guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
destruct(YaQ YI YU(dec_clock z))as(j & W).
enough(Pending:Yqy(dec_clock z)out j Yb93).
{ destruct(Ye4e _ _ _ Pending)as[Finish|Launch];[|exact Launch].
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched(fun Ok _ _ _=>Bad Ok)
(ex_intro _ j(conj W(or_introl Finish)))). }
destruct(YeF z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(Yn _ _ _ _ _ _ Route(Ycf head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
pose proof(QbE.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(YiR start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl(proj1(States z Path Bound)))as LayoutZ.
pose proof(Ytk start z(dec_clock z)eq_refl ltac:(change(clock z-1<=clock z);lia)Bank)as BankZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(YkYh input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time Sponge Loc Marks(conj(WarmOrd z Gz) (Orders z Gz))
(fun e A=>Ysf z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))
LogStart JournalEnd LayoutZ Jout Live BankZ J Saved Bad _).
refine(YkYk start(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j
M0 Iter Arena(fun e A=>Ysf z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))
Live BankZ(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(YkYr input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time SP Nib KeyGap Loc Marks(Storage z Gz)
LogStart JournalEnd(StableKey _ _(Ycf head z Path))Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(YkYq input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time SP Nib KeyGap Loc Marks(WarmOrd z Gz) (Storage z Gz)
LogStart JournalEnd(Orders z Gz) (StableKey _ _(Ycf head z Path))Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(YkYo input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys SysIter U P Time Sponge Loc Jout Live BankZ J Saved Bad _).
refine(YkYs input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time LogStart JournalEnd(Orders z(proj2(States z Path Bound)))
(StableKey _ _(Ycf head z Path))Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(YkYi input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live
BankZ J
(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(YkYf input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live
BankZ J
LayoutZ Saved Bad _).
exact(YkYn input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j
D(path_mapped _ _ _ _ M0 Loop)Iter Live
BankZ
Arena Run W Saved Bad Sponge
(fun en Eq=>proj2(proj2(YpZ z en(Credit z Path Guard ltac:(lia))Eq)))).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
destruct(YaQ YI YU(dec_clock z))as(j & W).
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(Yn _ _ _ _ _ _ At(Ycf head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YlZ start z Ycc lower M0(Qau.Yad guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
destruct(Yifu start(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j
(path_mapped _ _ _ _ M(Ycf head z Path))
(YTP start bs pl rows n bo arr tx log buf address msg fence first lo z
(proj1(Past z Path Guard Bound)))Run W Matched Bad)as[Finish|Dispatch].
2:{ destruct(YeF z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(Ytk start z(dec_clock z)eq_refl ltac:(change(clock z-1<=clock z);lia)Bank)as BankZ.
pose proof(Yn _ _ _ _ _ _ Route(Ycf head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
apply creation_boundary.
pose proof(QbE.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(YiR start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl(proj1(States z Path Bound)))as LayoutZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(Yifq input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb YelP
D Sys SysIter U P Time Sponge Loc Marks(conj(WarmOrd z Gz) (Orders z Gz))
(fun e A=>Ysf z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))
LogStart JournalEnd LayoutZ Jout Live BankZ J Matched Bad _).
refine(Yifw input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb YelM
D Sys SysIter U P Time SP Nib KeyGap Loc Marks(Storage z Gz)
LogStart JournalEnd(StableKey _ _(Ycf head z Path))Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
refine(Yifv input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb YelV
D Sys SysIter U P Time SP Nib KeyGap Loc Marks(WarmOrd z Gz) (Storage z Gz)
LogStart JournalEnd(Orders z Gz) (StableKey _ _(Ycf head z Path))Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
refine(Yifx input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_writers
D Sys SysIter U P Time LogStart JournalEnd(Orders z(proj2(States z Path Bound)))
(StableKey _ _(Ycf head z Path))Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
refine(Yifs input ctxt s0 k sys(dec_clock z)out lower bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ op=>List.In(w2n op)Yfi /\~160<=w2n op<=164)
D(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Loc
Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live BankZ J Matched Bad _).
refine(Yifr start(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ op=>List.In(w2n op)Yfi)
M0 Iter Arena(fun e A=>Ysf z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))
Live BankZ(fun en Eq=>proj1(YpZ z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
exact(Yift input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo
D(path_mapped _ _ _ _ M0 Loop)Live Iter BankZ Arena Sponge
(fun en Eq=>proj2(proj2(YpZ z en(Credit z Path Guard ltac:(lia))Eq)))Matched Bad Dispatch). }
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched(fun _ _ _ Ok=>Bad Ok)
(ex_intro _ j(conj W(or_introl Finish)))).
- intros(Loc & Links & Saved & Matched);apply Fail;apply YgNp.
exact(conj Loc(conj(Y3O x(dec_clock x)tx eq_refl eq_refl eq_refl Links)(conj Saved Matched))).
Qed.

 
Definition YgNg(start head:S)hi cut:Prop:=
exists x y,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\clock y<clock x /\clock x<=hi /\
YbI9 start x /\YbI9 start y /\
Yek bs tx msg fence first(dec_clock x) /\~Yek bs tx msg fence first y /\
Yxq(dec_clock x)y(Yc33 bs tx msg fence first).

Lemma Ykvy input ctxt s0 k sys lower kb head hi cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
(forall en,reached QG.entry_call start Ycc en ->cut<=clock en ->Y7 en) ->
Yq7 head cut ->
(forall z,QbE.driver_prefix head z ->cut<clock z ->
YbT z tx /\
log_ready z bs tx msg fence first /\Layout start kb z) ->
(forall z,QbE.driver_prefix head z ->Yal Yap z=true ->cut<=clock z ->YbI9 start z) ->
YgNI bs tx msg fence first head hi cut ->YgNg start head hi cut.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier Past(x & y & pc & op & u & Path & On & Run & Next & Low & Less & High & Old & Bad &
Pc & Fetch & Site & Call & End & Long & Bytes).
pose proof(Past x Path On ltac:(lia))as Pre.
pose proof(Past y(QbE.prefix_next head x y Path On Run)Next Low)as Post.
exists x,y;refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High
(conj Pre(conj Post(conj Old(conj Bad _))))))))))).
refine(YkvU input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb x y
D Sys Route U P Time Floor Before After Key Arena Credit Earlier Path On Run Low Less Pre Post Old Bad _).
apply creation_boundary.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long _)))))).
clear - Bytes.
unfold YelP,YelM,YelV,creation_writers,Yfi.
cbn[List.In]in Bytes|-*;lia.
Qed.

Lemma YgzR input ctxt s0 k sys lower kb head x C G:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
(forall en,reached QG.entry_call start Ycc en ->clock x<=clock en ->Y7 en) ->Yq7 head(clock x) ->
QbE.driver_prefix head x ->Yal Yap x=true ->
~Yek bs tx msg fence first(dec_clock x) ->
mapped head ->YeWN bs tx msg fence first head(clock x) ->
(forall z,QbE.driver_prefix head z ->Yal Yap z=true ->clock x<=clock z ->YbI9 start z) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)Yd2=Some(ValWord kb)) ->
(forall z,QbE.driver_prefix head z ->clock x<clock z ->
YbT z tx /\log_ready z bs tx msg fence first /\Layout start kb z) ->
w2n YF<=w2n pl ->Ya9 start pl ->
(forall z,QbE.driver_prefix head z ->clock x<clock z ->
Ybx z msg /\Yabn(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first) ->
YeEg start head(clock x)C G ->Yah bs tx ->False.
Proof.
intros D start Root Sponge Arena MeterPast Path On Fail Map Boundary Past Sys Route U P Time Before After Key Kpl PL Stable Earlier SP Nib Storage(z & out & Pz & Guard & Run & Next & Bound & Less & Cz & Gz & Co & Go &
Hz & Ho & Meter & GoodZ & Facts & Handler & Ready & Bad).
intro Order.
enough(YgNg start head(clock out) (clock x))as Later.
{ destruct Later as(u & v & Tr & Enter & Step & _ & Low & Drop & _ & Pre & Post & Old & Lost & Launch).
exact(Ykvf input ctxt s0 k sys head(clock x)lower bs pl rows n bo arr tx log buf address msg fence first lo kb u v
D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Tr Enter Step Low Drop Pre Post Old Lost Order Launch). }
refine(Ykvy input ctxt s0 k sys lower kb head(clock out) (clock x)D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Past _).
refine(YlSU bs tx msg fence first input ctxt s0 k sys head(clock x) (clock out)lower pl rows n bo arr log buf address lo kb
D Sys Route U P Time Sponge Before After Key Arena MeterPast Past Kpl PL Stable Earlier SP Nib Storage _).
refine(Yiwm bs tx msg fence first head(clock out) (clock x)Map Boundary input ctxt s0 k pl rows n bo arr log buf address lo D Root Sponge Arena MeterPast Past _).
refine(YkvG bs tx msg fence first head out x
(QbE.prefix_next head z out Pz Guard Run)Path Bound On Ready _).
exact Fail.
Qed.

Definition YfDP(head:S)cut(C G:S->Prop):Prop:=
exists x y j,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\YGE y /\Good(dec_clock x) /\~Good y /\
source_work YI YU(dec_clock x)=Some j /\
YbM(dec_clock x)y j /\Yek bs tx msg fence first x.

Definition Ygk5(head:S)cut(C G:S->Prop)(R:S->word 8->Prop):Prop:=
exists x y j,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\YGE y /\Good(dec_clock x) /\~Good y /\
source_work YI YU(dec_clock x)=Some j /\
((YbM(dec_clock x)y j /\Yek bs tx msg fence first x) \/ ~YbM(dec_clock x)y j /\exists pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) /\
R(dec_clock x)b /\
Yek bs tx msg fence first(dec_clock x) /\
w2n b<>255 /\
~(w2n b=240 \/w2n b=245) /\
w2n b<>85 /\ w2n b<>84 /\ w2n b<>71 /\ (w2n b<>244 /\w2n b<>250) /\
~(w2n b=241 \/w2n b=242)).


Lemma Ygl5 input ctxt s0 k sys head lower bound cut final kb(G:S->Prop)R dst:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
reached QG.entry_call start driver head ->lower<=bound ->bound<cut ->final<=cut ->Yq7 head bound ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->bound<clock x ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x /\YbL start x /\
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->
(forall x,QbE.driver_prefix head x ->cut<=clock x ->Layout start kb x /\G x) ->
(forall x,QbE.driver_prefix head x ->cut<clock x ->Good x) ->
(forall x,G x ->YbT x tx) ->
(forall v,G v ->Ybx v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+YH<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+YH<=floor /\
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock v)) ->
(forall v,G v ->Yabn(dec_clock v)bs pl rows n bo arr tx log buf address msg fence first) ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)Yd2=Some(ValWord kb)) ->
Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg) ->YfO head tx ->
YwM(dec_clock(YcY head)) ->
Yok bs tx msg fence first(dec_clock(YcY head)) ->
Yah bs tx ->
YaIk bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)R ->
(forall z,QbE.driver_prefix head z ->Yal Yap z=true ->cut<clock z ->
Yek bs tx msg fence first z) /\
Ygk5 head final(Layout start kb)G R.
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Bound Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order(x & y & j & Trace & On & Iter & Next & End & Cx & Old & Bad & Rest).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(proj2(States x Trace ltac:(lia)))as Gx.
assert(TxOrder:YbT(dec_clock x)tx)by exact(Orders x Gx).
destruct(States y(QbE.prefix_next head x y Trace On Iter)End)as(Cy & Gy).
pose proof(YjzD bs pl rows n bo arr tx log buf address msg fence first lo start y kb Cy Bad)as Shape.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Ready:forall pre,QbE.driver_prefix head pre ->Yal Yap pre=true ->cut<clock pre ->Yek bs tx msg fence first(dec_clock pre)).
{ intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(YgzZ input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia)Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre
(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey(path_mapped _ _ _ _ M At)
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Paid Order)as(TraceLoss & Boundary).
refine(YgzR input ctxt s0 k sys lower kb head pre(Layout start kb)G D At Sponge
(fun en PathEn BoundEn=>YlZ start en Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))TracePre OnPre Paid(path_mapped _ _ _ _ M At)Boundary
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Sys Path U P Time Before After KeyGap Kpl PL StableKey
(fun z Pz BoundZ=>conj(Orders z(proj2(States z Pz ltac:(lia))))
(conj(proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia)))))SP Nib
(fun z Pz BoundZ=>conj(WarmOrd z(proj2(States z Pz ltac:(lia))))
(Storage z(proj2(States z Pz ltac:(lia)))))_ Order).
apply(YggG input ctxt s0 k lower head(clock pre) (Layout start kb)G D U P ltac:(lia) (path_mapped _ _ _ _ M At)At
(fun en PathEn BoundEn=>YvP input ctxt s0 k lower en D U P PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))
(fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz(Separated & Banked & JointZ)OldZ.
pose proof(Yn _ _ _ _ _ _ Path(Ycf head z Pz))as SL.
destruct(YeF z GuardZ)as(wz & EnterZ & PosZ & ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+ exact(YgLU bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(YlZ start z Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
+ split.
* exact(YgL5 bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(YlZ start z Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ
(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(YpZ z h(Credit z Pz GuardZ ltac:(lia))Eq))).
* split.
-- exact(YgLs bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(YlZ start z Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(Yhem(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge
(YiR start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)
Order Before After). }
exact(Yf3s(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After
(YiR start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss. }
split.
{ intros z Pz Onz Tz;exact(YmY bs tx msg fence first(dec_clock z)z eq_refl(Ready z Pz Onz Tz)). }
pose proof(Ready x Trace On ltac:(lia))as ReadyAtLoss.
exists x,y,j;refine(conj Trace(conj On(conj Iter(conj Next(conj(N.le_trans _ _ _ Bound End)
(conj Cx(conj Gx(conj Cy(conj Gy(conj Shape(conj Old(conj Bad _)))))))))))).
destruct Rest as(W & [Clean|(NC & pc & b & Pc & Fetch & Other)]);split;try exact W;[|right;split;[exact NC|]].
{ left;split;[exact Clean|exact(YmY bs tx msg fence first(dec_clock x)x eq_refl ReadyAtLoss)]. }
exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Other|]]].

assert(Loop:reached QG.entry_call start Ycc x)by exact(Yn _ _ _ _ _ _ At(Ycf head x Trace)).
destruct(YeF x On)as(w & Guard & Pos & Cl).
assert(ReachedIter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard Pos Cl)).
pose proof(path_mapped _ _ _ _ M ReachedIter)as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)ReachedIter Iter W NC Pc)as Site.

destruct(Ynt(dec_clock x)y j(proj1 Mx)Iter W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & Last & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)(reached_root _ _)Iter W NC Pc)as LocalSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalSite Iter Call)as Tick.
destruct(Past x Trace On ltac:(lia))as(Sep0 & (e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) & Joint).
pose proof(YlZ start x Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(proj1(proj2(proj1 Xs)))as(base & cap & top & _ & _ & Top & TR & _).
assert(LayoutTick:Layout start kb(dec_clock x))by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.
set(Fail:=fun pre=>~YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
assert(Reject:forall pre,Yrj pre y ev ->Fail pre).
{ intros pre Tail Ok;apply Bad.
exact(YkFm(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack rec tail l kb Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))
LayoutTick Old Tail Ok).
}
assert(Catch:forall pre t z v exn,Yrj pre t ev ->mapped t ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,v) ->Yl y=Yl v ->Fail pre).
{ intros pre t z v exn Rt Mt Z Err CallErr Y Ok;apply Bad.
exact(YdNP(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack rec tail l kb Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))
LayoutTick Old
(Yd9C(dec_clock x)pre t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Rt
(YcKV(dec_clock x)t y z v ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After Mt Z Err CallErr Y))Ok).
}
pose proof(proj1 Linked)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Trace))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Guard Pos Cl))as SysIter.
split;[exact ReadyAtLoss|].
split.
{ intro Kind.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Sub.
assert(Bal:Yb6 en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en).
{ apply(YfT en(dec_clock x)en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first aa ak eq_refl).
exact(conj Nest(conj(conj Xs(conj(CR ev rec tail(conj Ev(conj Cur Spill)))(fun _ _=>eq_refl)))
(conj(conj(proj1(proj1 Xs))Linked)Ix))). }
refine(Yiti en u bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys lower D Sys Sub U P Time Sponge(conj(WarmOrd x Gx)TxOrder)Before After
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx)
root stack ev rec tail l aa ak Bal Fetch Call(YmY bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss)_).
intro GoodU;exact(Bad(Yvi bs pl rows n bo arr tx log buf address msg fence first lo u y Last GoodU)). }
split.
{ intro Kind.
destruct(Past x Trace On ltac:(lia))as(SepX & BankX & LiveX).
pose proof(Ycxr bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys SysIter Time Sponge KeyGap Before After Arena Cx SepX BankX LiveX
(Orders x Gx)ReadyAtLoss(proj1(proj1(Earlier x Trace ltac:(lia)))))as Setup.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ SysIter LocalSite))as BoundSite.
refine(Yijt bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)
(Ybj(Ya2(dec_clock x))pc)y(w2n b)input ctxt s0 k kb root stack ev rec tail l sys lower
D Sys(Yn _ _ _ _ _ _ SysIter LocalSite)U P Time(N.le_trans _ _ _ Time BoundSite)eq_refl Sponge Order KeyGap Mx Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))LayoutTick Old Bad _).
exact(Yihd bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)
(Ybj(Ya2(dec_clock x))pc)u y b pc sys input ctxt s0 k lower kb root stack ev rec tail l
D Site Sys SysIter Time eq_refl U P(N.le_trans _ _ _ Time BoundSite)Sponge Order ReadyAtLoss Mx Kind Fetch Call Last Setup LocalSite eq_refl
Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))LayoutTick Old Bad Shape). }
split.
{ intro Kind;apply Bad.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(Storage x Gx)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AddressBound).
destruct(PopState x Gx)as(cell & dir & floor & packet & stop & Len & Fit & LimitStop & Out & Arr & Low & State).
refine(Yvi bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(Ykwv input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M(Qau.Yad guestAst _ s0 D)U P Sys(Yn _ _ _ _ _ _ SysIter LocalSite)Time
Nest(Yhz(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(Yk0(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))
(proj1(YpZ x en(Credit x Trace On ltac:(lia))eq_refl))
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint0)
SP Nib(YjS input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path)PL Before After Out Arr Low KeyGap Kpl Fetch Call
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State)
(StableKey _ _(Ycf head x Trace))
AddressBound ltac:(lia)LimitStop
(YmY bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss)
(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old)). }
split.
{ intro Kind;apply Bad.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(PopState x Gx)as(cell & dir & floor & packet & stop & _ & _ & _ & Out & Arr & Low & State).
refine(Yvi bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(Ykwo input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M(Qau.Yad guestAst _ s0 D)U P Sys(Yn _ _ _ _ _ _ SysIter LocalSite)Time
Nest(Yhz(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(Yk0(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))
(proj1(YpZ x en(Credit x Trace On ltac:(lia))eq_refl))
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint0)
SP Nib(ex_intro _ driver Path)PL Before After ltac:(lia)Arr ltac:(lia)KeyGap Kpl Fetch Call
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State)
(StableKey _ _(Ycf head x Trace))
(YmY bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old)
(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)). }
split.
{ intro Kind;apply Bad.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(SameRec:rec0=rec).
{ rewrite Cur in R';now injection R'. }
subst rec0.
refine(Yvi bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
refine(YkvE input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb root stack ev rec tail l aa ak
D Sys(Yn _ _ _ _ _ _ SysIter LocalSite)U P Time Sponge _ Before After
(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)
Nest(Yhz(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(Yk0(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))
Lo(proj2(Yjw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl(conj(proj1 Live)Ix)))
(proj2(Yix(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl(conj(proj1 Live)Linked)))
Fetch Call(YmY bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old)).
apply(Yhg(dec_clock x)en tx TxOrder);intros;reflexivity. }
split.
2:{ intro Op.
enough(Yf2E(dec_clock x) (Ybj(Ya2(dec_clock x))pc)y(w2n b))as Paid.
{ exact(YjwE(dec_clock x) (Ybj(Ya2(dec_clock x))pc)y(w2n b)
(proj1(proj2 ReadyAtLoss))(proj1 ReadyAtLoss)Paid). }
pose proof(YiUc(Ybj(Ya2(dec_clock x))pc)u y(w2n b)j' ev Fail Op Mx Fetch Call W' Last Reject Catch)as Dispatch.
destruct Dispatch as(h & t & r & Local & Entry & Run & Out & Cases).
exists ev,h,t,r;refine(conj Ev(conj Local(conj Entry(conj Run(conj _ _))))).
- destruct Out as[Val|(ex & z & E & Z & Lz & V)];[now left|right;exists ex,z,u;auto].
- assert(K:Yaz(w2n b)=guestFn_op_call \/Yaz(w2n b)=guestFn_op_callcode)
by(destruct Op as[->| ->];[now left|now right]).
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
h(Yaz(w2n b))ev lower kb D Sys(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ SysIter LocalSite)Local)
U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(YaJY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h(w2n b)ev Op Entry Arena(ex_intro _ aa(ex_intro _ ak Linked)) (path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Local))Before After Safe)as Reduce.
pose proof(YaI4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(w2n b)ev lower D Sys
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ SysIter LocalSite)Local)
U P Time Sponge Order Op(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Local))
Entry Arena(ex_intro _ aa(ex_intro _ ak Linked))Ix)as Accounts.
pose proof(YaJX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz(w2n b))ev lower kb D Sys
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ SysIter LocalSite)Local)
U P Time Sponge Order Before After LayoutTick)as Get.
pose proof(YaIG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz(w2n b))ev lower kb D Sys
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ SysIter LocalSite)Local)
U P Time Sponge Order Before After LayoutTick)as NoAlive.
assert(Mh:mapped h)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Local)).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal globals Entry:globals h=globals(dec_clock x));exact Ev).
pose proof(YaQK(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h(w2n b)ev D Sys
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ SysIter LocalSite)Local)
U P Time Sponge Order Before After LayoutTick Op Mh Eh Entry Arena(ex_intro _ aa(ex_intro _ ak Linked)))as Sender.
pose proof(YiUi(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h)as Prefix.
assert(F:forall pre r0,evaluate(before_mark YbU(Yh(Yaz(w2n b))),h)=(r0,pre) ->
YaU r0 ->Fail pre ->
YevS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz(w2n b))ev /\
(YfO(dec_clock x)tx ->
Ycu1(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz(w2n b))ev /\
~Ycx bs tx msg fence first(dec_clock x)ev)).
{ intros pre r0 Exec Flow Lost;split.
2:{ intros Links;enough(Ycu1(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz(w2n b))ev)as KeyFailure
by(split;[exact KeyFailure|intro Key;exact(NoAlive(Sender(conj Ix(conj TxOrder Links))Key KeyFailure))]).
apply Get;apply Accounts;apply Reduce.
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r0 ev root stack rec tail l kb K(Yn _ _ _ _ _ _ Site Local)Entry Exec Flow
Before After M Buf Arena Mx Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Safe
(conj Ix(conj TxOrder Links))_).
intros(_ & _ & GoodPre);exact(Lost GoodPre). }
exact(Prefix pre _ r0 ev root stack rec tail l kb K(Yn _ _ _ _ _ _ Site Local)Entry Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Lost). }
destruct Cases as[(ex & Early & Err)|(target & pre & m & last & Cut & Exec & Data & Pm & Rm & Bind & Exit & Suffix)].
+ left;exact(F t _ Early eq_refl Err).
+ destruct Suffix as[Err|BadTail];[left;exact(F pre _ Exec Logic.I Err)|].
destruct(classic(Fail pre))as[Lost|Ok];[left;exact(F pre _ Exec Logic.I Lost)|right].
unfold Fail in Ok;apply NNPP in Ok.
enough(YcRI(Yaz(w2n b))h t r ev)as Tr.
{ split;[exact Tr|exists pre;refine(conj Exec(conj Ok _))].
pose proof(Yj3O(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start kb _ h pre t r ev LayoutTick Exec Ok Tr)as Missing.
pose proof(YkvP(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k lower _ u kb _ h pre t r ev D U P Site Call ltac:(lia)Local K Mh Fr Eh LayoutTick Exec Ok Tr)as LostRows.
destruct(YjR(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K0 & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K0(conj Unt(conj Lev _)));split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(proj1(proj1 Ok rec _ Fr Gap Cls Hand Cell))as Pass.
split;[exact Missing|intros Links Key];apply NoAlive;apply(Sender(conj Ix(conj TxOrder Links))Key);apply Get;apply Accounts;apply Reduce.
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb K(Yn _ _ _ _ _ _ Site Local)Entry Exec Logic.I
Before After M Buf Arena Mx Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Safe _ _).
- exact(conj Ix(conj TxOrder Links)).
- intros(((Look & _) & Ord & Lk) & Saved & _);apply LostRows.
exact(conj Look(conj Ord(conj Lk
(YXZ(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr Entry(conj Ix(conj TxOrder Links))Key Saved Pass)))). }
refine(YiUl input ctxt s0 k lower _ u _ h t r ev D U P Site Call ltac:(lia)K Mh Eh Local _ _).
* destruct Out as[(val & Vr & EndFrame)|(ex & z & Err & _)];[left|right;now exists ex].
exists val;exact(conj Vr(Ybh1 y t(f_equal(@Yx _)EndFrame)Shape)).
* exists target,pre,m,last;exact(conj Cut(conj Exec(conj Data(conj Pm(conj Rm(conj Bind(conj Exit(or_intror BadTail)))))))). }
enough(~(w2n b=244 \/w2n b=250))by tauto;intro Kind.
enough(YdOv start(Ybj(Ya2(dec_clock x))pc)y(w2n b)
(fun pre ev=>~YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo))as Loss.
{
apply(YaWU input ctxt s0 k sys(dec_clock x) (Ybj(Ya2(dec_clock x))pc) (w2n b)lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys
(Yn _ _ _ _ _ _ SysIter LocalSite)U P Time Sponge Order Arena Joint0).
apply(YaYW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
(Ybj(Ya2(dec_clock x))pc) (w2n b)lower kb D Sys
(Yn _ _ _ _ _ _ SysIter LocalSite)U P Time Sponge KeyGap After Order LayoutTick).
apply(YaYX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start(Ybj(Ya2(dec_clock x))pc) (w2n b)Mx Before After).
exact(Ykm9(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start(Ybj(Ya2(dec_clock x))pc)y(w2n b)ev root stack rec tail l kb
Before After M Buf Arena Mx eq_refl Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Loss). }
refine(Yknw input ctxt s0 k(Ybj(Ya2(dec_clock x))pc)u y(w2n b)j' ev rec lower(fun pre e=>~YBW(dec_clock x)pre e bs pl rows n bo arr tx log buf address msg fence first lo)D U P ltac:(lia)
Ev Fr Gap(ex_intro _ top(conj Top TR))Kind Site Mx Fetch Call W' Last Shape Reject Catch).
Qed.
End LogCases.
End Qcjp.

Module QaKh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbaZ Qqx Qcjp QatA Q1H Qpx QdA Qas Qa1 Qbj Qc6 Qpb QbE Qa5 QQ Qbp Qab QN.
Import Q4v.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YzF(start x:S):Prop:=
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x /\
YbL start x /\
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x).

Definition YfC8(start head:S)cut(C G:S->Prop):Prop:=
exists x y,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\YGE y /\Good(dec_clock x) /\~Good y /\
YzF start x /\YzF start y /\Yek bs tx msg fence first x /\YcLg(dec_clock x)y.

Lemma YfDM start head cut lower C G:
mapped head ->lower<cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
YfDP bs pl rows n bo arr tx log buf address msg fence first lo head cut C G ->
YfC8 start head cut C G.
Proof.
intros M Bound Prior(x & y & j & Trace & On & Iter & Next & End & Cx & Gx & Cy & Gy & Shape & Old & Bad & Work & Clean & Ready).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_mapped _ _ _ _ M(Ycf head x Trace))as Mx.
exists x,y;do 12(split;[assumption|]).
split;[exact(Prior x Trace On ltac:(lia))|].
split;[exact(Prior y(QbE.prefix_next head x y Trace On Iter)Next ltac:(lia))|].
split;[exact Ready|].
exact(continuing_cleanup(dec_clock x)y j Mx Iter Next Clean).
Qed.
End LogCases.
End QaKh.

Module Qbnw.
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
Import QcH Qa05 Qbpy Qpa QY QZ Qap Qf7 QaE QOg Qac QeX QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YH6(x:S)parent msg:Prop:=
Y8s x parent msg \/
exists l,Yj x parent 88=panSem.Word l /\Yj x l 16=panSem.Word(n2w 1).

Lemma YhI9(x en u:S)parent previous msg:
YjD x en ->Yl u=Yl(Ye2 en parent previous) ->
(exists ws item,YaA x ws item /\YaA en ws item) ->
YD u parent ->YG parent ->Ycp u parent previous ->
(Y8s u parent msg \/ ~YaPc u) ->
YH6 x parent msg.
Proof.
intros(Keep & _)Frame(ws & item & Old & New)Active(Floor & Roof & _)
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)Bad.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,scratchStart<=w2n p ->w2n p+i<=w2n parent+280 ->Yj u p i=Yj x p i).
{ intros p i H Bound;unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory u=memory en).
apply Keep;change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slot:Yj x parent 88=panSem.Word l)by(rewrite <-High by lia;exact L).
destruct Bad as[(w & q & b & len & c & j & Live & Alloc & Rest)|Tiny].
- left;pose proof(Yfcr en en u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
+ left;refine(YAS x u parent tab b len(eq_trans(eq_sym(High parent 136 ltac:(lia)ltac:(lia)))Tab)_ _ T).
* apply(High parent 136);lia.
* intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+ rewrite L in P;injection P as <-.
right;exists l,z;rewrite <-High by lia;rewrite <-High by lia;rewrite <-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite <-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold YD in Active,Ev;rewrite Active in Ev;injection Ev as <-.
rewrite L in P;injection P as <-;exact Wide.
Qed.
End Qbnw.

Module QaRc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QTz Qaf6 Qa4l QcHk Quw Qkv Quj Qcj Qac Qcc Qbh QY Qji Qlg Qcy QbE Qa1 Qa5 Qbj QaE.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qave Qbnw.

Definition Yw0(x:S)msg:Prop:=
forall rec parent,YwV x rec parent ->~YH6 x parent msg.

Lemma Ylrv head n msg:Yys 1 head=Some n ->
Yw0(YcY head)msg.
Proof.
intros Meter rec p(ev & top & tail & (A & B & Ch) & Edge).
destruct(YaRO head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(Ylb _ e r _ Ch _(spill_root(YcY head)e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.


 
Definition YlrF head msg(cut:N) (Valid:S->Prop):Prop:=
exists a b r p,QbE.driver_prefix head a /\Yal Yap a=true /\
evaluate(YU,dec_clock a)=(None,b) /\Yal Yap b=true /\
cut<clock b /\Valid a /\Valid b /\Yw0 a msg /\YwV b r p /\YH6 b p msg.

Lemma Ylrn head msg cut(Valid:S->Prop)n:
Yys 1 head=Some n ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Valid x) ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
~Yw0 x msg ->YlrF head msg cut Valid.
Proof.
intros Meter Prior x Trace;induction Trace as[|a b P IH On Iter];intros Next After Bad.
- exfalso;exact(Bad(Ylrv head n msg Meter)).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
destruct(classic(Yw0 a msg))as[Clear|Lost].
+ assert(Fail:exists r p,YwV b r p /\YH6 b p msg).
{ apply NNPP;intro None;apply Bad;intros r p Edge Loss;apply None;exists r,p;auto. }
destruct Fail as(r & p & Edge & Loss).
exists a,b,r,p;refine(conj P(conj On(conj Iter(conj Next(conj After(conj _(conj _(conj Clear(conj Edge Loss))))))))).
* exact(Prior a P On ltac:(lia)).
* exact(Prior b(QbE.prefix_next head a b P On Iter)Next After).
+ exact(IH On ltac:(lia)Lost).
Qed.
End QaRc.

Module QaQy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma QhC Quj QeD Qb9 Qave Qa5w QTz QaIQ Qcj QY QZ Qf7 Qcc QaL QbS Qkv Qac QbA Qbh Qvk QnQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcH Qf3 Qbpy QaZ5 QGm Q8L QoU QeX QaR Qar Qad.
Import QbKm Qbgl QaRc Qbnw Qax2.

Theorem Yfci(s t:S)ev top tail root stack r p bs pl tx msg fence first hp ws item next:
YaK s ev top tail ->nested_frames root stack((ev,top)::tail) ->YxP s tail ->
List.In(r,p)(saved_pairs top tail) ->YoX s t ev ->
Ycn s bs tx msg fence first((ev,top)::tail) ->
YSq bs tx msg fence first s ->Yw0 s msg ->
Yo s hp ->YaA s ws item ->YjX pl bs msg item ->
cache_carry hp item next ->YaA t ws next ->
~YH6 t p msg.
Proof.
intros Cs N Full Edge Hi C Old Clear Ptr Live Loc Carry New.
assert(Park:YwV s r p)by(exists ev,top,tail;auto).
destruct(Old r p Park)as((_ & _ & Log) & _).
destruct(Yatz root stack ev top tail r p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof(Full p prev I)as Pk.
assert(Single:Ycn s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns & T & R);exists owns;split;[exact T|].
intros q v[Eq|[]];injection Eq as <- <-;apply R with(r:=prev);now right. }
intros[Bad|(l & L & Tiny)].
- refine(YbDs s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc _
Carry New(YZX s t ev p prev Hi Fr Gap Pk)Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & D & E & F) & (v & data & count & max & V & _ & _ & Room & _) & Lower & Above & _).
specialize(Above v V).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H End;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as <-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.

Import QTj QaE.

Definition cache_step(s t:S)pl bs msg:Prop:=
exists hp ws item next,Yo s hp /\YaA s ws item /\YjX pl bs msg item /\
cache_carry hp item next /\YaA t ws next.

Definition YVg(s t:S)pl bs msg r p:Prop:=
~YwV s r p \/
(exists ev,YD s ev /\~YoX s t ev) \/ ~cache_step s t pl bs msg.

Theorem YfY5(start s t:S)r p bs pl tx msg fence first:
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yw0 s msg ->YH6 t p msg ->YVg s t pl bs msg r p.
Proof.
intros(((e & top & stack0 & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain)Read Clear Loss.
destruct(classic(YwV s r p))as[(ev & rec & tail & Cs & Edge)|No];[right|now left].
destruct(classic(YoX s t e))as[Hi|Bad];[right|left;exists e;auto].
intros(hp & ws & item & next & Ptr & Live & Loc & Carry & New).
pose proof Cs as(A & B & Ch);unfold YD in Act;rewrite Act in A;injection A as <-.
rewrite Cur in B;injection B as <-.
pose proof(Ylb s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(Full e top tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
exact(Yfci s t e top tail root stack r p bs pl tx msg fence first hp ws item next Cs N Tf Edge Hi
(Chain e top tail Cs)Read Clear Ptr Live Loc Carry New Loss).
Qed.
End QaQy.

Module Qdwo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qh9 Qd6 Qbe Qkh Qa1V QDj Qa9B Qxu QPb QaVh QCE Qaqw QaWZ QcHN Qbww QaGx Qa9C QaWQ Qas QY QT QX0 Qa2 Qy3 Qp7 QZ Qap QFC Qij QaD QaV QhE Qnf QQ Qa6 QEi QeV Qv3 Qab Qbn Qd7 Qh7 QJ Qag Qis Qci3 QaS5 Qaa QmP QaR QN Qaq QtW Qa3 QG QBl Qk5 Qaz Qby Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YlDR {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab) ->
scratchStart<=w2n rec ->Yel ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Ykc h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\YeG h x bs tx msg fence first /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(YpL h x y _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
apply(Yiz x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yx7 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:YeG h h bs tx msg fence first)by(intros owns Rt;exists owns;auto).
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(YpL h x z _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(YsX x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YBk _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(YpL h x z _ _ _ _ _ PairX _).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
intros extra Rt.
set(owns:=fun b len=>extra b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ x bs tx msg fence first owns)by exact(Yp6 x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(Yc5R x z bs tx msg fence first top top owns kb 32 RO Ptr _ A
(conj(N.le_refl _)Lim) (or_intror Kgap)ltac:(lia)_ _ _ D B Words).
* unfold Yo;now rewrite G.
* exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold Ybp;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
* now rewrite G.
* now rewrite G.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YMg x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current
(YIs x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YMg x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current
(YIs x z ev rec Fr Gap(YaeK x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YbAo start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YbaE bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ refine(YpL h x z _ _ _ _ _ PairX _).
refine(YpL x en z _ _ _ _ _ _ _).
{ intros owns Rt;exists owns;split;[exact(YUd x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(YhjO start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk)So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qdwo.

Module QbwX.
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
Import Qkh Qaa3 Qig QcH QJf Q3j QjB QDj Qh0 QvN QaGY QCE Qvg Qctn Qa9C Qdwo Qas QY QT Qah QU QR6 QeO Qel QQH QFB QaDp QaBA Qy3 QEK Qp7 QaK Qap Qawa QuH QaD QacC QaV QhE QQ Qbp Qv3 Qab Qai QaH Qcf Qaf Qc1 QJ Qac Qag Qni QiU Qaa Q6C QN QEZ QdO QG Qay QaO QhH Qad Qeu.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Theorem Yd22 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Yel ev rec addr ->Yen ev rec addr ->cellP s ev rec addr(memory s addr) ->
(exists w q,YaA s w q /\YaA t w q) /\
YeG s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows)Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=Yb7 t ws bs /\YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ destruct Result as(_ & Qt & _);exact(proj1(proj2(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(Y6d Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yddu start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry & Py & Saved & St).
split;[exact Ry|split;[|exact St]].
destruct(YffO start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia)ltac:(lia)Sep(conj(YnS s h ws bs Eq Placed) (YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Py0 & Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(YgX y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(Yxj ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op Yz4)by(unfold op;cbn;auto 9).
set(en:=YaY s(n2w op)).
pose proof(Yis _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Ykc s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YlDR start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
refine(YpL s h y _ _ _ _ _(Yt6 s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ykc s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main sys en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main sys en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaQ YI Yz s)as(kk & W).

destruct(YgY s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z & j & WorkDispatch & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(Yt6 s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(Yt6 s u t _ _ _ _ _ End _).
refine(YpL s z u _ _ _ _ _ Reg _).
destruct(YsT entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(YsX z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QbwX.

Module QcIf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Lemma Ycak(x t:S)j pl bs msg(R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
~cache_step x t pl bs msg ->
Yqy s t j R ->
(forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YU s Yz en ->
R en op ->test(w2n op) ->eval en Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,en)=(None,u) ->cache_step en u pl bs msg) ->
Yqy s t j(fun en op=>R en op /\~test(w2n op)).
Proof.
intros s Bad[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)]Step;[now left|right].
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;change(cache_step x(Yl t)pl bs msg);rewrite End.
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call).
Qed.

Theorem Yk0o input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\YdU s)) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
cache_step s t pl bs msg.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows)Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(Both:QeJ.xinv ev rec tail l t /\YdV s t ev rec /\YaA t ws item).
{ destruct Kind as[Kind|(-> & Copy)].
- destruct(YbBD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(YdiM input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work(conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))).
- destruct(YbGv input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(YduD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work(conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))). }
destruct Both as(Xt & Obs & Late).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem Yk0r input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yln x ->~cache_step x t pl bs msg ->
Yqy s t j YarW ->Yqy s t j YaZK.
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Fuel Bad Pending.
assert(Step:forall en u op,Yl en=Yl s ->clock en<=clock s ->
reached YU s Yz en ->
((op=49 \/op=63 \/op=59) \/op=60) ->eval en Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,en)=(None,u) ->cache_step en u pl bs msg).
{ intros en u op Eq Clock Site Kind Fetch Call.
assert(Cut:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yk0o input ctxt s0 k sys en u op lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D _ Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After Key
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Cut Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call).
destruct Kind as[K|K];[now left|right;exact(conj K(proj1(YpZ x en Fuel Eq)))]. }
refine(Ycak x t j pl bs msg YcAf(fun v=>v=60)Bad _ _).
- refine(Ycak x t j pl bs msg YarW(fun v=>v=49 \/v=63 \/v=59)Bad Pending _).
intros en u op Eq Clock Site _ Kind;exact(Step en u(w2n op)Eq Clock Site(or_introl Kind)).
- intros en u op Eq Clock Site _ Kind;exact(Step en u(w2n op)Eq Clock Site(or_intror Kind)).
Qed.

Theorem Yk2O input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock sys ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
cache_step s t pl bs msg.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
Ydo s t ev rec /\YeG s t bs tx msg fence first /\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(Yzf ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YQ5 ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ycae input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(YIO s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(O:YdW s ev(ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(YDs s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w /\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(Yd22 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _
D M Base Root Site Cut U P After Fr Gap Lo(proj1 Live)Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)as((ws & item & Old & Late) & _).
destruct Layout as(w & z & _ & _ & _ & _ & Loc & (Cache & _) & _).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem Yk0B input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yln x ->~cache_step x t pl bs msg ->
Yqy s t j YaZK ->Yqy s t j YaZO.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Bad Pending.
refine(Ycak x t j pl bs msg YaZK(fun v=>v=93)Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yk2O input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(proj1(YpZ x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call).
- change(YbT(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.

Theorem Yk2v input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT s tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold YD in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YQ5 ev rec a \/Yel ev rec a) ->Yen ev rec a ->
cellP s ev rec a(memory s a) ->
Yfe s t tx msg /\Ydo s t ev rec /\YeG s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(Ycaw input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(Ycaa input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Yc5Q input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_ & ((Xt & _) & Obs) & _).
pose proof(proj1(YdPI input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.

Theorem Yk0y input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT x tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yek bs tx msg fence first x ->~cache_step x t pl bs msg ->
Yqy s t j YaZO ->Yqy s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Bad Pending.
refine(Ycak x t j pl bs msg YaZO(fun v=>v=71)Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yk2v input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor _ Before After
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY bs tx msg fence first x en Eq Read)).
change(YbT(Yl en)tx);rewrite Eq;exact Fields.
Qed.

Theorem Yk1e input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yq4 msg tx s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log builder msg fence first t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YcxE input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as(Pres & Et & Ct & Keep).
destruct(YdPy input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as((Msg & Mark) & _ & Slot & High).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold YD in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
pose proof(YcOk s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call)as Step.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w & row & _ & _ & _ & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj(proj1 Original)(conj Position(conj _(proj1 PostCache))))).
intros F Away _;exact Away.
Qed.

Theorem Yk0t input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yek bs tx msg fence first s ->Yq4 msg tx s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
~cache_step x t pl bs msg ->
Yqy s t j saved_log_left ->Yqy s t j Yb93.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;change(cache_step x(Yl t)pl bs msg);rewrite End.
refine(Yk1e input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After
(Y56 msg tx s en eq_refl Orders)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(YiR start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
Fetch Call(YmY bs tx msg fence first s en eq_refl Ready)).
Qed.
End QcIf.

Module Qdwp.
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
Import QaKh QaIM QblD Qb99 Q1H Qpa QY QiR QcW QZ Qak Qcc QaE Qac QN QoJ Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yh23(start x ep:S)bs pl rows n bo arr tx log buf address msg fence first lo:
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yfj(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ->
eval ep Yky=Some(ValWord(n2w 0)) ->YjD x ep ->
exists child rec parent prev kind message rest,
YaK x child rec((parent,prev)::rest) /\Yiq x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec) /\
Yj ep rec 16=panSem.Word kind /\
Ycqc x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((_ & _ & Sep) & (child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf) & _)Good Test Protection.
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold YD in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Cs:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->Yj ep rec i=Yj x rec i).
{ intros i L;unfold Yj;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia. }
assert(Nz:Yj x rec 16<>panSem.Word(n2w 0)).
{ unfold Yky in Test;cbn[eval]in Test.
destruct(eval ep(Ya7(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(Ym5 _ _ _ _(Ydy ep _ rec 16 Cs)L)as E.
change(Yj ep rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(Yc1j x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).

pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)x eq_refl Good)as((_ & Active) & _).
assert(Chain:YaK x child rec((parent,prev)::rest))by exact(conj Act(conj Cur Ch)).
exists child,rec,parent,prev,kind,message,rest.
refine(conj Chain(conj Link(conj Nk(conj Gap(conj Cs(conj _ _)))))).
- rewrite R by lia;exact(proj1(proj2(proj2 Link))).
- exact(YgdT x bs pl rows n bo arr tx log buf address msg fence first lo child parent
(Active child Act)(Sep child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
End Qdwp.

Module QbYn.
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
Import QaKh Qdwp Qr2 QaIM Qb99 Q1H Qtj Qb9 Qpa Qvg Q8y Qbdt QY QiR Qoc QcW Qcc QaD QQ Qac QN.
Import QcH Qag.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem Ybpb(x mid ep en:S):
mapped x ->G x ->Layout x ->
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yfj(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Yl mid=Yl(dec_clock x) ->evaluate(epilogue_call,mid)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
mapped en /\G en /\Layout en /\YjD x en /\Yb1 x en bs tx msg fence first /\
(exists ws item,YaA x ws item /\YaA en ws item) /\
exists child rec parent prev kind message rest,
YaK x child rec((parent,prev)::rest) /\Yiq x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
Yj en rec 16=panSem.Word kind /\
Ycqc x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros M Gx Cx Boundary Good Fit Before After Low Addr X Epi Test Same.
change(Yl mid=Yl x)in X.
assert(Mid:mapped mid)by(change(mapped(Yl mid));rewrite X;exact M).
assert(L:YgG bs pl rows n bo arr tx log buf address msg fence first lo x).
{ destruct(Yvi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)x eq_refl Good)as((_ & Active) & _).
destruct Boundary as(_ & (ev & rec & _ & _ & _ & ((Ev & _) & _) & _) & _).
destruct(Active ev Ev)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
(Yxi bs pl rows n bo arr tx log buf address msg fence first lo x mid X L)
Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(YfaW start mid ep bs pl rows n bo arr tx log buf address msg fence first lo kb
Mid Low Before After Addr Epi High Pass Pres
(YiR start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After X Cx))as(Ce & ws & item & Old & New & Loc).
pose proof(Yn3 x mid ep(Ymc x mid X)High)as H.
split;[change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)|].
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)|].
split;[exact(YiR start ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Same Ce)|].
split;[exact(Yn3 x ep en H(Ymc ep en Same))|].
split;[exact(YeA x ep en bs tx msg fence first
(YeA x mid ep bs tx msg fence first(Ya1 x mid bs tx msg fence first X)Pres)
(Ya1 ep en bs tx msg fence first Same))|].
split.
{ exists ws,item;split.
- change(YaA(Yl x)ws item);rewrite <-X;exact Old.
- change(YaA(Yl en)ws item);rewrite Same;exact New. }
destruct(Yh23 start x ep bs pl rows n bo arr tx log buf address msg fence first lo Boundary Good Test H)
as(c & r & p & prev & kind & m & rest & Chain & Link & Nk & Ahead & Cur & Tag & Rows).
exists c,r,p,prev,kind,m,rest;refine(conj Chain(conj Link(conj Nk(conj Ahead(conj _(conj _ Rows)))))).
- now rewrite(f_equal(@globals 64 _)Same:globals en=globals ep).
- change(Yj(Yl en)r 16=panSem.Word kind);rewrite Same;exact Tag.
Qed.
End Cleanup.
End QbYn.

Module QcaW.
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
Import QaKh QaIM Q1H Qtj Qpa Qvg QY QU Qfq Qcz Qow QcW QZ Qcc QaE QQ QalU QOg QbS QJ Qac QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Lemma YeTS x en child rec tail parent prev kind message:
Boundary x ->YjD x en ->
YaK x child rec tail ->Yiq x rec parent prev kind message ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) /\
Yiq en rec parent prev kind message.
Proof.
intros(_ & (ev & r & fs & root & stack & Live & Nest & _) & _) (High & Keys & _) (Ev & Cur & _) (A & B & C & D).
pose proof(proj1 Live)as(Act & Rc & _);unfold YD in Act.
rewrite Ev in Act;injection Act as <-;rewrite Cur in Rc;injection Rc as <-.
destruct(YaJ _ _ _ Nest)as(((_ & Roof & _) & Gap & _) & _).
pose proof(Ycz x child rec Live)as Low.
change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=96 ->Yj en rec i=Yj x rec i).
{ intros i I;apply High;change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[rewrite Keys by(cbn;tauto);exact Ev|].
unfold Yiq;rewrite High by exact Low;rewrite !Copy by lia;auto.
Qed.



End Cleanup.
End QcaW.

Module Qcjq.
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
Import QalQ QasL Qr2 Qazo Qpx Qtj QaXU Q4v Qb9 Qpa Qbwn QdA QY QiR Qoc QaD Qpb QQ Qac QaR QN.
Import QcaW Qbro QatP QaA Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem Ydng(pre x ep en:S):
mapped x ->G x ->G en ->YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Yl x=Yl pre ->clock x<=clock pre ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
YbL start pre ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->
Yek bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
Yl en=Yl ep ->
(Y7i bs pl rows n bo arr tx log buf msg fence first en /\
forall rec parent,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) \/
exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yj en ptr 16=panSem.Word(n2w 2).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(Yn3 x ep en High(Ymc ep en Same))as Hentry.
destruct(YmY bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(Ytk start pre x X Cut Buffer)as Bank.
destruct(YyZ start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:YdUC bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)).
{ split;[exact(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))as((L & O & R) & _).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(YyU x ep en bs tx msg Replay(Yx8 ep en bs tx msg Same))as Ext.
pose proof(Ypw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(YeA x ep en bs tx msg fence first Pres(Ya1 ep en bs tx msg fence first Same))as Reservations.
pose proof(YbAz x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Ybh4 bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(YbHx x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct(YeP5 bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen)))ReservedWords(Yaba x ep en log Same Pass)Seed
(Ye4j bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Saved))
as[(Entry & Back)|(ptr & Cur & Tag)];[|right;exists ptr;auto].
left;split;[exact Entry|].
intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child & prev & rest & Chain) & Preserved).
assert(Reg:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(Yc0X x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)
M ltac:(lia)Addr Low Reg Before After Epi Same(Yaba x ep en log Same Pass)Preserved
(All child rec _ Chain parent prev(or_introl eq_refl))).

Qed.
End Entry.
End Qcjq.

Module QcaX.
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
Import QalQ QasL Qr2 Qazo Qpx Qbro Qtj QaXU Qada Q4v Qb9 Qpa Qbwn QdA Qas QiR Qoc QaD Qpb QQ Qac QaR QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem YcLo(pre x ep en:S):
mapped x ->G x ->G en ->YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Yl x=Yl pre ->clock x<=clock pre ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
YbL start pre ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->
Yek bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
Yl en=Yl ep ->
YBl bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(Yn3 x ep en High(Ymc ep en Same))as Hentry.
destruct(YmY bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(Ytk start pre x X Cut Buffer)as Bank.
destruct(YyZ start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:YdLd bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link.
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))as((L & O & R) & _).
refine(conj L(conj O(conj R _)));intros b len Seg;left.
exact(packet_journal x parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)
msg fence first(w2n packet+96)b len(All child rec _ Chain parent prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(YyU x ep en bs tx msg Replay(Yx8 ep en bs tx msg Same))as Ext.
pose proof(Ypw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(YeA x ep en bs tx msg fence first Pres(Ya1 ep en bs tx msg fence first Same))as Reservations.
pose proof(YbAz x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Ybh4 bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(YbHx x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
exact(YeP7 bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen)))ReservedWords(Yaba x ep en log Same Pass)Seed Saved).
Qed.
End Entry.
End QcaX.

Module Qc08.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qcas Q8i Qas QY Qyl QT7 Q6d QBk QuS Qap QahF Qm4 Qbr QQd QQ QUq QwA QgR Qqk QR5 Qamb QN QBl Qad QRe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Lemma YkMQ(s t:S)ev rec:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(h & o & f & w & L).
pose proof(proj1 L)as Layout;pose proof Layout as(H & _ & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
intros a Early.
assert(Bound:w2n a+8<=w2n hp)by lia.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Ypy;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.

Theorem Ye0W(s t:S)p ev rec r:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
pose proof(YdGL s t p ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q M Fr Ix Zero Run Flow)as High.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as((Et & Ct & _) & Keys & Keep).
intros a Early;rewrite(Keep a).
- exact(YkMQ s u ev rec M Fr Ix Zero SetData a Early).
- destruct(proj1(proj1(proj2 Iu)))as(h & o & f & w & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;lia.
Qed.
End Result.
End Qc08.

Module Qdwq.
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
Import QlV QcH QJf QjB QgW Qcj QFK QT QU QsA Qap QQ Qqk Qbf9 QaH QN Qaq Qay.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Lemma YkTa {F}(s t:state 64 F)child bound account storage ws item kb bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yht,s)=(None,t) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall b len a,YnD ws item b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call C b len a Seg Within.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(Entry:YbB en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(YcD s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(Yh5 s en bound child account storage eq_refl Access)as Ra.
pose(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YDR en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaQ YI(Yh guestFn_rollback_child_access)en)as(k & Debit).
destruct(YagV en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)
as(_ & Own & Keep & _).
exact(Keep b len a(or_intror Seg)Within).
Qed.
End Qdwq.

Module Qbnx.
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
Import Qku QaKh Qtj Qpa Q8i QadU QabO Q9E Qas Qcj QY Qyl QWy QU QBk QuS Qm5 QZ Qap Qf7 Qcc QaE QbQ Qm4 Qpb QQ QwA Qqk QaH QTV QeX QN Qay Q8r QKb QuE QV2 QRe Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YaLo(start x en u:S)child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo:
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,prev)::rest) ->YjD x en ->
memory u=memory en ->YG parent ->YkO u parent prev.
Proof.
intros Bx Chain H Mem Fr.
pose proof(Ybcz start x child rec parent prev rest(proj1(proj1(proj1(proj1 Bx))))Chain)as Bk.
destruct(proj1(Ya99 x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
apply(Yyu x u parent prev).
- intros i J;unfold Yj;rewrite Mem;apply(proj1 H).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- split;[exact Room|].
intros b c H1 H2;rewrite B in H1;rewrite K in H2;injection H1 as <-;injection H2 as <-;exact Side.
Qed.

Theorem Ya4a(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->YkO u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
exists a c,evaluate(Yht,u)=(None,a) /\evaluate(Ynh,a)=(None,c) /\
evaluate(Yy8,c)=(r,t) /\mapped c /\YkO c parent previous /\
Yd0 c parent previous bs pl rows n bo arr tx log builder msg fence first /\
Yj c parent 216=Word(n2w 0).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow.
assert(Valid:YxA u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ya39 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Ya1K a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YP _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YKC a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
assert(Word:forall q,scratchStart<=w2n q ->YzZ parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YKC a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
exists a,c;exact(conj Roll(conj Account(conj End(conj Mc(conj Bc(conj Ic FC)))))).
Qed.

Theorem YbOv(head u v:state 64 HostMemory.HostMemory)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YkO u parent previous ->Yj u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(YkE,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists c,evaluate(Yc0,u)=(None,c) /\evaluate(YtA,c)=(o,v) /\
mapped c /\YkO c parent previous /\
Yd0 c parent previous bs pl rows n bo arr tx log builder msg fence first /\
Yj c parent 216=Word(n2w 0).
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
unfold YkE in Arm.
destruct(YoZ Yc0 YtA _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yzi;cbn;tauto);exact Zero).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
exists c;exact(conj Succ(conj Tail(conj(YP _ _ _ _ Succ Mu)(conj Bc(conj Ic ZeroC))))).
Qed.
End Qbnx.

Module Qdwr.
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
Import QcH QaKh Qc08 Qdwq Qf3 Qtj QaXU Qpa Qbnx Qcub Qvg Qa5v Q9E Qbpz QbM Qas QgW Qcj QY QU QBk QuS QcW Qf7 Qcc QaE QbQ Qm4 QaD QQd QQ QKc QOg QwA QgR Qqk QTV Qac Qni QbA QeX QN Qaq QQ9 QdO Qet Qad Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YjGr(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) ->
(o=None ->Ywl v scratchStart(w2n previous)) /\
forall ws item,YaA s ws item ->
forall base len q,YnD ws item base len ->YA base len q ->w2n q+8<=w2n bs ->
memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Fence Pl Bo Frame Ch Which Arm Flow Layout Off Size.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
pose proof(YcCK start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
split.
{ intro E;subst o.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
exact(YdUK head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Act Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
intros ws item Cache base len q Region Within Bound.
destruct Which as[->| ->].
- destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
rewrite(Ye0W bs pl rows n bo arr tx log builder msg fence first c v Yy8 parent previous o
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
pose proof(YP _ _ _ _ Roll Mu)as Ma.
assert(Ac:YD a parent).
{ unfold YD;rewrite <-(Y5v a c None _(proj1 Ma)Account);exact(proj1(proj1 Ic)). }
rewrite(YKC a c parent None(proj1 Ma)Ac Account q).
2:{ intros i I;apply Ypy;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|].
destruct(proj1(proj1(proj1 Joint)))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max;lia. }
destruct Joint as(_ & (ev & rec0 & aa & ak & Fc & _ & _ & (Ev & _) & _ & (limit & Rows) & Links) & _).
unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:YeH u limit child aa ak).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u limit aa Mem Dom Byte Ra)(conj(Yhs s u limit ak Mem Dom Byte Rb)Sep)))))). }
destruct Lu as(w & row & _ & _ & _ & _ & _ & Prefix & _).
assert(Cu0:YaA u ws item).
{ destruct Cache as(h & H & Alg & Max & Floor0 & Ready).
exists h;split;[unfold Yo;rewrite Keys by(right;now left);exact H|].
refine(conj Alg(conj Max(conj Floor0 _))).
refine(Yh4 s u h h ws item Ready(N.le_refl _)_ Dom Byte _).
- rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros;rewrite Mem;reflexivity. }
destruct(live_cache_unique u ws item w row Cu0(proj1 Prefix))as(-> & ->).
rewrite <-Mem.
exact(YkTa u a child limit aa ak ws item kb bs pl rows n bo arr tx log builder msg fence first
Mu Ch Fc Ru(Ym7 s u child msg Mem Links)Roll Prefix base len q Region Within).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
rewrite(Ye0W bs pl rows n bo arr tx log builder msg fence first c v YtA parent previous o
(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
rewrite <-Mem.
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & L).
apply(Yaxx u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu hp old fresh warm
(conj(proj1 L)(proj2 Iu))Succ).
left;right;lia.
Qed.
End Return.
End Qdwr.

Module QcIg.
Import asm.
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

Import Qyl Qah QU Qce Qow QuS Qm5 QZ Qap QbV Qbw QaE QJ8 QQ QwA Qqk QJ QN QyE QQ9 QbU QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(base:S)(parent prev cell:word 64).
Context(Gap:w2n prev+104<=w2n parent)(Limit:w2n cell+8<=scratchStart).
Let Good:=fun s:S=>memory s cell=memory base cell.
Lemma YirW(s t:S):
YG parent ->mapped s ->(w2n parent)+32<dimword 64 ->Ywl s scratchStart(w2n prev) ->
evaluate(YrJ,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(Yao7 s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
unfold Good in *;rewrite K by(now left);exact Gi.
Qed.
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeod(s t:S)r:
mapped s ->YG parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(YiF,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
unfold Good in *;rewrite HK by lia;exact Gi.
Qed.
Lemma YirT root(start s t:S)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart(w2n prev))) ->
evaluate(YiG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->Ywl u scratchStart(w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yji u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YkE u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u(Some q)Pick Flow)).

- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(YirW u t Fr
(YP _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.

Theorem Yir3 root(start s t:S)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG parent ->YD s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart(w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YirT root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq YiG YiF,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Prefix M)as Mu.

assert(Ev:YD u parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yeod u t _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.

End Dispatch.
End QcIg.

Module QaIu.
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
Import extra.
Import HostMemory.
Import Qig QcH Qf3 Qvg QaQy QY Qah QZ Qa1 QQ QbW Qe0 QN Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Y5l(x y:S)ws tab:Prop:=
Yj y ws 32<>Yj x ws 32 \/
exists i,List.In i[0;8;32;40;48;80] /\Yj y tab i<>Yj x tab i.

Lemma YaGD(x y:S)ws item next:
YaA x ws item ->YaA y ws next ->
~Y5l x y ws(Yv item) ->item=next.
Proof.
intros(top & _ & _ & _ & _ & K & (_ & P) & _ & _ & B' & W' & S' & T')
(stop & _ & _ & _ & _ & Key & (_ & Slot) & _ & _ & B & W & St & T)No.
assert(Same:Yv next=Yv item).
{ assert(E:Yj y ws 32=Yj x ws 32)by(apply NNPP;intro N;apply No;now left).
rewrite P,Slot in E;now injection E. }
assert(Keep:forall i,List.In i[0;8;32;40;48;80] ->
YMC y(Yv item)i=YMC x(Yv item)i).
{ intros i I;unfold YMC;f_equal;apply NNPP;intro N;apply No;right;exists i;auto. }
pose proof(Yqh x top item
(conj B'(conj W'(conj S'(YJM _ _ _ _ _ _ T')))))as X.
pose proof(Yqh y stop next
(conj B(conj W(conj St(YJM _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;unfold YAQ in Y;repeat rewrite Keep in Y by(cbn;tauto).
exact(eq_trans(eq_sym X)Y).
Qed.

Definition Yaz3(x y:S)(pl bs:word 64):Prop:=
exists ws item,YaA x ws item /\w2n pl+64<=w2n ws /\
w2n ws+40<=w2n(Yv item) /\w2n(Yv item)+88<=w2n bs /\
Y5l x y ws(Yv item).

Lemma YgD5(start x y en z:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->evaluate(YU,dec_clock x)=(None,y) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(exists w q,YaA x w q /\YaA en w q) ->
(forall a,w2n a+8<=w2n bs ->memory y a=memory z a) ->
~cache_step x y pl bs msg ->Yaz3 en z pl bs.
Proof.
intros M Run(ws & item & _ & _ & PW & Placed & Loc & (Cache & _) & _)
(w & next & _ & _ & _ & _ & _ & (New & _) & _) (w0 & q & Before & Entry)Tail Fail.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(Yao _ _(proj1 ws_pointer_after_init) (YU,dec_clock x) (proj1 M)eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold Yj in At;rewrite Id in At;injection At as ->.
destruct(live_cache_unique x ws item w0 q Cache Before)as(-> & ->).
exists ws,item;refine(conj Entry(conj PW(conj Base(conj End _)))).
apply NNPP;intro No.
assert(Changed:Y5l en y ws(Yv item)).
{ apply NNPP;intro Same;apply Fail.
pose proof(YaGD en y ws item next Entry New Same)as E;subst next.
exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
apply No.
assert(Keep:forall b i,w2n b+i+8<=w2n bs ->Yj y b i=Yj z b i).
{ intros b i Bound;unfold Yj;apply Tail;rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
destruct Changed as[Slot|(i & I & Diff)].
- left;rewrite <-Keep by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite <-Keep by(cbn in I;lia);exact Diff.
Qed.
End QaIu.
