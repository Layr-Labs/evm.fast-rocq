From Candidate Require Import ProofBatch0067 ProofBatch0069 ProofBatch0040 ProofBatch0047 ProofBatch0054 ProofBatch0039 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0002 ProofBatch0024 ProofBatch0003 ProofBatch0011 ProofBatch0051 ProofBatch0044 ProofBatch0006 ProofBatch0023 ProofBatch0045 ProofBatch0046 ProofBatch0068 ProofBatch0055 ProofBatch0028 ProofBatch0010 ProofBatch0070 ProofBatch0057 ProofBatch0065 ProofBatch0059 ProofBatch0034 ProofBatch0053 ProofBatch0025 ProofBatch0037 ProofBatch0004 ProofBatch0008 ProofBatch0001 ProofBatch0005 ProofBatch0038 ProofBatch0043 ProofBatch0060 ProofBatch0021 ProofBatch0009 ProofBatch0020 ProofBatch0026 ProofBatch0032 ProofBatch0056 ProofBatch0035 ProofBatch0036 ProofBatch0019 ProofBatch0058 ProofBatch0063 ProofBatch0066 ProofBatch0018 ProofBatch0022 ProofBatch0029 ProofBatch0041 ProofBatch0052 ProofBatch0014.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.

Module Qaw7.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qatp Qb2 Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yx src).
Hypothesis Dst:Ya start(strlit "dst")(Yx dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:Yau src=Yau dst.
Hypothesis Unique:List.NoDup(map Yx(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.

Definition YeHw(s:state 64 F):=exists h a,
Yo s h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yz/\
YdP s h owns(pre++YdA dst a::post) /\
(YdA dst a=dst \/w2n hp<=w2n(array_keys a)) /\
forall b n x,YmT owns(pre++post)b n ->YB b n x ->memory s x=memory start x.
Lemma YeHx s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->YeHw(Yl s) ->YeHw(Yl t).
Proof.
intros At Run(h&a&H&A& (Low&Hi) &Group&Origin&Same).
change(YdP s h owns(pre++YdA dst a::post))in Group.
assert(Inside:List.In src(pre++YdA dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(Ye6A s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ybkm initial start s(Yx src)(Yx dst)_(proj1 M)Root Src Dst At Rows)
as(key&value&T&K&V&Fit&Query).
assert(ND:List.NoDup(map Yx(pre++YdA dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
assert(Older:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h).
{ intros b n O;specialize(Bounds b n O);lia. }
assert(KeyWords:forall x,Ycy key(Yau(YdA dst a))x ->
exists b n,YmT owns(pre++post)b n/\YB b n x).
{ change(Yau(YdA dst a))with(Yau dst);rewrite<-Width.
intros x Q;destruct(Query x Q)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell]. }
assert(KeyFit:w2n key+Yau(YdA dst a)<=dimword 64).
{ change(Yau(YdA dst a))with(Yau dst);rewrite<-Width;exact Fit. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Ms.
destruct(YczL s t h owns pre(YdA dst a)post key value rv Group ND Older KeyWords KeyFit
H A Hi Ms T K V Run)as(stop&new&P&Al&Span&Kept&Keep).
pose proof(YeBo s t h stop owns pre(YdA dst a)post new key value rv
Group ND Older KeyWords KeyFit H A Hi Ms T K V Run Kept)as Provenance.
change(YdA dst new=YdA dst a \/w2n h<=w2n(array_keys new))in Provenance.
assert(NewOrigin:YdA dst new=dst \/w2n hp<=w2n(array_keys new)).
{ destruct Provenance as[Unchanged|Fresh];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite Unchanged|].
right;apply(f_equal table_arrays_at)in Unchanged;change(new=a)in Unchanged;now rewrite Unchanged. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|split;[exact NewOrigin|]]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem YeHy t rv:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdP start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->YeHw t.
Proof.
intros H A Hi G Run;apply(YbkN start YeHw(YP _ _(proj1 M)_ _ Root)YeHx t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|split;[left;destruct dst;reflexivity|intros;reflexivity]]]]].
Qed.
End Union.
End Qaw7.

Module QC9.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition YeHz:=Eval vm_compute in call_closure 5000[] [strlit "htab_union_into"].
Definition YeI0(f:funname):=existsb(fun g=>bool_decide(g=f))YeHz.
Example direct_union_globals:forallb(fun key=>forallb(Qah.entry_ok key YeI0)(functions guestAst) &&
keeps_key key YeI0 union_body)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeI1 {F}(s t:state 64 F)rv:
code s=Yi ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key In;pose proof direct_union_globals as All;rewrite forallb_forall in All;specialize(All key In).
apply Bool.andb_true_iff in All as[Closed Stable];exact(Yap _ _ Closed(_,s)C Stable _ _ Run).
Qed.

Theorem YeI2 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached QG.entry_call initial union_body s ->
YaZ s bs pl rows n bo arr tx log builder ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
YaZ t bs pl rows n bo arr tx log builder/\
(forall b len x,owns b len ->YB b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->Yj s tx off=Word tab ->Yj t tab 24=Yj s tab 24.
Proof.
intros owns M At(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)
Bin Tin Sizes D S Dst Src Run.
destruct(Ybl s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybl s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ye6D initial s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer
ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->Yj s tx off=Word tab ->Yj t tab 24=Yj s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec& <- &Member).
destruct(Ybl s tx _ _ spec Tx Member)as(xs&peer&ys&Seq& ((_&Slot) &_)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YZ peer(Yx peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(Yda s hp peer _ _(proj1(proj1 Group peer Inside))Seg))as B.
unfold Yj;apply(Keep(Yx peer)88);[right;exists peer;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YeI1 s t ret(YP _ _(proj1 M)_ _ At)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yz)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(Yczr pre item(post++fresh)a)as Same;rewrite<-ListEq in Same.
destruct(Yczs old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(Yczt t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Yczt t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+rewrite<-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End QC9.

Module Q2c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw7 QfZ Qas Qa5 Qaq Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).

Example union_preserves_directory_name:
forallb(Qah.entry_ok(strlit "bal_accounts")YeI0)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")YeI0 body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YeI3 {F}(initial s t:state 64 F)hp owns pre dst post src directory segments records zones rv:
mapped initial ->reached QG.entry_call initial body s ->
Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->
List.In src(pre++post) ->Yau src=Yau dst ->List.NoDup(map Yx(pre++dst::post)) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdP s hp owns(pre++dst::post) ->
(forall r,List.In r(pre++dst::post) ->Yt2 segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yv2 segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Yo4 hp segments records zones more records zones/\
YdP t top owns(pre++YdA dst arrays::post) /\
(forall r,List.In r(pre++YdA dst arrays::post) ->Yt2 more records zones r) /\
(forall b len a,YmT owns(pre++post)b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit G Sep Run.
set(extra:=Yeo s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YdP s hp protected(pre++dst::post)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YBW s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ync s hp directory segments records zones Dir b len Piece)]. }
destruct(YeHy initial s hp protected pre dst post src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit WithDirectory Run)as(top&arrays&Ptr&A&Span&Final&Origin&Keep).
set(more:=Yv2 segments hp top).
assert(Shape:more=segments \/(more=Ypf segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yv2;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ypj s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+exact(Yap _ _(proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name)_ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[|split]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r In;pose proof(proj1(proj1 Final r In))as Ready.
apply in_app_or in In as[Earlier|[<-|Later]].
*exact(YYD s t hp top directory segments records zones r r Dir
(Sep r(in_or_app _ _ _(or_introl Earlier)))Ready eq_refl(or_introl eq_refl)).
*exact(YYD s t hp top directory segments records zones dst(YdA dst arrays)Dir
(Sep dst ltac:(apply in_or_app;right;left;reflexivity))Ready eq_refl Origin).
*exact(YYD s t hp top directory segments records zones r r Dir
(Sep r ltac:(apply in_or_app;right;right;exact Later))Ready eq_refl(or_introl eq_refl)).
+intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Q2c.

Module Qaw8.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas QaI QlS Qa5 Qato QhZ Qcj Qbj Qb2 QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO.
Open Scope N_scope.
Theorem YeI4 {F}(s t:state 64 F)hp owns r rows key value ret:
YaB s hp r ->YcY s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycy key(Yau r)cell ->exists b n,YmT owns rows b n/\YB b n cell) ->
w2n key+Yau r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdA r new=r \/w2n hp<=w2n(array_keys new)) /\YaB t stop(YdA r new) /\YcY t stop owns(YdA r new::rows) /\
forall b n a,YmT owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros(Base&Width&Wide&Rep)(Items&Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yav(YmT owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YmT owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcA _ _ _ _ _ _ R B Str b n Seg). }
destruct(YcTg s t hp(Yx r)(Yau r)(table_stride r)(table_lanes r)(table_arrays_at r)(YmT owns rows)key value ret
Rep(proj1(Yfg _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop&a&P&Al&Span&New&S&Frame).
set(fresh:=YdA r a).
assert(Apart:Yav(YmT owns rows)fresh)by(apply(proj2(Yfg _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Strong:YaB t stop fresh)by(exact(conj Base(conj Width(conj Wide New)))).
pose proof(YeBn s t hp stop r fresh(YmT owns rows)key value ret(conj Base(conj Width(conj Wide Rep)))Strong eq_refl Full Safe Query Fit H Ah Hi M T K V Run)as Origin.
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(YaQ t stop fresh Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yly s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YDt;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qaw8.

Module Qaw9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Parameters.
Import Qm9 QdA QaI Qfi Qas Qdj Qb2 Qbf QaH QZ Qae Qec Qaq Qa5 QY QU.
Open Scope N_scope.
Theorem YeI5 {F} (s:state 64 F)src keys nodes ord size stride lanes cap pos
(owns:word 64 ->N ->Prop):
YdE s src keys nodes ord pos size stride cap ->
(forall i,w2n i<w2n pos ->exists leaf,memory s(Yfl ord i)=Word leaf/\w2n leaf<=cap) ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys((cap+1)*stride) ->owns ord((cap+1)*8) ->
Yblj src size owns s.
Proof.
intros Lay Rows Al Step Header KeyArray OrdArray.
destruct Lay as((NR&ORoom&Fit) &Tab&Nodes&Pc&Small&_&Str&Ks&_&Count&Order).
change(w2n Yz)with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->Yan s src off v ->Yan t src off v).
{ intros off v B[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same src 88 _ Header);[exact V|]].
unfold YB;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In)as(leaf&Read&Valid).
exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord((cap+1)*8)_ OrdArray);[exact Read|].
unfold YB,Yfl;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq by
(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yblk keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64)with 18446744073709551616;lia))as(End&Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.

Theorem YeI6 {F}(s:state 64 F)hp r:
Ybe s hp r ->Yblj(Yx r)(Yau r)(YZ r)s.
Proof.
destruct r as[src size lanes[ks ns ord half]].
intros(_&_&_&_&Al&_&_&_&pos&next&live&slots&Lay&_&_&_&Nx&Live&Shape).
apply(YeI5 s src ks ns ord size(8*lanes)lanes(2*half)pos _ Lay);[|exact Al|reflexivity|left;auto|right;left;auto|right;right;right;auto].
intros i I;destruct Shape as[(-> &_)|(_&root&tag&Index&_)].
- change(w2n i<0)in I;lia.
- destruct Index as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows i I)as(leaf&Read&L);exists leaf;split;[exact Read|exact(N.le_trans _ _ _(N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))].
Qed.
End Qaw9.

Module QVD.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qaw8 Qaw9 QaI QAS.
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yx src).
Hypothesis Dst:Ya start(strlit "dst")(Yx dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yau src=Yau dst.
Hypothesis Unique:forall q,List.In q rows ->Yx dst<>Yx q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.

Definition YeI7(s:state 64 F):=exists h a,
Yo s h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yz/\
(YdA dst a=dst \/w2n hp<=w2n(array_keys a)) /\YaB s h(YdA dst a) /\YcY s h owns(YdA dst a::rows) /\
forall b n x,YmT owns rows b n ->YB b n x ->memory s x=memory start x.
Lemma YeI8 s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->YeI7(Yl s) ->YeI7(Yl t).
Proof.
intros At Run(h&a&H&A& (Low&Hi) &Origin&Strong&Group&Same).
apply(YU9(Yl s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src(or_intror Peer)))as Ready.
pose proof(YeI6 s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ybkm initial start s(Yx src)(Yx dst)_(proj1 M)Root Src Dst At Rows)
as(key&value&T&K&V&Fit&Query).
destruct(YeI4 s t h owns(YdA dst a)rows key value rv Strong Group Unique
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(Yau(YdA dst a))with(Yau dst);rewrite<-Width;
intros x Q;destruct(Query x Q)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(Yau(YdA dst a))with(Yau dst);rewrite<-Width;exact Fit)
H A Hi(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))T K V Run)as(stop&new&P&Al&Span&Provenance&NewReady&Kept&Keep).
assert(NewOrigin:YdA dst new=dst \/w2n hp<=w2n(array_keys new)).
{ change(YdA dst new=YdA dst a \/w2n h<=w2n(array_keys new))in Provenance.
destruct Provenance as[E|Above];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite E|right;apply(f_equal table_arrays_at)in E;change(new=a)in E;now rewrite E]. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact NewOrigin|split;[exact NewReady|split;[|]]]]]].
- exact(YU9 t(Yl t)stop owns _ eq_refl Kept).
-
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem YeI9 t rv:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB start hp dst ->YcY start hp owns(dst::rows) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->YeI7 t.
Proof.
intros H A Hi Strong G Run.
assert(Seed:YeI7(Yl start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YU9 start(Yl start)hp owns _ eq_refl G). }
destruct(YbkN start YeI7(YP _ _(proj1 M)_ _ Root)YeI8 t rv Run Seed)
as(top&arr&Ptr&Al&Span&Origin&Ready&Group&Same).
exists top,arr;exact(conj Ptr(conj Al(conj Span(conj Origin(conj Ready(conj(YU9(Yl t)t top owns _ eq_refl Group)Same)))))).
Qed.
End Union.
End QVD.

Module QwK.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qaw8 Qaw9 QaI QAS QVD.
Lemma YAR {F}(s:state 64 F)hp owns(xs ys:list table_instance):
(forall r,List.In r ys ->List.In r xs) ->YcY s hp owns xs ->YcY s hp owns ys.
Proof.
intros Included(Rows&Pairs);split;[intros r I;exact(Rows r(Included r I))|].
intros r q Ir Iq Ne;exact(Pairs r q(Included r Ir)(Included q Iq)Ne).
Qed.
Theorem YeIA {F}(initial s t:state 64 F)hp owns pre dst post src rv:
mapped initial ->reached QG.entry_call initial union_body s ->
Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->
List.In src(pre++post) ->Yau src=Yau dst ->List.NoDup(map Yx(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB s hp dst ->
YcY s hp owns(pre++dst::post) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdA dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaB t top(YdA dst arrays) /\YcY t top owns(pre++YdA dst arrays::post) /\
forall b len x,YmT owns(pre++post)b len ->YB b len x ->memory t x=memory s x.
Proof.
intros M R S D Src Width ND Bounds H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yx dst<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YAR s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YeI9 initial s hp owns dst(pre++post)src M R S D Src Width Ne Bounds t rv H Al Max Ready Group Run)
as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YAR t top owns _ _(fun r=>proj1(middle_members pre post(YdA dst arrays)r))Rows).
Qed.
End QwK.

Module QawA.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG.
Theorem YeIB {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->
Y7 s bs tx msg fence first owns ->Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros owns M At(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S ArgD ArgS Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybl s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
destruct(Ybl s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(YeHs s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya7 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
destruct(YeIA initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)
Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YeI1 s t ret(YP _ _(proj1 M)_ _ At)Run)as Gl.
exists top,(pre++YdA target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YTY t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[left;left;left;left;auto|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[left;left;right;auto|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[left;right;auto|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:((pre++YdA target arrays::post)++fresh)++warm=pre++YdA target arrays::tail)by(unfold tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QawA.

Module QawB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw7 QfZ Qas Qa5 Qaq Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).

Import Q2c QVD QaI.
Theorem YeIC {F}(initial s t:state 64 F)hp owns dst rows src directory segments records zones rv:
mapped initial ->reached QG.entry_call initial body s ->
Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->
List.In src rows ->Yau src=Yau dst ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaB s hp dst ->YcY s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yt2 segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yv2 segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Yo4 hp segments records zones more records zones/\
YaB t top(YdA dst arrays) /\YcY t top owns(YdA dst arrays::rows) /\
(forall r,List.In r(YdA dst arrays::rows) ->Yt2 more records zones r) /\
(forall b len a,Yeo s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,YmT owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yeo s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcY s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YBW s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ync s hp directory segments records zones Dir b len Piece)]. }
destruct(YeI9 initial s hp protected dst rows src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit Strong WithDirectory Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yv2 segments hp top).
assert(Shape:more=segments \/(more=Ypf segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yv2;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ypj s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+exact(Yap _ _(proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name)_ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YYD s t hp top directory segments records zones dst(YdA dst arrays)Dir
(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End QawB.

Module QGu.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Example union_preserves_builder_index:
forallb(Qah.entry_ok(Yag false)YeI0)(functions guestAst)=true/\
keeps_key(Yag false)YeI0 union_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YeID {F}(initial s t:state 64 F)hp bs pl rows n bo arr tx log builder buf br tr dst src ret
directory segments records zones:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached QG.entry_call initial union_body s ->
YaZ s bs pl rows n bo arr tx log builder ->
YcM s hp directory segments records zones ->
Ylr s hp bs pl rows n bo arr tx log builder segments records zones ->
YqD s bs pl rows n bo arr tx log builder buf segments records zones ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top/\Yo4 hp segments records zones more records zones/\
YcM t top directory more records zones/\
YaZ t bs pl rows n bo arr tx log builder/\
Ylr t top bs pl rows n bo arr tx log builder more records zones/\
YqD t bs pl rows n bo arr tx log builder buf more records zones/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros owns M At(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)
Dir(bx&by_&BR&TR&GR&SX)IX Bin Tin Sizes D S Dst Src Run.
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H' in H;injection H as<-.
destruct(YpQ s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog).
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:YdP s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|IndexPart]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold YU in Away|-*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }

destruct(Ybl s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybl s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique,SX.
destruct(YeI3 initial s t hp extended pre item(post++fresh)other directory segments records zones ret
M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique ExtBounds Dir Al Limit WithIndex SX Run)
as(stop&arrays&Ptr&Align&Span&FinalDir&Growth&WideGroup&Sep&Keep).
set(more:=Yv2 segments hp stop)in*.
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a(or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
pose proof(YeI1 s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(Yczr pre item(post++fresh)arrays)as Same;rewrite<-ListEq in Same.
destruct(Yczs old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
assert(B':List.Forall2(YaR t bs)(block_rows++[YaF])old').
{ refine(Yczt t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(YaR t tx)tx_rows fresh').
{ refine(Yczt t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
rewrite NewList in WideGroup,Sep.
assert(Group':YdP t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready&Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes(or_introl O)R)). }
assert(ND:List.NoDup(map Yx(old'++fresh'))).
{ rewrite<-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:YaZ t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':YaB t stop index).
{ destruct IndexReady as(Lo&Width&Wide&Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(YfF s t hp stop _ _ _(table_lanes index)_ Live(proj1 Span)Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(IndexName':FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index))).
{ rewrite(Yap _ _(proj1 union_preserves_builder_index)(union_body,s)Code(proj2 union_preserves_builder_index)_ _ Run).
exact IndexName. }
exists stop,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact FinalDir|split;[exact Active|split]]]].
- exists old',fresh';exact(conj B'(conj T'(conj Group' Sep))).
- split;[|exact W].
intros top xs ys Ht Bx Tx' Gx;unfold Yo in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
destruct(YpQ t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|]]]]]].
+intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
*exact(IndexApart b len p bytes(or_introl Prefix)Part).
*exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
*pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R)as A.
unfold YU in*;tauto.
+exact(YYD s t hp stop directory segments records zones index index Dir IndexCatalog IndexReady' eq_refl(or_introl eq_refl)).
Qed.
End QGu.

Module QawC.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez.
Theorem YeIE {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->
Y7 s bs tx msg fence first owns ->Yys s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
Yys t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M At(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YZ index b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybl s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeIC initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YTY t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(Yap _ _(proj1 union_preserves_builder_index)(union_body,s)(YP _ _(proj1 M)_ _ At)(proj2 union_preserves_builder_index)_ _ Run);exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[intros b len Q;apply DirGap;exact(Ywn s t hp top directory parts more records zones Dir(fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End QawC.

Module QVl.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QC9 QUi QWw QLL.
Lemma YeIF off:List.In off[24;8;40;16;48] ->
exists br tr,List.In br block_rows/\List.In tr tx_rows/\record_offset br=off/\record_offset tr=off/\record_key_size br=record_key_size tr.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exists(Build_record_table 24 52 56 128),(Build_record_table 24 52 56 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 8 20 24 128),(Build_record_table 8 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 40 52 56 32),(Build_record_table 40 52 56 8);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 16 20 24 128),(Build_record_table 16 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 48 32 32 32),(Build_record_table 48 32 32 8);cbn[block_rows tx_rows List.In];tauto.
Qed.
Theorem YeIG {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder cell storage off:
mapped initial ->reached QG.entry_call initial(YMU off)s ->
List.In off[24;8;40;16;48] ->YaZ s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->Yan s tx 32 storage ->Yj s storage 24=Word(n2w 0) ->
evaluate(YMU off,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\Yan t tx 32 storage/\
Yj t storage 24=Word(n2w 0) /\memory t cell=memory s cell.
Proof.
intros M At In G Front Prior Storage Zero Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeIF off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybl s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybl s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPY s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)
B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yx target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
destruct(YeI2 initial en end_ bs pl rows n bo arr tx log builder br tr _ _ val M
(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body)as(New&Words&Counts).
assert(Prefix:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybq;right;right;right;right;right;auto).
assert(Old:Yj en tx 32=Word storage)
by(change(Yj(Yl en)tx 32=Word storage);rewrite Entry;exact(proj2 Storage)).
split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Storage)|].
change(Yj(Yl t)tx 32=Word storage);rewrite Exit;unfold Yj;change(memory end_(tx+n2w 32)%w=Word storage).
rewrite(Words tx 72);[exact Old|right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split.
+change(Yj(Yl t)storage 24=Word(n2w 0));rewrite Exit;change(Yj end_ storage 24=Word(n2w 0)).
rewrite(Counts 32 storage ltac:(vm_compute;tauto)Old);change(Yj(Yl en)storage 24=Word(n2w 0));rewrite Entry;exact Zero.
+change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QVl.

Module QawD.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP.
Theorem YeIH {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMn bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YMU off)s ->List.In off[24;8;40;16;48] ->
Inv s ->evaluate(YMU off,s)=(None,t) ->Inv t/\forall a,YgS pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeIF off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybl s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybl s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPY s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)
Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y5e s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yx target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
destruct(YeIB initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as(Gt&Keep).
pose proof(YeIE initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as Ct.
split;[exact(Y5e end_ t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Exit(conj Gt Ct))|].
assert(P:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YeHG en end_ bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End QawD.

Module QawE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qco Qjw QzS QLL QeA Qeu Quz Qoe Qac QdT QJ Qaf QN QT QU QQ QG Qaa Qax Qa2 Qbl QfF Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation builder:=(Yh guestFn_update_builder_from_tx).
Definition scan_readers:=map strlit["htab_item";"htab_get";"memeq";"u256_eq"].
Definition YeII:=map strlit["htab_new";"htab_set";"htab_union_into"].
Definition YeIJ updates f:=Yv7 scan_readers f||Yv7 updates f.


Lemma YeIK {F} root(s:state 64 F)P updates:
code s=Yi ->YlC root s P(Yv7 updates) ->
YlC root s P(YeIJ updates).
Proof.
intros C U site x f args cmd ls rt Here Call Allowed Entry z v Run Prev.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(U site x f args cmd ls rt Here Call Writer Entry z v Run Prev)].
refine(Ydtc root s P(Yv7 scan_readers)site x f args cmd ls rt C _ Here Call Reader Entry z v Run Prev).
intros fn vs body loc shape Read Lookup en fin rv At Ev Live.
unfold Yv7 in Read;apply existsb_exists in Read as(name&In&Eq);apply bool_decide_spec in Eq;subst fn.
assert(Fm:Yl fin=Yl en);[|rewrite Fm;exact Live].
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YHX(Yh guestFn_htab_item)eq_refl en fin _(YP _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_htab_get);exact(Yyj en fin _(YP _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(Y0J en fin _(YP _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YHX(Yh guestFn_u256_eq)eq_refl en fin _(YP _ _ C _ _ At)Ev).
Qed.
End QawE.

Module QawF.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Lemma YeIL:
forallb(fun key=>forallb(entry_ok key YRG)(functions guestAst) &&
keeps_key key YRG(Yh guestFn_htab_new))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeIM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:
let bytes:=w2n stop-w2n packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YMn bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->
Ya s(strlit "key_len")(n2w 32) ->Ya s(strlit "cap")(n2w 8) ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
Inv t/\forall a,YgS pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M Gap[Groups Catalog]K C Run.
pose proof Groups as(hp&old&fresh&warm&H&A&Hi&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeHv s bs tx msg fence first owns Groups)as(h&r&d&ac&sc&H' &_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yo in H,H';rewrite H in H';injection H' as<-.
destruct(YcA s hp _ _ _ _ Rep Base Wide(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
destruct(Y1S s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)
as(_&top&End&Al&Size&New).
pose proof(Ybn8 s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))YeIL key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yap key _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Own:owns packet bytes)by(right;auto).
split.
- split.
+refine(YeFZ s t bs tx msg fence first hp top owns packet bytes Groups H End Al ltac:(lia)Gap Own _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
+refine(YeFa s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes M Catalog H End ltac:(lia)Groups Own Gap _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
- assert(P:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Field;apply(YeHG s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R W;apply Keep;pose proof(Bounds b len(or_introl(or_introl(or_introl R))));unfold YB in W;lia.
Qed.
End QawF.

Module QawG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Definition YeIN {F} root(start:state 64 F) (Post:state 64 F->Prop)pl bo updates:=
forall site caller f args body ls rt z v,lreach root start site caller ->YN site f args ->
Yv7 updates f=true ->entry_call caller f args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->Post caller ->
Post z/\forall a,YgS pl bo a ->memory z a=memory caller a.
Lemma YeIO {F} root(start orig:state 64 F)Post pl bo updates:
(forall x y,Yl y=Yl x ->Post x ->Post y) ->
YeIN root start Post pl bo updates ->
YlC root start(fun st=>Post st/\forall a,YgS pl bo a ->memory st a=memory orig a)(Yv7 updates).
Proof.
intros Frame W site caller f args body ls rt At Call Allowed Entry z v Run(Layout&Old).
destruct(W site caller f args body ls rt z v At Call Allowed Entry Run(Frame(Yl caller)caller eq_refl Layout))as(Next&Keep).
split;[exact(Frame z(Yl z)eq_refl Next)|intros a Field;exact(eq_trans(Keep a Field)(Old a Field))].
Qed.
End QawG.

Module QCS.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qaw8 Qaw9 QaI QAS QVD QwK Qb2 QaH QY Qec.
Definition YhY {F}(s:state 64 F)tab key:Prop:=
exists i count keys stride ord leaf,Yan s tab 24 count/\w2n i<w2n count/\
Yan s tab 32 keys/\Yan s tab 8 stride/\Yan s tab 48 ord/\
memory s(Yfl ord i)=Word leaf/\key=(keys+leaf*stride)%w.
Lemma YeIP {F}(s:state 64 F)hp r key:
Ybe s hp r ->YhY s(Yx r)key ->
Yb5(Yau r)(YZ r)key.
Proof.
intros R(i&count&keys&stride&ord&leaf& (_&C) &I& (_&K) & (_&S) & (_&O) &L& ->).
destruct(YeI6 s hp r R s eq_refl(fun _ _ _ _ _=>eq_refl))as(c& (_&C') &Rows).
rewrite C in C';injection C' as<-.
destruct(Rows i I)as(ks&st&ord' &leaf' & (_&K') & (_&S') & (_&O') &L' &Q).
rewrite K in K';injection K' as<-;rewrite S in S';injection S' as<-;rewrite O in O';injection O' as<-.
rewrite L in L';injection L' as<-;exact Q.
Qed.
Lemma YeIQ {F}(s:state 64 F)hp(owns:word 64->N->Prop)peers dst src key:
Ybe s hp src ->List.In src peers ->Yau src=Yau dst ->
YhY s(Yx src)key ->
Yb5(Yau dst)(YmT owns peers)key.
Proof.
intros R I<- Row;destruct(YeIP s hp src key R Row)as(Fit&Q).
split;[exact Fit|intros a X;destruct(Q a X)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell]].
Qed.
End QCS.

Module QawH.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qaw8 Qaw9 QaI QAS QVD QwK Qb2 QaH QY Qec QCS.
Import lemmas.
Import Qbj Qfi QZ.
Lemma YeIR {F}(s t:state 64 F)hp r key:
Ybe s hp r ->YhY s(Yx r)key ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YhY t(Yx r)key.
Proof.
intros(Base&Width&Wide&Rep)(i&count&keys&stride&ord&j&C&I&K&S&O&L& ->)Dom Keep.
pose proof(YcA s hp _ _ _ _ Rep Base Wide(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Head).
destruct Rep as(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_).
destruct Lay as((_&_&_) &_&_&Pc&_&_&_&_&_&Count&Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as<-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->Yan s(Yx r)off v ->Yan t(Yx r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact V|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia)C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia)K)|split;[exact(Slot 8 _ ltac:(lia)S)|split;[exact(Slot 48 _ ltac:(lia)O)|split;[|reflexivity]]]]]].
rewrite Keep;[exact L|]. unfold Yfl;rewrite Eq,<-(n2w_w2n i)at 1;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panProps.
Import QaEo.
End QawH.

Module QawI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Import extra.
Import panLang.
Import QawF QawG QdZ Qab.


Lemma YeIS(table:fmap funname(list(varname*shape)*(prog 64*shape)))f p body(ls:fmap varname(v 64))rt:
FLOOKUP table f=Some([(strlit "key_len",One);(strlit "cap",One)],(p,One)) ->
lookup_code table f[ValWord(n2w 32);ValWord(n2w 8)]=Some(body,(ls,rt)) ->
body=p/\FLOOKUP ls(strlit "key_len")=Some(ValWord(n2w 32)) /\FLOOKUP ls(strlit "cap")=Some(ValWord(n2w 8)).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|discriminate].
intros[= -> <- _];split;[reflexivity|split];vm_compute;reflexivity.
Qed.
End QawI.

Module QawJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Import extra.
Import panLang.
Import QawF QawG QdZ Qab QaEo QCS QawH QawI Qbo QaI Qae.
Definition YVB:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Lemma YeIT {F}(s t:state 64 F)hp r key:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ybe s hp r ->
YhY s(Yx r)key ->evaluate(YVB,s)=(None,t) ->
YhY t(Yx r)key/\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\forall name,name<>strlit "binner" ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Proof.
intros M H Fit R Key Run.
destruct(Yc1 s t(Some(strlit "binner"))_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeIS _ _ _ _ _ _ D Lookup)as(-> &_).
split.
- change(YhY(Yl t)(Yx r)key);rewrite Frame.
apply(YeIR s mid hp r key R Key(proj1(evaluate_invariants _ _ _ _ Body)));exact(Ybn8(set_locals ls(dec_clock s))mid hp rv M H Fit Body).
- split;[intros a Bound;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Ybn8(set_locals ls(dec_clock s))mid hp rv M H Fit Body a Bound)|].
intros name Ne;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QawJ.

Module QawK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Import extra.
Import panLang.
Import QawF QawG QdZ Qab QaEo QCS QawH QawI Qbo QaI Qae QawJ Qel QY QaH QZ.
Definition YeIU:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Lemma YeIV {F}(s t:state 64 F)site args:
lreach(Seq YVB YeIU)s site t ->YN site(strlit "htab_set")args ->
evaluate(YVB,s)=(None,t).
Proof.
intros R Call;destruct(lreach_first _ _ _ _ R)as[(EQ&_)|(q&u&E&Tail)];[subst site;contradiction|].
inversion E;subst.
- destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q1&u1&Step&_)];[subst site;destruct Call as[Bad _];discriminate Bad|inversion Step].
- destruct(lreach_first _ _ _ _ Tail)as[(_&Eq)|(q1&u1&Step&_)];[subst;assumption|inversion Step].
Qed.
Theorem YeIW {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ybe s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yj s bs 32=Word dst ->Yj s tx 32=Word(Yx r) ->
Ya s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
YhY s(Yx r)key ->
lreach(Seq YVB YeIU)s site t ->YN site(strlit "htab_set")args ->
Ya t(strlit "bouter")dst/\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
Yj t bs 32=Word dst/\Yj t tx 32=Word(Yx r) /\YhY t(Yx r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(YeIT s t hp r key M H Fit R Key(YeIV s t site args At Call))as(Row&Keep&Loc).
split;[unfold Ya;rewrite Loc by discriminate;exact Bind|split;[rewrite Loc by discriminate;exact Item|]].
split;[unfold Yj;rewrite Keep;[exact D|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[unfold Yj;rewrite Keep;[exact S|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact Row].
Qed.
End QawK.

Module Q42.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qaw8 Qaw9 QaI QAS QVD QwK Qb2.
Theorem YeIX {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.NoDup(map Yx(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall x,Ycy key(Yau dst)x ->exists b len,YmT owns(pre++post)b len/\YB b len x) ->
w2n key+Yau dst<=dimword 64 ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB s hp dst ->
YcY s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdA dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaB t top(YdA dst arrays) /\YcY t top owns(pre++YdA dst arrays::post) /\
forall b len x,YmT owns(pre++post)b len ->YB b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yx dst<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YAR s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YeI4 s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)
as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YAR t top owns _ _(fun r=>proj1(middle_members pre post(YdA dst arrays)r))Rows).
Qed.
End Q42.

Module QJG.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qah QfV.
Lemma YeIY:forallb(fun key=>forallb(entry_ok key YRG)(functions guestAst) &&keeps_key key YRG(Yh guestFn_htab_new))[strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeIZ name:prog 64:=Call(Some(Some(Local,name),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Theorem YeIa {F}(s t:state 64 F)name hp owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->
YcY s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(YeIZ name,s)=(None,t) ->
(forall k,k<>name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall k,List.In k[strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\ exists top dst,Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Ya t name hp/\Yx dst=hp/\Yau dst=32/\table_stride dst=32/\
YaB t top dst/\(forall r,List.In r peers ->Yx r<>hp) /\
YcY t top owns(dst::peers).
Proof.
intros M H Base Fit Al G Bounds Run.
destruct(Yc1 s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(Y1S en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Body)as(-> &top&New).
assert(After:YxE t hp top 32 32)by(change(YxE(Yl t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr&A&Span&Empty).
set(spec:=Build_record_table 0 32 32 8).
destruct(YcnA t hp top spec Base ltac:(unfold spec,YNT;vm_compute;intuition congruence)Empty)as(dst&Addr&Size&Stride&Ready).
assert(Older:forall r,List.In r peers ->forall b n,YZ r b n ->w2n b+n<=w2n hp).
{ intros r In b n Seg;destruct(proj1(proj1 G r In))as(L&W&Wide&Rep);exact(proj2(proj2(YcA s hp _ _ _ _ Rep L Wide b n Seg))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:YcY t top owns peers).
{ apply(YkD s t hp top owns peers G ltac:(lia)Dom Byte);intros r b n a I Seg Cell.
change(memory(Yl t)a=memory s a);rewrite Frame;apply(Ybn8 en mid hp _ M H Fit Body).
pose proof(Older r I b n Seg);unfold YB in Cell;lia. }
split;[intros k Ne;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split.
{ intros k I;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YeIY k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed(_,en)(proj1 M)Checked _ _ Body). }
split;[intros x Cell;change(memory(Yl t)x=memory s x);rewrite Frame;exact(Ybn8 en mid hp _ M H Fit Body x Cell)|].
exists top,dst;refine(conj Ptr(conj A(conj Span(conj _(conj Addr(conj Size(conj Stride(conj Ready(conj _ _))))))))).
- unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros r In Eq;pose proof(Older r In(Yx r)88(or_introl(conj eq_refl eq_refl)))as End;rewrite Eq in End;lia.
- split.
+intros r[<-|In];[|exact(proj1 Old r In)]. split.
*destruct Ready as(L&W&Wide&Rep);exact(conj L(conj W(conj Wide(YJg _ _ _ _ _ _ Rep)))).
*intros b n c k Owned Seg;pose proof(Yda t top dst c k Ready Seg)as Bound;rewrite Addr in Bound;specialize(Bounds b n Owned);left;lia.
+intros r q[<-|Ir] [<-|Iq]Ne;try contradiction;[| |exact(proj2 Old r q Ir Iq Ne)].
*intros b n c k S Q;pose proof(Older q Iq b n S);pose proof(Yda t top dst c k Ready Q)as Bound;rewrite Addr in Bound;left;lia.
*intros b n c k S Q;pose proof(Older r Ir c k Q);pose proof(Yda t top dst b n Ready S)as Bound;rewrite Addr in Bound;right;lia.
Qed.
End QJG.

Module QawL.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJG.
Theorem YeIb {F}(s t:state 64 F)hp owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->
YcY s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(YVB,s)=(None,t) ->
exists top dst,Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Ya t(strlit "binner")hp/\Yx dst=hp/\Yau dst=32/\table_stride dst=32/\
YaB t top dst/\(forall r,List.In r peers ->Yx r<>hp) /\
YcY t top owns(dst::peers).
Proof. intros M H B Fit A Gr Bounds Run;exact(proj2(proj2(proj2(YeIa s t(strlit "binner")hp owns peers M H B Fit A Gr Bounds Run)))). Qed.
End QawL.

Module QawM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Import extra.
Import panLang.
Import QawF QawG QdZ Qab QaEo QCS QawH QawI Qbo QaI Qae QawJ QY QaH QZ QawK Quz QdT Qel.

Definition miss_arm:prog 64:=Seq YVB YeIU.
Definition YeIc:prog 64:=Dec(strlit "binner")One(panLang.Const(n2w 0))
(Seq(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])).
Definition YKD:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]YeIc.
Lemma YeId {F}(s t:state 64 F)site args:
code s=Yi ->lreach YKD s site t ->YN site(strlit "htab_set")args ->
exists mid,Yl mid=Yl s/\
(forall k,k<>strlit "m" ->k<>strlit "binner" ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k) /\
lreach miss_arm mid site t.
Proof.
intros C At Call;unfold YKD in At.
destruct(lreach_first _ _ _ _ At)as[(EQ&_)|(q&u&E&Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>destruct H as(vs&Args&Lookup&Tick)end.
rewrite C in Lookup;lookup_merge_table_body Lookup(Yh guestFn_htab_get).
match goal with B:evaluate(Yh guestFn_htab_get,?en)=(Some(panSem.Return _),?z)|-_=>pose proof(Yyj en z _ C B)as Frame end.
unfold YeIc in Tail;destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q&d&Edge&From)];[subst site;contradiction|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ From)as[(EQ&_)|(q&w&Branch&Last)];[subst site;contradiction|].
inversion Branch;subst.
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Last Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Last)as[(EQ&_)|(q&v&Step&End)];[subst site;contradiction|].
inversion Step;subst;destruct(negb _)in End.
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad. }
lazymatch type of End with lreach _ ?mid _ _=>exists mid end;split;[exact Frame|split;[|exact End]].
intros k N1 N2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QawM.

Module QawN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Import extra.
Import panLang.
Import QawF QawG QdZ Qab QaEo QCS QawH QawI Qbo QaI Qae QawJ Qel QY QaH QZ QawM QawK QlS.
Lemma YeIe {F}(s t:state 64 F)hp r:
Yl t=Yl s ->Ybe s hp r ->Ybe t hp r.
Proof.
intros Frame(Base&Width&Wide&Rep);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl
(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame));intros b n cell Seg W;exact(f_equal(fun m=>m cell)(f_equal(@memory 64 F)Frame)).
Qed.
Theorem YeIf {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ybe s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yj s bs 32=Word dst ->Yj s tx 32=Word(Yx r) ->
Ya s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
YhY s(Yx r)key ->
lreach YKD s site t ->YN site(strlit "htab_set")args ->
Ya t(strlit "bouter")dst/\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
Yj t bs 32=Word dst/\Yj t tx 32=Word(Yx r) /\YhY t(Yx r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(YeId s t site args(proj1 M)At Call)as(mid&Frame&Loc&Reach).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact M).
assert(Hm:Yo mid hp)by(change(Yo(Yl mid)hp);rewrite Frame;exact H).
assert(Dm:Yj mid bs 32=Word dst)by(change(Yj(Yl mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:Yj mid tx 32=Word(Yx r))by(change(Yj(Yl mid)tx 32=Word(Yx r));rewrite Frame;exact S).
assert(Row:YhY mid(Yx r)key)by(change(YhY(Yl mid)(Yx r)key);rewrite Frame;exact Key).
refine(YeIW mid t hp r key value bs tx dst site args Mm Hm Fit(YeIe s mid hp r Frame R)B T Dm Sm _ _ Row Reach Call).
all:unfold Ya in*;rewrite Loc by discriminate;assumption.
Qed.
End QawN.

Module QawO.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qaw8 Qaw9 QaI QAS QVD QwK Qb2 QaH QY Qec QCS.
Lemma YeIg {F}(s:state 64 F)tab P:
Ybkk s tab P ->Ybkk s tab(YhY s tab).
Proof.
intros(c&C&Rows);exists c;split;[exact C|intros i I].
destruct(Rows i I)as(ks&str&ord&j&K&S&O&L&_).
exists ks,str,ord,j;split;[exact K|split;[exact S|split;[exact O|split;[exact L|]]]].
exists i,c,ks,str,ord,j;auto 8.
Qed.
End QawO.

Module QawP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Import extra.
Import panLang.
Import QawF QawG QdZ Qab QaEo QCS QawH QawI Qbo QaI Qae QawJ QY QaH QZ QawK Quz QdT Qel.

Import QawM QawN QawO Ql0 Qaw9 QaE4 QaE3 QbD Qoe QCS.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Definition YeIh:exp 64:=Cmp asm.NotEqual(RField 0(Var Local(strlit "s")))(panLang.Const(n2w 0)).
Definition YeIi:prog 64:=Seq(If YeIh YKD Skip)
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition YWk:prog 64:=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "outer");Var Local(strlit "i")]YeIi.


Lemma YeIj {F}(x:state 64 F)body ls rt:
code x=Yi ->QJ.entry_call x(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]body ls rt ->
body=item_body/\exists aw i,Ya x(strlit "outer")aw/\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "outer"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(Ye9 a(eq_sym H))as[aw ->]end.
match goal with H:snd(_,One)=shape_of i|- _=>destruct(Ye9 i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma YeIk {F}(s t:state 64 F)site args:
lreach YeIi s site t ->YN site(strlit "htab_set")args ->
(exists w,eval s YeIh=Some(ValWord w) /\w<>n2w 0) /\lreach YKD s site t.
Proof.
intros R Call;unfold YeIi in R.
destruct(lreach_first _ _ _ _ R)as[(EQ&_)|(q&u&E&Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Tail Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q&v&Step&End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(YfB _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End QawP.

Module QawQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCE QAS Qaw5 QzS Qco QbO QaI QaR Qad Qj5 Qkp QaH QfP Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw6 QawD QLL Qdq QbG Qar QaA QawE Qa2 QeA Qao Qjw.
Import extra.
Import panLang.
Import QawF QawG QdZ Qab QaEo QCS QawH QawI Qbo QaI Qae QawJ QY QaH QZ QawK Quz QdT Qel.

Import QawM QawN QawO Ql0 Qaw9 QaE4 QaE3 QbD Qoe QCS.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import QawP QawO Qej Qec Qa5 QcH.
Lemma YeIl {F}(s t:state 64 F)site args:
lreach YeIi s site t ->YN site(strlit "htab_union_into")args ->
(exists w,eval s YeIh=Some(ValWord w) /\w<>n2w 0) /\lreach YKD s site t.
Proof.
intros R Call;unfold YeIi in R.
destruct(lreach_first _ _ _ _ R)as[(EQ&_)|(q&u&E&Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Tail Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ&_)|(q&v&Step&End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(YfB _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End QawQ.

Module QawR.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej.
Definition YUD {F}(s:state 64 F)r sources:=
forall i count leaf v,Yan s(Yx r)24 count ->w2n i<w2n count ->
memory s(Yfl(array_order(table_arrays_at r))i)=Word leaf ->
memory s(YbO(array_nodes(table_arrays_at r))leaf(n2w 8))=Word v ->
exists src,List.In src sources/\Yx src=v/\Yau src=32.
End QawR.

Module QC6.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Definition YeIm:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local(strlit "outer");Var Local(strlit "addr");Var Local(strlit "inner")].


Definition YeIn:prog 64:=Call(Some(Some(Local,strlit "inner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition Ypo:=Seq YeIn YeIm.
End QC6.

Module QawS.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QO0 QaCN QgP Q23 QyE QRt QaB8 QTc Qab1 QrM QoT Qbf Qnq.

 
Theorem YeIo {F}(s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab free next cap stride ->free<>n2w 0 ->YkI s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(YbO nodes free(n2w 8))=value.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbbR entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbVx entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YXG pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(Yblr pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail).
Qed.

 
Theorem YeIp {F}(s t:state 64 F)tab free successor next size stride keys nodes order pos cap(w:word 64)ret owns:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ydf s tab free next cap stride ->free<>n2w 0 ->YkI s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
w2n next<=cap+1 ->YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
YtG s nodes(n2w(size*8))next owns ->YtG t nodes(n2w(size*8))next owns.
Proof.
intros M T V Own Head Nonzero Link Ix P Nx Layout0 Run Alloc i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- unfold Yfq in Val;rewrite(YeIo s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)in Val.
injection Val as<-;exact Own.
- destruct(Yd69 s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)as(Old&_).
unfold Yfq in Tag,Val;rewrite Old in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.
End QawS.

Module QawT.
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
Import QN QT QU QY QZ Qae Qad Qej Qec QaN4 QMS QaJd QaJe QaJi Qbz QaZO QaZR QaJo QaZi QaJl QaZb.

Open Scope N_scope.

 



Lemma YeIq nodes(x y:word 64)o1 o2:
o1<32 ->o2<32 ->o1<>o2 ->YbO nodes x(n2w o1)<>YbO nodes y(n2w o2).
Proof.
intros A B D Hit;apply(f_equal YcPd)in Hit;unfold YbO in Hit.
rewrite !YcPf,!YcPg,!YcPe in Hit.
rewrite N.add_0_l,!(N.mod_small _ 32)in Hit by lia.
set(c:=YcPd nodes)in*;assert(c<32)by(unfold c,YcPd;apply N.mod_lt;lia).
pose proof(N.div_mod(c+o1)32 ltac:(lia));pose proof(N.div_mod(c+o2)32 ltac:(lia)).
assert((c+o1)/32<=1)by(apply N.div_le_upper_bound;lia).
assert((c+o2)/32<=1)by(apply N.div_le_upper_bound;lia).
lia.
Qed.

Lemma YeIr nodes(x y:word 64)o cap:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n x<=cap ->w2n y<=cap ->o<32 ->
YbO nodes x(n2w o)=YbO nodes y(n2w o) ->x=y.
Proof.
intros Room X Y O E;apply(f_equal w2n)in E.
assert(Ow:w2n(n2w o:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]).
rewrite !(Yq7 nodes _ _ cap)in E by assumption.
apply word_eq_w2n;lia.
Qed.

Lemma YeIs tab nodes order cap off(x:word 64)o:
YlW tab nodes order cap ->off<88 ->w2n x<=cap ->o<32 ->(tab+n2w off)%w<>YbO nodes x(n2w o).
Proof.
intros(TR&NR&OR)Off X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt Yz)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia).
rewrite(Yq7 nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
lia.
Qed.

Lemma YeIt order(i:word 64)cap:
w2n order+(cap+1)*8<=dimword 64 ->w2n i<=cap ->w2n(Yfl order i)=w2n order+w2n i*8.
Proof.
intros Room I;unfold Yfl,word_add,word_mul;rewrite !w2n_n2w.
change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;reflexivity.
Qed.

Lemma YeIu tab nodes order cap(j x:word 64)o:
YlW tab nodes order cap ->w2n j<=cap ->w2n x<=cap ->o<32 ->Yfl order j<>YbO nodes x(n2w o).
Proof.
intros(TR&NR&OR)J X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt Yz)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
rewrite(YeIt order j cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Yq7 nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
rewrite w2n_n2w,N.mod_small in E by(change(o<18446744073709551616);lia).
lia.
Qed.

Lemma YeIv m tab leaf nodes order cap(x:word 64):
Yaa m tab 40=nodes ->Yaa m tab 48=order ->YlW tab nodes order cap ->w2n x<=cap ->
w2n(YfS m nodes leaf 16)<=cap ->
YTu m tab leaf(YbO nodes x(n2w 0))=m(YbO nodes x(n2w 0)).
Proof.
intros N40 N48 R X Pos.
unfold YTu;cbv zeta;rewrite N40.
rewrite YxM by(intro E;exact(YeIs tab nodes order cap 24 x 0 R ltac:(lia)X ltac:(lia)(eq_sym E))).
unfold YcB5,YcB3;cbv zeta;rewrite N48.
destruct(bool_decide _);[reflexivity|].
rewrite YxM by(intro E;exact(YeIq nodes x _ 0 16 ltac:(lia)ltac:(lia)ltac:(lia)E)).
rewrite YxM by(intro E;exact(YeIu tab nodes order cap _ x 0 R Pos X ltac:(lia)(eq_sym E))).
reflexivity.
Qed.

 
End QawT.

Module Q86.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QawS Qnq Qmn QawT Q7C Qab3.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma YeIw {F}(s t:state 64 F)tab ks ns ord pos size stride cap idx bits next owns ret:
Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->YdE s tab ks ns ord pos size stride cap ->w2n next<=cap+1 ->
evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->
YtG s ns bits next owns ->YtG t ns bits next owns.
Proof.
intros T I Lay Max E Alloc;pose proof Lay as(R&_).
destruct(YcO _ _ _ _ _ _ E)as(u&Put&End).
destruct(YbH _ _ _(Var Local(strlit "nl"))_ _(Ybd _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ Eu;subst t|discriminate End].
intros i v Ii Tag Val;unfold Yfq in Tag,Val;change(memory(empty_locals u))with(memory u)in Tag,Val.
assert(Ic:w2n i<=cap)by lia.
rewrite Other in Tag by(intro Eq;exact(YeIs tab ns ord cap 56 i 24 R ltac:(lia)Ic ltac:(lia)(eq_sym Eq))).
rewrite Other in Val by(intro Eq;exact(YeIs tab ns ord cap 56 i 8 R ltac:(lia)Ic ltac:(lia)(eq_sym Eq))).
exact(Alloc i v Ii Tag Val).
Qed.

 
Theorem YeIx {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord(n2w 0)size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->
YtG s ns(n2w(size*8))next owns ->YtG t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Run Alloc.
pose proof Pool as(_&_&All&Link&_);inversion All as[|? ? [Inside _]_];subst.
pose proof Layout as(R&_).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
assert(B:w2n i<=cap)by lia.
assert(Acc:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Align R B)]).
assert(Cap:2<=cap)by lia.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd5U entry z tab i(YrG rest)next size stride ks ns ord(n2w 0)cap(Word w)val M eq_refl eq_refl Head Nz Acc B ltac:(change(0<cap);lia)Layout Call)
as(-> &_&_&Layz).
pose proof(YeIp entry z tab i(YrG rest)next size stride ks ns ord(n2w 0)cap w _ owns M eq_refl eq_refl Own Head Nz Acc B ltac:(change(0<cap);lia)ltac:(lia)Layout Call Alloc)as Leafed.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
exact(YeIw pre u tab ks ns ord _ size stride cap i _ next owns ret(Yat s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(YaS _ _ _)Layz ltac:(lia)Tail Leafed).
Qed.

 
Theorem YeIy {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord(n2w 0)size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Yd6 s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YtG s ns(n2w(size*8))next owns ->YtG t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Empty Run Alloc.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyK entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ymm=Some(ValWord(n2w 1)))by(cbn[Ymm eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ymm YrC panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrC,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydf st0 tab i next cap stride)by(unfold Ydf,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdE st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdE z tab ks ns ord(n2w 0)size stride cap);unfold YdE,Yan,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yu9 st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd5b s st0 _ _ _ _ _ Mem Dom Pool)).
assert(Alloc0:YtG st0 ns(n2w(size*8))next owns)by(unfold YtG,Yfq;change(memory st0)with(memory z);rewrite Mem;exact Alloc).
exact(YeIx st0 fin r next i rest w ret owns Low Align Layout0 Head0 Pool0 Max(YQ _ entry _ _ Call M)T0 V0 Own R Alloc0).
Qed.

 
Theorem YeIz {F}(s t:state 64 F)hp r w ret owns:
let tab:=Yx r in let bits:=(n2w(Yau r)*n2w 8)%w in
Ybe s hp r ->Yd6 s tab ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Yhc s tab bits owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhc t tab bits owns.
Proof.
intros tab bits(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Own Owned Run.
unfold tab in*.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yd6 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
pose proof Lay as(_&_&_&_&_&_&_&_&Ns&_).
destruct Owned as(ns0&next0&S40&S64&Rows).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
destruct Ns as[_ N40];destruct S40 as[_ A40];rewrite N40 in A40;injection A40 as<-.
destruct H64 as[_ N64];destruct S64 as[_ A64];rewrite N64 in A64;injection A64 as<-.
unfold bits in Rows|-*;rewrite word_mul_n2w in Rows|-*.
destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold Ytz in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:YYq s hp tab(Yau r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(Yd5z s t r hp(Word w)ret Fresh Empty M T V Run)as(_&Lt&Ht&_).
pose proof(Yblu s t tab(n2w 1)(Yau r)(table_stride r)_ _ _(n2w 0)(YcZ(table_arrays_at r))(Word w)ret M T V Empty Head
ltac:(change(1<=YcZ(table_arrays_at r));lia)ltac:(change(0<YcZ(table_arrays_at r));lia)Lay Run)as Stored.
exists(array_nodes(table_arrays_at r)),(n2w 2).
pose proof Lt as(_&_&_&_&_&_&_&_&Nt&_).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
intros j v J Tag Val;change(0<w2n j<2)in J;assert(Ej:j=n2w 1)by(apply word_eq_w2n;change(w2n j=1);lia).
subst j;unfold Yfq in Val;rewrite Stored in Val;injection Val as<-;exact Own.
- assert(Pool':Yu9 s tab(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
destruct(Yd5y s t r next i rest(Word w)ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run)as(_&Lt&Ht&_).
exists(array_nodes(table_arrays_at r)),next.
pose proof Lt as(_&_&_&_&_&_&_&_&Nt&_).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
exact(YeIy s t r next i rest w ret owns Base An Lay Head Pool'(proj2 Nx)M T V Own Empty Run Rows).
Qed.
End Q86.

Module QawU.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QXI QaaC QaaG QaaH QlV Ql2.
Definition relocated_row r keys nodes order:=
Build_table_instance(Yx r)(Yau r)(table_lanes r)
(Build_table_arrays keys nodes order(YcZ(table_arrays_at r))).
Import Qnq Qmn QaEd QXI QaaC QfK Qaa2.

 
Lemma YeJ0 {F}(s:state 64 F)tab keys nodes order size stride cap pos next:
Y28 s tab keys nodes order size stride cap pos next ->YvD s tab keys nodes order size stride cap pos next.
Proof. intros(LH&root&live&tag& (Routed&_) &Before);split;[exact LH|exists root,live,tag;exact(conj Routed Before)]. Qed.

Theorem YeJ1 {F}(s t:state 64 F)hp r pos frontier live tag root key w ret owns:
let a:=table_arrays_at r in let tab:=Yx r in let cap:=YcZ a in let size:=Yau r in
Ybe s hp r ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")w ->owns w ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YtG s(array_nodes a)(n2w size*n2w 8)%w frontier owns ->
Yhc t tab(n2w size*n2w 8)%w owns.
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Limit M T K V Own Run Alloc.
pose proof(Yd66 s r pos frontier live tag root Row)as LR.
pose proof(YeJ0 _ _ _ _ _ _ _ _ _ _ LR)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Ytz in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcZ,a;lia).
assert(Nz:0<w2n frontier)by(destruct Nx;lia).
assert(Le:w2n frontier<=cap)by lia.
exact(YbmY s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier w key ret owns
Ready Nz Le Room Cap Heap Limit KBase An Ao End M T V K Width Alloc Own Run).
Qed.
End QawU.

Module QawV.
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
Import QN QT QU QY QZ Qae Qad Qej Qec QaN4 QMS QaJd QaJe QaJi Qbz QaZO QaZR QaJo QaZi QaJl QaZb Qbf QgP Qjx Qnq QawT.

Open Scope N_scope.

 
Lemma YeJ2 m tab leaf nodes order cap root bits live tag(j:word 64)o:
Yaa m tab 40=nodes ->Yaa m tab 48=order ->YlW tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(YfS m nodes leaf 16)<=cap ->
journal_parent_links m nodes root bits live tag ->
(forall i,live i ->m(YbO nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n j<=cap ->o<32 ->o<>0 ->o<>16 ->
(o=8 ->m(YbO nodes j(n2w 24))=Word bits) ->
~List.In(YbO nodes j(n2w o))(Yd09 m tab leaf).
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Ij O O0 O16 LeafTag.
pose proof Links as[NZ RP Back Dist Parent].
destruct(Parent leaf Ll Nr)as(Lp&Tp&_).
set(p:=YfS m nodes leaf 0)in*.
pose proof(Bound p Lp)as Ip;pose proof(Bound leaf Ll)as Il.
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Hdr:forall off,off<88 ->(tab+n2w off)%w<>YbO nodes j(n2w o))
by(intros off Off;exact(YeIs tab nodes order cap off j o R Off Ij O)).
assert(Off:forall(x:word 64)o',o'<32 ->o'<>o ->YbO nodes x(n2w o')<>YbO nodes j(n2w o))
by(intros x o' O' D;exact(YeIq nodes x j o' o O' O D)).
unfold Yd09;cbv zeta;rewrite N40,N48.
unfold Yd07,YcB0,YcB1;cbv zeta.
rewrite(YeIv m tab leaf nodes order cap leaf N40 N48 R Il Pos).
change(theWord(m(YbO nodes leaf(n2w 0))))with p.
rewrite(YeIv m tab leaf nodes order cap p N40 N48 R Ip Pos).
set(g:=theWord(m(YbO nodes p(n2w 0))))in*.
cbn[List.In app].
intros H;destruct H as[H|H];[exact(Hdr 24 ltac:(lia)H)|].
apply List.in_app_or in H;destruct H as[H|H].
{ destruct(bool_decide _)in H;[contradiction|cbn[List.In]in H].
destruct H as[H|[H|[]]];[exact(YeIu tab nodes order cap _ j o R Pos Ij O H)|exact(Off _ 16 ltac:(lia)ltac:(lia)H)]. }
cbn[List.In]in H;destruct H as[H|[H|H]];[exact(Off _ 0 ltac:(lia)ltac:(lia)H)|exact(Hdr 72 ltac:(lia)H)|].
destruct(bool_decide _)in H;cbn[List.In]in H.
- destruct H as[H|[]];exact(Hdr 56 ltac:(lia)H).
- destruct H as[H|[H|[H|[H|[]]]]].
+exact(Off _ 0 ltac:(lia)ltac:(lia)H).
+unfold YcAr in H;destruct(bool_decide(g=n2w 0))eqn:G0 in H;[exact(Hdr 56 ltac:(lia)H)|].
assert(G1:g<>n2w 0)by(intro Z;apply(proj2(bool_decide_spec(g=n2w 0)))in Z;congruence).
destruct(bool_decide _)in H;[|exact(Off _ 16 ltac:(lia)ltac:(lia)H)].
destruct(N.eq_dec o 8)as[->|Ne];[|exact(Off _ 8 ltac:(lia)ltac:(lia)H)].
destruct(classical_dec(p=root))as[Pr|Pn].
*apply G1;unfold g;rewrite Pr;exact RP.
*destruct(Parent p Lp Pn)as(Lg&Tg&_).
pose proof(YeIr nodes g j 8 cap Room(Bound g Lg)Ij ltac:(lia)H)as Eg.
apply Tg;change(tag g=bits).
pose proof(Tags g Lg)as Tgw;change(YfS m nodes p 0)with g in Tgw;rewrite Eg,(LeafTag eq_refl)in Tgw.
injection Tgw as E;rewrite Eg;exact(eq_sym E).
+exact(Off _ 0 ltac:(lia)ltac:(lia)H).
+exact(Hdr 72 ltac:(lia)H).
Qed.

Theorem YeJ3 {F}(s t:state 64 F)tab leaf nodes order cap root bits live tag next owns:
Yaa(memory s)tab 40=nodes ->Yaa(memory s)tab 48=order ->YlW tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(YfS(memory s)nodes leaf 16)<=cap ->
journal_parent_links(memory s)nodes root bits live tag ->
(forall i,live i ->memory s(YbO nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n next<=cap+1 ->
memory t=YHn(memory s)tab leaf ->
YtG s nodes bits next owns ->YtG t nodes bits next owns.
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Nx M Alloc i v I Tag Val.
assert(Ij:w2n i<=cap)by lia.
unfold Yfq in Tag,Val;rewrite M in Tag,Val.
rewrite Yd0A in Tag
by exact(YeJ2 _ tab leaf nodes order cap root bits live tag i 24 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro E;discriminate E)).
rewrite Yd0A in Val
by exact(YeJ2 _ tab leaf nodes order cap root bits live tag i 8 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros _;exact Tag)).
exact(Alloc i v I Tag Val).
Qed.

 



Import QgM QaC2 QLY Qak QaG QaC3.
 
Lemma YeJ4 {F}(s t:state 64 F)nodes idx(w:word 64)ret:
eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->memory t(YbO nodes idx(n2w 8))=Word w.
Proof.
intros Nodes Leaf V Run.
change(evaluate(Seq(Store Ybao(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
assert(A:eval s Ybao=Some(ValWord(YbO nodes idx(n2w 8)))).
{ unfold Ybao;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
exact(proj1(proj2(YbH s u _ _ _ _ A V Write))).
Qed.

Theorem YeJ5 {F}(s t:state 64 F)tab nodes order cap idx(w:word 64)bits next owns ret:
YlW tab nodes order cap ->w2n idx<=cap ->w2n next<=cap+1 ->
eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->owns w ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
YtG s nodes bits next owns ->YtG t nodes bits next owns.
Proof.
intros R Ix Nx Nodes Leaf V Own Run Alloc i v I Tag Val.
destruct(Ybaq s t nodes idx(Word w)ret Nodes Leaf V Run)as(_&Mem).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold Yfq in Tag,Val.
rewrite Mem in Tag by exact(YeIq nodes i idx 24 8 ltac:(lia)ltac:(lia)ltac:(lia)).
destruct(classical_dec(i=idx))as[->|Ne].
- rewrite(YeJ4 s t nodes idx w ret Nodes Leaf V Run)in Val;injection Val as<-;exact Own.
- rewrite Mem in Val by(intro E;exact(Ne(YeIr nodes i idx 8 cap Room ltac:(lia)Ix ltac:(lia)E))).
exact(Alloc i v I Tag Val).
Qed.
End QawV.

Module QawW.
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
Import QN QT QU QY QZ Qae Qad Qej Qec QaN4 QMS QaJd QaJe QaJi Qbz QaZO QaZR QaJo QaZi QaJl QaZb Qbf QgP Qnq QawT QNA QaAk QyE QaH QgM QaZw Q0E Q2F QuW.

Open Scope N_scope.

 
Lemma YeJ6 nodes idx bit:
initialized_word YbVy nodes idx bit(YbO nodes idx(n2w 24))=fun old=>Word bit.
Proof.
apply functional_extensionality;intro old;cbn[initialized_word YbVy].
match goal with|-context[decide(?a= ?a)]=>destruct(decide(a=a))as[_|Nq];[reflexivity|contradiction(Nq eq_refl)]end.
Qed.

 
Theorem YeJ7 {F}(s t:state 64 F)tab nodes order cap free successor bit bits next owns ret:
YlW tab nodes order cap ->w2n free<=cap ->w2n next<=cap+1 ->bit<>bits ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yan s tab 72 free ->free<>n2w 0 ->YkI s nodes free 0 successor ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
YtG s nodes bits next owns ->YtG t nodes bits next owns/\
memory t(YbO nodes free(n2w 24))=Word bit/\
(forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(YbO nodes i(n2w o))=memory s(YbO nodes i(n2w o))) /\
(forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros R Ix Nx NB C T Bit Head NZ Link Ns Run Alloc.
destruct(Yd26 s t tab nodes free successor bit ret C T Bit Head NZ Link Ns Run)as(_&_&Mem).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Tag24:memory t(YbO nodes free(n2w 24))=Word bit)by(rewrite Mem,YeJ6;reflexivity).
assert(Keep:forall a,~YUF nodes free a ->a<>(tab+n2w 72)%w ->memory t a=memory s a).
{ intros a Na Nh;rewrite Mem,YTb by exact Na;destruct(decide(a=(tab+n2w 72)%w));[contradiction|reflexivity]. }
assert(Others:forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(YbO nodes i(n2w o))=memory s(YbO nodes i(n2w o))).
{ intros i o Ib Ne O;apply Keep.
- intros(k&In&E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(N.eq_dec o k)as[->|D].
+exact(Ne(YeIr nodes i free k cap Room Ib Ix Kb E)).
+exact(YeIq nodes i free o k O Kb D E).
- intro E;exact(YeIs tab nodes order cap 72 i o R ltac:(lia)Ib O(eq_sym E)). }
assert(Hdr:forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Off;apply Keep.
- intros(k&In&E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
exact(YeIs tab nodes order cap off free k R ltac:(lia)Ix Kb E).
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact(conj Tag24(conj Others Hdr))].
intros i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- exfalso;unfold Yfq in Tag;rewrite Tag24 in Tag;injection Tag as E;exact(NB E).
- unfold Yfq in Tag,Val;rewrite Others in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.

 
Lemma YeJ8 tab nodes order cap ni nl n p(i w:word 64)o:
YlW tab nodes order cap ->w2n i<=cap ->o<32 ->o<>0 ->o<>16 ->
List.In(YbO nodes i(n2w o),w)(YPF tab nodes ni nl n p) ->
o=8/\(YbO nodes ni(n2w 8)=YbO nodes i(n2w 8) \/YbO nodes p(n2w 8)=YbO nodes i(n2w 8)).
Proof.
intros R Ib O O0 O16 H;unfold YPF in H;cbn[List.In]in H.
assert(D0:forall x,YbO nodes x(n2w 0)<>YbO nodes i(n2w o))
by(intros x;exact(YeIq nodes x i 0 o ltac:(lia)O ltac:(lia))).
assert(D16:forall x,YbO nodes x(n2w 16)<>YbO nodes i(n2w o))
by(intros x;exact(YeIq nodes x i 16 o ltac:(lia)O ltac:(lia))).
assert(D8:forall x,o<>8 ->YbO nodes x(n2w 8)<>YbO nodes i(n2w o))
by(intros x Ne;exact(YeIq nodes x i 8 o ltac:(lia)O ltac:(lia))).
assert(H56:(tab+n2w 56)%w<>YbO nodes i(n2w o))
by exact(YeIs tab nodes order cap 56 i o R ltac:(lia)Ib O).
destruct H as[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]];apply(f_equal fst)in H;cbn[fst]in H;rename H into E.
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- contradiction(H56 E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|right;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
Qed.

Theorem YeJ9 {F}(s t:state 64 F)tab nodes order cap ni nl n p bits next owns ret:
YlW tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->
memory s(YbO nodes ni(n2w 24))<>Word bits ->
(p=n2w 0 \/memory s(YbO nodes p(n2w 24))<>Word bits) ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YtG s nodes bits next owns ->YtG t nodes bits next owns.
Proof.
intros R Nx Bi Bp Ni Pp T Read I L N P Run Alloc i v Iv Tag Val.
pose proof(YbXn s t tab nodes ni nl n p ret T Read I L N P Run)as Foot.
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Ib:w2n i<=cap)by lia.
unfold Yfq in Tag,Val.
assert(T24:memory s(YbO nodes i(n2w 24))=Word bits).
{ destruct(Foot(YbO nodes i(n2w 24)))as[Same|(w&_&In)];[rewrite<-Same;exact Tag|].
destruct(YeJ8 tab nodes order cap ni nl n p i w 24 R Ib ltac:(lia)ltac:(lia)ltac:(lia)In)as(E&_);discriminate E. }
apply(Alloc i v Iv T24);unfold Yfq.
destruct(Foot(YbO nodes i(n2w 8)))as[Same|(w&_&In)];[rewrite<-Same;exact Val|].
destruct(YeJ8 tab nodes order cap ni nl n p i w 8 R Ib ltac:(lia)ltac:(lia)ltac:(lia)In)as(_& [E|E]).
- pose proof(YeIr nodes ni i 8 cap Room Bi Ib ltac:(lia)E)as<-;contradiction(Ni T24).
- pose proof(YeIr nodes p i 8 cap Room Bp Ib ltac:(lia)E)as<-.
destruct Pp as[->|Pp];[change(w2n(n2w 0:word 64))with 0 in Iv;lia|contradiction(Pp T24)].
Qed.
End QawW.

Module QawX.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qa6 Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QO0 QaCN Q23 QRt QaB8 Qbf QgP Qn8 Qnq QaEV QyE QsT Qab3 QuW QaZw QawT QawW.

 
Theorem YeJA {F}(s t:state 64 F)tab nodes order cap stride frontier rest nl n p d bits owns ret:
let ni:=YQ3 frontier rest in
YlW tab nodes order cap ->Yan s tab 40 nodes ->
Ydf s tab(YrG rest)frontier cap stride ->
Forall(fun j:word 64=>0<w2n j<w2n frontier)rest ->pool_links s nodes rest ->
(forall j,w2n j<=cap ->memaddrs s(YbO nodes j(n2w 0))) ->
w2n frontier<=cap ->w2n(YRi frontier rest)<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->d<>bits ->
(p=n2w 0 \/(p<>ni/\memory s(YbO nodes p(n2w 24))<>Word bits)) ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YtG s nodes bits frontier owns ->YtG t nodes bits(YRi frontier rest)owns.
Proof.
intros ni R Ns Head Inside Links NodeDom Max Max' Bi Bp NB Pc C T D L N P Run Alloc.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,D in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Be:Ya entry(strlit "bit")d)by reflexivity.
assert(Ce:code entry=Yi)by exact C.
assert(Ae:YtG entry nodes bits frontier owns)by exact Alloc.
assert(Ne:Yan entry tab 40 nodes)by exact Ns.
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Step:id=ValWord ni/\YtG z nodes bits(YRi frontier rest)owns/\
memory z(YbO nodes ni(n2w 24))=Word d/\
(forall i o,w2n i<=cap ->i<>ni ->o<32 ->memory z(YbO nodes i(n2w o))=memory s(YbO nodes i(n2w o))) /\
Yan z tab 40 nodes).
{ destruct(evaluate_invariants _ _ _ _ Call)as(Dz&_).
destruct rest as[|j tail].
- assert(UH:YDT entry tab frontier(n2w cap)).
{ intros off w Case;apply Head;destruct Case as[E|[E|E]];[left|right;left|right;right;left];exact E. }
destruct(YbXi entry z tab nodes order frontier cap d id R Max Ce Te Be UH Ne Call)as(-> &TagL&HK&Old&_).
split;[reflexivity|split;[exact(YbmP entry z tab nodes order frontier cap d bits _ owns R Max Ce Te Be UH Ne Ae NB Call)|]].
split;[exact TagL|split;[intros i o Ib Nei O;exact(Old i o Ib Nei O)|]].
destruct Ns as(Nd&Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|rewrite(HK 40 ltac:(lia));exact Nv].
- inversion Inside as[|? ? Jb _];subst.
destruct Links as(Jl&_).
assert(Jnz:j<>n2w 0)by(intro E;rewrite E in Jb;change(0<0<w2n frontier)in Jb;lia).
assert(Vf:YkI entry nodes j 0(YrG tail))by(split;[exact Jl|exact(NodeDom j ltac:(lia))]).
assert(S72:Yan entry tab 72 j)by exact(Head 72 j(or_introl eq_refl)).
destruct(Yd26 entry z tab nodes j(YrG tail)d id Ce Te Be S72 Jnz Vf Ne Call)as(-> &_&_).
destruct(YeJ7 entry z tab nodes order cap j(YrG tail)d bits frontier owns _ R ltac:(lia)ltac:(cbn in Max';lia)NB Ce Te Be S72 Jnz Vf Ne Call Ae)
as(Az&Tz&Oz&Hz).
split;[reflexivity|split;[exact Az|split;[exact Tz|split;[exact Oz|]]]].
destruct Ns as(Nd&Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|unfold Yj;rewrite(Hz 40 ltac:(lia));exact Nv]. }
destruct Step as(-> &Az&Tz&Oz&Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by apply YaS.
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes))by exact(Ydg pre tab 40 nodes Tp(proj1 Sz)(proj2 Sz)).
assert(NiT:memory pre(YbO nodes ni(n2w 24))<>Word bits)by(change(memory z(YbO nodes ni(n2w 24))<>Word bits);rewrite Tz;intro E;injection E as E;exact(NB E)).
assert(PT:p=n2w 0 \/memory pre(YbO nodes p(n2w 24))<>Word bits).
{ destruct Pc as[Z|(Pn&Pt)];[left;exact Z|right].
change(memory z(YbO nodes p(n2w 24))<>Word bits);rewrite Oz by(first[exact Bp|exact Pn|lia]);exact Pt. }
exact(YeJ9 pre fin tab nodes order cap ni nl n p bits(YRi frontier rest)owns ret R Max' Bi Bp NiT PT Tp Read Ip Lp Np Pp Tail Az).
Qed.

Import QTi Qab1 QawS QHQ QWa QZc Qas Qa5 QabA QQ Qjx QY7.
Import Parameters.
Import alignment.

 
Theorem YeJB {F}(s t:state 64 F)r pos frontier live tag i rest root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YtG s ns bits frontier owns ->YtG t ns bits(YRi frontier rest)owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay&Head& (Free&ND&All&Links) &Bal&Nx&Bound& (Index&_) &_).
inversion All as[|? ? [Ix Dead]Others];subst;change(0<w2n frontier<=cap)in Nx.
destruct Links as(Link&RestLinks).
pose proof Index as(R&_&_&_&_&_&_& (Ord&_) &_).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(Bi:w2n i<=cap)by lia.
assert(Inz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(Vf:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Al R Bi)]).
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact M.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
destruct(Yd5U entry z tab i(YrG rest)frontier size(Qas.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Inz Vf Bi Room Lay Call)
as(-> &_&Hz&Layz).
destruct(Yd69 entry z tab i(YrG rest)frontier size(Qas.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Inz Vf Bi Room Lay Call)as(Old&_).
pose proof(YeIp entry z tab i(YrG rest)frontier size(Qas.table_stride r)(array_keys a)ns ord pos cap w _ owns Me Te Ve Own Head Inz Vf Bi Room ltac:(lia)Lay Call)as Leafed.
rewrite<-word_mul_n2w in Leafed;specialize(Leafed Alloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Mp:mapped pre)by exact(YQ _ entry _ _ Call Me).
assert(Low1:forall j,w2n j<=cap ->j<>i ->forall o,o<32 ->memory pre(YbO ns j(n2w o))=memory s(YbO ns j(n2w o)))
by(intros j Jb Jn o O;exact(Old j o Jb Jn O)).
assert(Ins:Forall(fun j:word 64=>0<w2n j<w2n frontier)rest)by(eapply Forall_impl;[|exact Others];intros j(J&_);exact J).
assert(LinksP:pool_links pre ns rest).
{ apply(YcTT s pre ns rest RestLinks);intros j J;rewrite Forall_forall in Others;destruct(Others j J)as(Jb&JD).
assert(Jn:j<>i)by(intro E;subst j;inversion ND as[|? ? Fresh _];subst;exact(Fresh J)).
assert(Jc:w2n j<=cap)by lia.
exact(Low1 j Jc Jn 0 ltac:(lia)). }
assert(Max':w2n(YRi frontier rest)<=cap+1).
{ destruct rest as[|j tail];unfold YRi.
- assert(F1:w2n frontier<=cap)by(destruct Nx;lia).
assert(F2:w2n frontier+1<dimword 64)by(unfold cap,a in*;change(dimword 64)with 18446744073709551616;lia).
rewrite(Yq frontier 1 F2);lia.
- destruct Nx as(_&Nx2);lia. }
assert(Bni:w2n(YQ3 frontier rest)<=cap)by(destruct rest as[|j tail];[unfold YQ3;destruct Nx;lia|inversion Ins as[|? ? Jb _];subst;unfold YQ3;destruct Nx;lia]).
assert(NotLiveNi:~live(YQ3 frontier rest)).
{ destruct rest as[|j tail];cbn[YQ3];[intro J;pose proof(Bound _ J);lia|inversion Others as[|? ? [_ JD]_];subst;exact JD]. }
assert(Pc:p=n2w 0 \/(p<>YQ3 frontier rest/\memory pre(YbO ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> &_)|(Alive&Less&_)];[left;reflexivity|right].
split;[intro E;apply NotLiveNi;rewrite<-E;exact Alive|].
assert(Pi:p<>i)by(intro E;apply Dead;rewrite<-E;exact Alive).
assert(E1:memory pre(YbO ns p(n2w 24))=memory s(YbO ns p(n2w 24)))by exact(Low1 p Bp Pi 24 ltac:(lia)).
destruct(Ord p Alive)as((Tp&_) &_);unfold Yfq in Tp.
assert(E2:memory s(YbO ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2.
intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:Yan pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(YbO ns j(n2w 0)))by(intros j Jb;exact(Yd6B pre r j Mp Low Al R Jb)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Lp:Ya pre(strlit "nl")i)by apply YaS.
assert(Nq:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pq:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Cp:code pre=Yi)by exact(proj1 Mp).
exact(YeJA pre fin tab ns ord cap(Qas.table_stride r)frontier rest i n p d bits owns ret R Np Hz Ins LinksP NodeDom
Fc Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.

Import Qxy Q7o.
 
Theorem YeJC {F}(s t:state 64 F)r pos frontier live tag root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier+1<=cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YtG s ns bits frontier owns ->YtG t ns bits((frontier+n2w 1)+n2w 1)%w owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay&Head&_&Bal&Nx&Bound& (Index&_) &_).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R&_&_&_&_&_&_& (Ord&_) &_).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(F1:w2n(frontier+n2w 1)%w=w2n frontier+1)by(apply Yq;unfold cap,a in*;change(dimword 64)with 18446744073709551616;lia).
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact M.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
assert(We:Ya entry(strlit "value")w)by reflexivity.
destruct(Y5j entry z tab frontier size(Qas.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Fc Room Lay Call)
as(-> &_&Hz&Layz).
destruct(YbZE entry z tab frontier size(Qas.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Fc Room Lay Call)as(Old&_).
pose proof(YbmN entry z tab frontier size(Qas.table_stride r)(array_keys a)ns ord pos cap w(ValWord frontier)owns Me Te We Head Fc Room Lay)as Leafed.
rewrite<-word_mul_n2w in Leafed;specialize(Leafed Alloc Own Call).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Mp:mapped pre)by exact(YQ _ entry _ _ Call Me).
assert(Max':w2n(YRi(frontier+n2w 1)%w[])<=cap+1)
by(unfold YRi;rewrite Yq by(rewrite F1;unfold cap,a in*;change(dimword 64)with 18446744073709551616;lia);rewrite F1;lia).
assert(Bni:w2n(YQ3(frontier+n2w 1)%w[])<=cap)by(unfold YQ3;lia).
assert(Pc:p=n2w 0 \/(p<>YQ3(frontier+n2w 1)%w[] /\memory pre(YbO ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> &_)|(Alive&Less&_)];[left;reflexivity|right].
pose proof(Bound _ Alive)as Pb.
split;[unfold YQ3;intro E;rewrite E,F1 in Pb;lia|].
assert(Pf:p<>frontier)by(intro E;rewrite E in Pb;lia).
assert(E1:memory pre(YbO ns p(n2w 24))=memory s(YbO ns p(n2w 24)))by exact(Old p 24 Bp Pf ltac:(lia)).
destruct(Ord p Alive)as((Tp&_) &_);unfold Yfq in Tp.
assert(E2:memory s(YbO ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2;intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:Yan pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(YbO ns j(n2w 0)))by(intros j Jb;exact(Yd6B pre r j Mp Low Al R Jb)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Lp:Ya pre(strlit "nl")frontier)by apply YaS.
assert(Nq:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pq:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Fc1:w2n(frontier+n2w 1)%w<=cap)by lia.
assert(Cp:code pre=Yi)by exact(proj1 Mp).
exact(YeJA pre fin tab ns ord cap(Qas.table_stride r)(frontier+n2w 1)%w[]frontier n p d bits owns ret R Np Hz
(Forall_nil _)I NodeDom Fc1 Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.
End QawX.

Module QawY.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCe Q2O QHQ QabM QCJ Qas Qa5 Qnq Qbf QawV QawX QV3 QabL QaBo Qdz QY7 QZc Qab3.

 
Theorem YeJD {F}(s t:state 64 F)r pos frontier live tag slots root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in
let cap:=YcZ a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YtG s ns bits frontier owns ->YtG t ns bits(Yd6a frontier slots)owns.
Proof.
intros a ns tab size cap bits Low Al Pos Row Room Sub Path Cut M T D V Own N P Run Alloc.
destruct slots as[|i rest].
- assert(Pair:w2n frontier+1<=cap)by(pose proof(Room eq_refl)as R2;lia).
exact(YeJC s t r pos frontier live tag root n p d w ret owns Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc).
- exact(YeJB s t r pos frontier live tag i rest root n p d w ret owns Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc).
Qed.

 
End QawY.

Module QawZ.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QW0 Qdz QHQ Qab3 QCJ Qas Qa5 Qnq QawY QV3 QQ Qmn QabM QabL QawV QaBo.

Definition YeJE {F}(s:state 64 F)r pos frontier live tag slots root owns:=
Yd6f s r pos frontier live tag slots root/\Yhc s(Yx r)(n2w(Yau r)*n2w 8)%w owns.

Lemma YeJF {F}(s t:state 64 F)r pos frontier live tag slots root owns:
Yl t=Yl s ->YeJE s r pos frontier live tag slots root owns ->YeJE t r pos frontier live tag slots root owns.
Proof.
intros Fr[N O];split;[destruct N as[Old|(p&d&New)]|].
- left;exact(YJi s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Old).
- right;exists p,d;exact(YJi s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)New).
- change(Yhc(Yl t)(Yx r)(n2w(Yau r)*n2w 8)%w owns);rewrite Fr;exact O.
Qed.

Lemma YeJG {F}(s:state 64 F)r pos next live tag slots root bits owns:
Yrb s r pos next live tag slots root ->YtG s(array_nodes(table_arrays_at r))bits next owns ->
Yhc s(Yx r)bits owns.
Proof.
intros Row A;pose proof Row as(Lay&Head&_);pose proof Lay as(_&_&_&_&_&_&_&_&Ns&_).
exists(array_nodes(table_arrays_at r)),next;split;[exact Ns|split;[exact(Head 64 next(or_intror(or_introl eq_refl)))|exact A]].
Qed.

 



 
End QawZ.

Module Q6G.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj Qte Qnq Qmn Q86 QawU QawZ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YeJH {F}(s:state 64 F)r pos next live tag slots root bits owns:
Yrb s r pos next live tag slots root ->Yhc s(Yx r)bits owns ->
YtG s(array_nodes(table_arrays_at r))bits next owns.
Proof.
intros Row(ns0&next0& [_ A40] & [_ A64] &Rows);pose proof Row as(Lay&Head&_);pose proof Lay as(_&_&_&_&_&_&_&_& [_ N40] &_).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as[_ N64].
rewrite N40 in A40;rewrite N64 in A64;injection A40 as<-;injection A64 as<-;exact Rows.
Qed.

 
End Q6G.

Module QtN.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq.
Definition Yf1(sources:list table_instance) (v:word64):=exists src,List.In src sources/\Yx src=v/\Yau src=32.
Lemma YeJI {F}(s:state 64 F)hp r sources:
YaP s hp r ->
Yhc s(Yx r)(n2w(Yau r)*n2w 8)%w(Yf1 sources) ->
YUD s r sources.
Proof.
intros(Ready&Shape)Owned i count leaf v Count Lt Slot Value.
destruct Shape as[Empty|(pos&next&live&tag&slots&root&Pos&Row)].
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_&_&_&_&Bound&Rows).
destruct Lay as(_&_&_&_&_&_&_&_&_& (_&C) &_);rewrite(proj2 Count)in C;injection C as<-.
destruct Rows as[(E&_)|(Pos&root&tag&Index&_)];[rewrite E in Lt;change(w2n i<0)in Lt;lia|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Live&_) &_).
unfold Yd6 in Empty;rewrite Empty in Root;injection Root as<-;specialize(Bound _ Live);change(0<0<w2n next)in Bound;lia.
- pose proof(YeJH s r pos next live tag slots root _ _ Row Owned)as Records.
destruct Row as(_&_&_&_&_&Bound& (Index&_&Entries) &_).
destruct Index as(_&_&_& (_&C) &_&_&_& (Tree&_) &_).
rewrite(proj2 Count)in C;injection C as<-.
destruct(Entries i Lt)as(j&Select&Live&Tag&_);rewrite Slot in Select;injection Select as<-.
apply(Records leaf v(Bound _ Live));[rewrite<-Tag;exact(proj1(proj1(Tree _ Live)))|exact Value].
Qed.
End QtN.

Module QVJ.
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
Import QN QT QU QY QZ Qae QJ Qaf QbO QG Qac QgV QaO Qi9 QBI QbQ QcC Qgb Qio Qaq Qfj Qdz Quz Qmn QpT Qb2 QcN QFT Qtv Qf0 Q0Y QQ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition storage_table_state {F}(s:state 64 F)heap tab(regions:word 64->N->Prop):=
Yzt s heap tab 32 32 regions \/
(YGN s heap tab 32 32(YvH regions tab 32) /\
Yhc s tab(n2w 32*n2w 8)%w(fun l=>regions l 24)).
Definition YeJJ(regions:word 64->N->Prop)(heap:word 64):=
forall base bytes,regions base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap.
Definition YeJK {F}(s:state 64 F)out(regions:word 64->N->Prop):=
forall l data used slots,regions l 24 ->Y57 s out l data used slots 40 ->regions data(slots*40).







 






 
End QVJ.

Module Qawa.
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
Import QN QT QU QY QZ Qae Qej Qbf QbQ QcC Qgb Qio Qaq Qfj Qdz Qmn Qnq QpT Qlb Qdj QfK QBa QVJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

 

Lemma YeJL {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64)(R R':word 64->N->Prop):
YdE s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
YvH R tab stride ks ns ord cap ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
YvH R' tab stride ks ns ord cap.
Proof.
intros L E S W b len Rb;destruct(W b len Rb)as[Old|High];[exact(S b len Old)|].
pose proof(table_segments_fit s tab ks ns ord pos size stride cap heap L E)as Fit.
unfold YnB,YU.
pose proof(Fit tab 88(or_introl(conj eq_refl eq_refl))).
pose proof(Fit ks((cap+1)*stride)(or_intror(or_introl(conj eq_refl eq_refl)))).
pose proof(Fit ns((cap+1)*32)(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
pose proof(Fit ord((cap+1)*8)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
repeat split;right;lia.
Qed.
End Qawa.

Module Qawb.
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
Import QN QT QU QY QZ Qae QQ Qad QaO Qf0 QsC QSQ QvF QFT Qtv QyP QVJ Qawa.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Y9S(R:word 64->N->Prop)(l data:word 64):word 64->N->Prop:=
fun b len=>R b len \/(b=l/\len=24) \/(b=data/\len=2*40).

Lemma YeJM {F}(s t:state 64 F)l data used slots:
w2n l+24<=dimword 64 ->(forall a,w2n a+8<=w2n l+24 ->memory t a=memory s a) ->
Yfa t l data used slots ->Yfa s l data used slots.
Proof.
intros Room Same(V0&V8&V16);unfold Yfa,Yj in*.
rewrite !Same in V0,V8,V16 by(rewrite Yq by lia;lia);auto.
Qed.
End Qawb.

Module QVQ.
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
Import QN QT QU QY QZ Qae QQ Qad Qej Qbf QaO Qf0 QsC Q4i QatN QFT Qtv Qasz QbQ QcC Qgb Qio Qaq Qfj Qdz Qmn Qnq QpT Qlb Qdj QfK QBa QcN QdM QaH QVJ Qawa Qawb.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition regions_disjoint(R:word 64->N->Prop):=forall b len b' len',R b len ->R b' len' ->
(b=b' /\len=len') \/YU b len b' len'.
Definition outside_regions(R:word 64->N->Prop)(a:word 64):=forall b len,R b len ->outside_bytes a b len.

Lemma YeJN b len seg sl(a:word 64):
YU b len seg sl ->w2n seg<=w2n a ->w2n a+8<=w2n seg+sl ->outside_bytes a b len.
Proof. unfold YU,outside_bytes;lia. Qed.

Lemma YeJO {F}(s t:state 64 F)(hp stop tab:word 64)size stride owns:
Yzt s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n tab+88 ->memory t a=memory s a) ->Yzt t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall off,off<=80 ->Yj t tab off=Yj s tab off).
{ intros off O;unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdE;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold Yd6;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.

 



Ltac hcw In:=first[cbn in In;lia|change(dimword 64)with 18446744073709551616;lia].
Lemma YeJP(l:word 64)off:off<=16 ->w2n l+24<=dimword 64 ->w2n(l+n2w off)%w=w2n l+off.
Proof. intros O R;apply Yq;lia. Qed.

Lemma YeJQ {F}(s t:state 64 F)l data used slots:
w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
Yfa t l data used slots ->Yfa s l data used slots.
Proof.
intros Room Same(V0&V8&V16);unfold Yfa,Yj in*.
rewrite !Same in V0,V8,V16 by(cbn;auto);auto.
Qed.

Lemma YeJR {F}(t:state 64 F)l data used slots data' used' slots':
Yfa t l data used slots ->Yfa t l data' used' slots' ->w2n data'+slots'*40<=dimword 64 ->
slots<dimword 64 ->data'=data/\slots'=slots.
Proof.
intros(A0&_&A16)(B0&_&B16)Fit Small;rewrite A0 in B0;rewrite A16 in B16.
injection B0 as ->;split;[reflexivity|].
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in B16;cbn beta iota in B16.
rewrite !w2n_n2w in B16;rewrite !N.mod_small in B16 by lia;lia.
Qed.

 
Definition YeJS(R:word 64->N->Prop)(heap base:word 64)slots:word 64->N->Prop:=
fun b len=>R b len \/(b=base/\len=slots*40/\w2n heap<=w2n base).



Lemma YeJT R heap data:
regions_disjoint R ->YeJJ R heap ->w2n heap+24<=w2n data ->regions_disjoint(Y9S R heap data).
Proof.
intros Disj Below Head b len b' len' Hb Hb'.
destruct Hb as[Hb|[(-> & ->)|(-> & ->)]];destruct Hb' as[Hb'|[(-> & ->)|(-> & ->)]];
try(left;split;reflexivity);try exact(Disj _ _ _ _ Hb Hb');unfold YU.
all:try(destruct(Below _ _ Hb));try(destruct(Below _ _ Hb'));lia.
Qed.

 
Lemma YeJU {F}(s t:state 64 F)out R heap:
YeJJ R heap ->YeJK s out R ->
(forall base bytes a,R base bytes ->YB base bytes a ->memory t a=memory s a) ->YeJK t out R.
Proof.
intros Below Data Keep l data used slots Rl(V&Rest).
destruct(Below l 24 Rl)as(_&_&L3);pose proof(w2n_lt heap)as Hh.
apply(Data l data used slots Rl);split;[|exact Rest].
assert(B3:w2n l+24<=dimword 64)by lia.
apply(YeJQ s t l data used slots B3);[|exact V].
intros off In;apply(Keep l 24 _ Rl);unfold YB;rewrite YeJP by hcw In;cbn in In;lia.
Qed.
End QVQ.

Module QVX.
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
Import QN QT QU QY QZ Qae QQ Qad QaO Qf0 QsC QFT Qtv QvF QarI Qb2 Qaq QVJ Qawa Qawb QVQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YeJV {F}(s:state 64 F)out(R:word 64->N->Prop):=
forall l,R l 24 ->exists data used slots,Y57 s out l data used slots 40.
Definition YeJW {F}(s:state 64 F)heap tab R out:=
storage_table_state s heap tab R/\YeJJ R heap/\YeJK s out R/\regions_disjoint R/\
YeJV s out R/\R out 96/\Yo s heap/\aligned 3 heap/\w2n heap<=w2n Yz.

Lemma YeJX {F}(s t:state 64 F)out l data used slots:
w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
Y57 s out l data used slots 40 ->Y57 t out l data used slots 40.
Proof.
intros Room Same(V&Rest);split;[|exact Rest].
apply(YeJQ t s l data used slots Room);[intros off In;symmetry;exact(Same off In)|exact V].
Qed.

Lemma YeJY(l:word 64)off:List.In off[0;8;16] ->w2n l+24<=dimword 64 ->YB l 24(l+n2w off)%w.
Proof. intros In Room;unfold YB;rewrite YeJP by hcw In;cbn in In;lia. Qed.













 
End QVX.

Module QW2.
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
Import QN QT QU QY QZ Qae QQ Qad QJ QaO Qaq Qfj QbQ QcC Qdj QUq QFT QVJ QVQ QVX.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Y6g {F}(s:state 64 F)heap R out:=
YeJJ R heap/\YeJK s out R/\regions_disjoint R/\YeJV s out R/\R out 96/\
Yo s heap/\aligned 3 heap/\w2n heap<=w2n Yz.




 



 
End QW2.

Module Qawc.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq QsC Qf0 QFT Qtv QatS QVJ QVQ QVX.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YeJZ f:=bool_decide(f=strlit "memcpy").
Example remove_keeps_heap:
forallb(Qah.entry_ok(strlit "heap_ptr")YeJZ)(functions guestAst)=true/\
keeps_key(strlit "heap_ptr")YeJZ(Yh guestFn_bal_list_remove_idx)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
End Qawc.

Module QIw.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import QTf QlP QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 Qbj.

Import Qnq Q86 QawU QawZ Qas Qa5 Qfi QaI Qcp QoX QlS Qte QpK Qmn Q6G Qoh Qib Qaq Qio Qdo QaS.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YqI {F}(s:state 64 F)hp next r:
YaP s hp r ->w2n hp<=w2n next ->YaP s next r.
Proof.
intros((Base&Wi&Str&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Yly s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

 
End QIw.

Module QZD.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import QTf QlP QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ QVG QVH QTE QV2 QcN QeT QWm QWb QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 Qbj.

Import Qnq Q86 QawU Qas Qa5 Qfi QaI Qcp QoX QlS Qte QpK Qmn Q6G Qoh Qib Qaq Qio Qdo QaS.

Import QawZ QaZU QCJ QRX Qaav QawV Qoe QaJT Qaaw QxG Qa6 Qbz QaJl Qbf QaJo Qej QawT Qjx QWa.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YeJa {F}(s:state 64 F)tab off v:Yan s tab off v ->Yaa(memory s)tab off=v.
Proof. intros[_ G];unfold Yaa;unfold Yj in G;rewrite G;reflexivity. Qed.

 
Theorem YeJb {F}(s t:state 64 F)hp r ret owns:
let tab:=Yx r in let bits:=(n2w(Yau r)*n2w 8)%w in
YaP s hp r ->Yhc s tab bits owns ->code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YaP t hp r/\Yhc t tab bits owns.
Proof.
intros tab bits(Ready&Shape)Owned C T Run;unfold tab in*.
destruct(Yd5u s t hp r ret Ready Shape C T Run)as(Rep' &Shape').
split;[pose proof Ready as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Rep')))Shape')|].
destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(YaXt s t ret C Run Miss)as Eq.
change(Yhc(Yl t)tab bits owns);rewrite Eq;exact Owned. }
subst ret;destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Row)].
{ pose proof(YcAf s t _ _ C T Empty Run)as Z;discriminate Z. }
pose proof(YeJH s r pos next live tag slots root bits owns Row Owned)as Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound& (Index&Links&Entries) &_).
set(ns:=array_nodes(table_arrays_at r))in*;set(ord:=array_order(table_arrays_at r))in*;set(cap:=YcZ(table_arrays_at r))in*.
change(0<w2n next<=cap)in Nx.
pose proof Lay as(R&_&_&_&_&Len&_&_&Ns&Count&Ord48).
pose proof R as(TR&NR&OR);pose proof(w2n_lt Yz)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(Sep:Yvc tab ns cap)by(unfold Yvc,tab;change(dimword 64)with 18446744073709551616;lia).
assert(S64:Yan s tab 64 next)by exact(Head 64 next(or_intror(or_introl eq_refl))).
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite<-(n2w_w2n pos),One;reflexivity);subst pos.
destruct(Yd5t s r next live tag slots root Row)as(root' &next' &slots' &Layout' &Head' &Pool' &Bal' &Rg&Lim&Root' &Tree&Back).
pose proof Layout' as(_&_&_&_&_&Len' &_&_&Ns' &Count' &_).
destruct(YbWy s t tab ns root'(n2w(Yau r))(YrG slots')cap C T Sep ltac:(lia)Len' Ns' Root' Count'(proj1 Pool')Tree Back Run)
as(_&_&_&_&Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Rb:w2n root'<=cap)by lia.
assert(KeepSlot:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off v ->Yan t tab off v).
{ intros off v Low D24 D56 D72[Valid Old];split;[rewrite Dom;exact Valid|unfold Yj;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply Ydn in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia].
exact(Yy7 tab ns cap root'(n2w 0)off Sep Rb ltac:(reflexivity)Low). }
exists ns,next;split;[exact(KeepSlot 40 ns ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ns)|split;[exact(KeepSlot 64 next ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)S64)|]].
intros i v I Tag Val;assert(Ib:w2n i<=cap)by lia.
assert(Away:forall o,o<32 ->o<>0 ->memory t(YbO ns i(n2w o))=memory s(YbO ns i(n2w o))).
{ intros o O O0;apply Frame.
- intro E;exact(Yy7 tab ns cap i(n2w o)24 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(Yy7 tab ns cap i(n2w o)56 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(Yy7 tab ns cap i(n2w o)72 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(YeIq ns i root' o 0 O ltac:(lia)O0 E). }
unfold Yfq in Tag,Val;rewrite Away in Tag,Val by lia.
exact(Alloc i v I Tag Val).
- assert(Many':1<w2n pos)by lia.
destruct(Yd0K s t tab ns ord root(n2w(Yau r))pos cap live tag Index C T Run)as(leaf&L&Tg&_&M).
assert(D:leaf<>root)by(intro E;apply(Yd5n _ _ _ _ _ _ _ _ _ _(conj Index(conj Links Entries))Many');now rewrite<-E).
pose proof Index as(_&_&_&_&_&_&_& (Ordered&_&BoundLive&Leaves) &_).
assert(Pos16:w2n(YfS(memory s)ns leaf 16)<=cap)by exact(proj1(Leaves leaf L Tg)).
assert(Tags:forall i,live i ->memory s(YbO ns i(n2w 24))=Word(tag i))by(intros i Li;exact(proj1(proj1(Ordered i Li)))).
pose proof(YeJ3 s t tab leaf ns ord cap root bits live tag next owns(YeJa s tab 40 ns Ns)(YeJa s tab 48 ord Ord48)R
BoundLive Pos16 Links Tags L D ltac:(lia)M Alloc)as At.
pose proof Ready as(_&_&_&_&Ak&_).
destruct(Yd5r s t r pos next live tag slots root Ak Many' Row C T Run)as(leaf' &_&_&_&Post).
exact(YeJG t r _ _ _ _ _ _ _ owns Post At).
Qed.
End QZD.

Module QiH.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qmn Qte Q6G QIw QZD Qkk QlP QeP Quz Qfi Qio Qa5 Qaq Qbf Qej QZ Qnq QHQ QgP Qjx QaH Qdj QdM QT QU QQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YeJc {F}(s:state 64 F)heap r(R:word 64->N->Prop):=
Yau r=32/\YaP s heap r/\Yav R r/\Yhc s(Yx r)(n2w 32*n2w 8)%w(fun l=>R l 24).



Lemma YeJd b len b' len'(a a':word 64):
YU b len b' len' ->YB b len a ->YB b' len' a' ->a<>a'.
Proof. unfold YU,YB;intros Ap C C' ->;lia. Qed.

Lemma regions_kept {F}(s t:state 64 F)heap stop R out:
Y6g s heap R out ->Yo t stop ->aligned 3 stop ->w2n heap<=w2n stop<=w2n Yz ->
(forall b len a,R b len ->YB b len a ->memory t a=memory s a) ->Y6g t stop R out.
Proof.
intros(Below&Data&Disj&Formed&Ro&_&_&_)Ht At Bound Keep.
pose proof(w2n_lt Yz)as HL;change(dimword 64)with 18446744073709551616 in HL.
split;[intros b len H;destruct(Below b len H);lia|split;[exact(YeJU s t out R heap Below Data Keep)|]].
split;[exact Disj|split;[|split;[exact Ro|split;[exact Ht|split;[exact At|lia]]]]].
intros l Rl;destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3).
assert(Room:w2n l+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(YeJX s t out l d u c Room);[|exact Sl].
intros off In;exact(Keep l 24 _ Rl(YeJY l off In Room)).
Qed.

 
Lemma YeJe {F}(s:state 64 F)hp r bits owns:
bits=(n2w(Yau r)*n2w 8)%w ->YaP s hp r ->Yhc s(Yx r)bits owns ->Ysv s(Yx r)owns.
Proof.
intros -> (Ready& [Empty|(pos&next&live&tag&slots&root&P&Row)])Owned;[left;exact Empty|right].
pose proof(YeJH s r pos next live tag slots root _ owns Row Owned)as Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound& (Index&_) &_).
pose proof Lay as(_&_&_&_&_&Len&_&_&Ns&_).
pose proof Index as(_&_&_&_&_&_&Root& (Ordered&Top&_) &_).
exists(n2w(Yau r)),(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact Len|split;[exact Ns|split;[exact Root|split;[exact Ordered|split;[exact Top|split]]]]].
- intros i Li E;pose proof(Bound i Li)as B;rewrite E in B;change(0<0<w2n next)in B;lia.
- intros i v Li Ti Val;apply(Alloc i v(Bound i Li));[|exact Val].
destruct(Ordered i Li)as((Tg&_) &_);unfold Yfq in*;rewrite Tg,Ti;reflexivity.
Qed.

 
Lemma YWo {F}(s t:state 64 F)hp r bits owns:
YaP s hp r ->memaddrs t=memaddrs s ->
(forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
Yhc s(Yx r)bits owns ->Yhc t(Yx r)bits owns.
Proof.
intros((_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&Head&_&_&Nx&_)) &_)Dom Same(ns0&nx0&S40&S64&Rows).
pose proof Lay as((TR&NR&OR) &_&_&_&_&_&_&_&Ns&_).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
pose proof(w2n_lt Yz)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yz)with 2952790016 in OR.
assert(E40:ns0=array_nodes(table_arrays_at r))by(destruct Ns as[_ N];destruct S40 as[_ A];unfold Yj in*;rewrite N in A;injection A as<-;reflexivity).
assert(E64:nx0=next)by(destruct H64 as[_ N];destruct S64 as[_ A];unfold Yj in*;rewrite N in A;injection A as<-;reflexivity).
subst ns0 nx0.
assert(Hdr:forall off(x:word 64),off+8<=88 ->Yan s(Yx r)off x ->Yan t(Yx r)off x).
{ intros off x O[D G];split;[rewrite Dom;exact D|unfold Yj in*;rewrite Same with(b:=Yx r)(len:=88);[exact G|unfold YZ,YJQ,YtE;left;split;reflexivity|]].
unfold YB;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists(array_nodes(table_arrays_at r)),next;split;[exact(Hdr 40 _ ltac:(lia)Ns)|split;[exact(Hdr 64 next ltac:(lia)H64)|]].
intros i v I Tag Val;change(0<w2n next<=YcZ(table_arrays_at r))in Nx.
set(ns:=array_nodes(table_arrays_at r))in*;set(cap:=YcZ(table_arrays_at r))in*.
assert(Ib:w2n i<=cap)by lia.
assert(Room:w2n ns+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Cell:forall o,o+8<=32 ->memory t(YbO ns i(n2w o))=memory s(YbO ns i(n2w o))).
{ intros o O8;assert(Ow:w2n(n2w o:word 64)=o)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(o<18446744073709551616);lia]).
apply Same with(b:=ns)(len:=(cap+1)*32);[unfold YZ,YJQ,YtE;right;right;left;split;reflexivity|].
unfold YB;rewrite(Yq7 ns i(n2w o)cap Room Ib)by lia;rewrite Ow;lia. }
unfold Yfq in Tag,Val;rewrite Cell in Tag,Val by lia;exact(Rows i v I Tag Val).
Qed.

Lemma YeJf {F}(s:state 64 F)tab bits(owns owns':word 64->Prop):
(forall v,owns v ->owns' v) ->Yhc s tab bits owns ->Yhc s tab bits owns'.
Proof. intros W(ns&nx&A&B&Rows);exists ns,nx;split;[exact A|split;[exact B|intros i v I T V;exact(W _(Rows i v I T V))]]. Qed.

 
Lemma YiI {F}(s:state 64 F)hp r c k:YaP s hp r ->YZ r c k ->w2n c+k<=w2n hp.
Proof.
intros((_&_&Wide& (_&_&_&_&End&pos&next&live&slots&Lay&_)) &_)Seg.
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YZ,YJQ,YtE in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qas.table_stride in*;lia.
Qed.

 
Lemma YeJg {F}(s t:state 64 F)heap stop r(R R':word 64->N->Prop):
YeJc s heap r R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
YeJc t stop r R'.
Proof.
intros(B32&Row&Apart&Owned)Le Dom Be Keep Ext Mono.
assert(Same:forall c k a,YZ r c k ->YB c k a ->memory t a=memory s a).
{ intros c k a Seg Ca;pose proof(YiI s heap r c k Row Seg)as Below.
apply Keep;[|unfold YB in Ca;lia].
intros b len Rb;exact(YeJN b len c k a(Apart b len c k Rb Seg)(proj1 Ca)(proj2 Ca)). }
split;[exact B32|split;[exact(YqI t heap stop r(Yep s t heap r Row Dom Be Same)Le)|split]].
- intros b len c k R'b Seg;destruct(Ext b len R'b)as[Rb|High];[exact(Apart b len c k Rb Seg)|].
pose proof(YiI s heap r c k Row Seg);right;lia.
- exact(YeJf t _ _ _ _ Mono(YWo s t heap r _ _ Row Dom Same Owned)).
Qed.

 



 



 
End QiH.

Module Qawd.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.
Definition Yxu {F}(s:state 64 F)log count outer prior:=
forall i,w2n i<count ->Yj s(YgQ log i)0=Word(Yx outer) ->
Yj s(YgQ log i)16<>Word(n2w 0) ->
exists ptr,Yj s(YgQ log i)24=Word ptr/\Yf1 prior ptr.


Lemma YeJh {F}(s:state 64 F)log count outer prior row sources:
Yxu s log count outer prior ->Yx row=Yx outer ->
(forall ptr,Yf1 prior ptr ->Yf1 sources ptr) ->
Yxu s log count row sources.
Proof.
intros Old Id Grow i In T Flag;rewrite Id in T;destruct(Old i In T Flag)as(ptr&V&Own);exists ptr;auto.
Qed.
Theorem YeJi {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret outer prior:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->w2n log+YJ<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
Yxu s log(w2n n)outer prior ->
(table=Word(Yx outer) ->Ye4g deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr/\Yf1 prior ptr) ->
reached root start(Ye4i deleting tail)s ->evaluate(Ye4i deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
Yxu z log(w2n n+1)outer prior.
Proof.
intros J N Room Fit T K O Past New At Run.
destruct(Ye4j root start s t deleting tail log n table copy flag old ret J N Room Fit T K O At Run)
as(z&fin&Next&Eval&Exit&_& (Target&_&Present&Value) &Keep).
exists z,fin;refine(conj Next(conj Eval(conj Exit _))).
intros i Below Tab Has;destruct(N.lt_ge_cases(w2n i)(w2n n))as[L|H].
- rewrite(Keep i 0 L ltac:(lia))in Tab;rewrite(Keep i 16 L ltac:(lia))in Has;rewrite(Keep i 24 L ltac:(lia)).
exact(Past i L Tab Has).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i.
destruct(New ltac:(congruence)ltac:(congruence))as(ptr&V&Own);exists ptr;split;[congruence|exact Own].
Qed.
Import Quz Qmn QF2 QiH Qcp.
Theorem YeJj {F}(en z:state 64 F)hp outer prior tab addr oldflag oldvalue deleting:
code en=Yi ->Ya en(strlit "t")tab ->Ya en(strlit "key")addr ->
YaP en hp outer ->Yhc en(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior) ->
evaluate(Yh guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord oldflag;ValWord oldvalue])),z) ->
(deleting=true ->oldflag<>n2w 0) ->
Word tab=Word(Yx outer) ->Ye4g deleting(Word oldflag)<>Word(n2w 0) ->
exists ptr,Word oldvalue=Word ptr/\Yf1 prior ptr.
Proof.
intros C T K Row Owned Get Guard Id Nonzero;injection Id as ->.
destruct(YLz en z _ Get)as[Missing|(u&x&_&_&Found)].
- injection Missing as F0 V0;subst oldflag;destruct deleting;[exfalso;exact(Guard eq_refl eq_refl)|exfalso;exact(Nonzero eq_refl)].
- injection Found as F1 V1;subst oldflag;exists oldvalue;split;[reflexivity|].
exact(YND en z(Yx outer)addr oldvalue _ C T K(YeJe en hp outer _ _ eq_refl Row Owned)Get).
Qed.
End Qawd.

Module QMO.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeJk off:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "r");Const(n2w off)]).
Definition YeJl:=Cmp asm.NotEqual(YeJk 16)(Const(n2w 0)).
Definition YeJm:=[Var Local(strlit "t");Var Local(strlit "key");YeJk 24].
Definition YeJn:=Call(Some(None,None))(strlit "htab_set")YeJm.


Lemma YeJo {F}(s:state 64 F)r off x:
Ya s(strlit "r")r ->eval s(YeJk off)=Some x ->x=Val(Yj s r off).
Proof.
intros R E;cbn[YeJk eval extra.OPT_MMAP]in E;rewrite R in E.
change(mem_load One(r+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some x)in E.
rewrite(proj1 WORD_ADD_0)in E;cbn[mem_load mem_load_f]in E;destruct(classical_dec _)in E;[now injection E|discriminate E].
Qed.
Theorem YeJp {F}(s:state 64 F)log count i outer prior test bd ls rt:
code s=Yi ->w2n i<count ->Yxu s log count outer prior ->
Ya s(strlit "r")(YgQ log i) ->Ya s(strlit "t")(Yx outer) ->
Yj s(YgQ log i)0=Word(Yx outer) ->
eval s YeJl=Some(ValWord test) ->test<>n2w 0 ->
QJ.entry_call s(strlit "htab_set")YeJm bd ls rt ->
let en:=set_locals ls(dec_clock s)in bd=Yh guestFn_htab_set/\Ya en(strlit "t")(Yx outer) /\
exists ptr,Ya en(strlit "value")ptr/\Yf1 prior ptr.
Proof.
intros C Below Hist R T Target Guard Live(vs&Args&Lookup&Clock).
assert(Flag:Yj s(YgQ log i)16<>Word(n2w 0)).
{ intro Zero;change(eval s(Cmp asm.NotEqual(YeJk 16)(Const(n2w 0)))=Some(ValWord test))in Guard.
cbn[eval]in Guard;fold(eval s(YeJk 16))in Guard.
destruct(eval s(YeJk 16))as[x|]eqn:E in Guard;[|discriminate Guard].
rewrite(YeJo s _ _ x R E),Zero in Guard;injection Guard as<-;apply Live;reflexivity. }
destruct(Hist i Below Target Flag)as(ptr&Old&Own).
unfold YeJm in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite T in Args.
destruct(eval s(Var Local(strlit "key")))as[k|]eqn:K in Args;destruct(eval s(YeJk 24))as[v|]eqn:E in Args;try discriminate Args.
rewrite(YeJo s _ _ v R E),Old in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
split;[reflexivity|split;[reflexivity|exists ptr;split;[reflexivity|exact Own]]].
Qed.
End QMO.

Module QIV.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMO QkU QaD Qa0 Qac.
Definition YeJq:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Definition YeJr:=If YeJl YeJn YeJq.
Definition undo_key:=Dec(strlit "key")One(YeJk 8)YeJr.
Definition YeJs:=Dec(strlit "t")One(panLang.Load One(Var Local(strlit "r")))undo_key.
Definition YeJt:=Dec(strlit "r")One Yd4G YeJs.
Lemma YeJu:journal_body=Seq(Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]))YeJt.
Proof. reflexivity. Qed.
Theorem YeJv {F}(s t:state 64 F)log n:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
let i:=(n-n2w 1)%w in let slot:=YgQ log i in
exists en fin,w2n i+1=w2n n/\Ya en(strlit "r")slot/\
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yj s slot 8)) /\
memory en=memory s/\code en=code s/\Yl en=Yl(set_global journal_key(ValWord i)s) /\globals en=globals s|+(journal_key,ValWord i) /\
reached journal_body s YeJr en/\evaluate(YeJr,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros J N Pos Run;cbn zeta;rewrite YeJu in Run.
destruct(Ya4 _ _ _ _ Run)as(mid&Dec&Tail).
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-|discriminate Dec].
set(i:=(n-n2w 1)%w)in*;set(u:=set_global journal_key(ValWord i)s)in*.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdU _ _ _ _ _ _ Tail)as(r&after&Er&Tr& ->);rewrite(Yd4I u log i Ju Nu)in Er;injection Er as<-.
set(slot:=YgQ log i)in*;set(a:=set_var(strlit "r")(ValWord slot)u)in*.
destruct(YdU _ _ _ _ _ _ Tr)as(tab&endtab&Et&Tt& ->).
assert(R:Ya a(strlit "r")slot)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as<-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in*.
destruct(YdU _ _ _ _ _ _ Tt)as(key&fin&Ek&Tk& ->).
assert(Rb:Ya b(strlit "r")slot)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(YeJo b slot 8 key Rb Ek)in Tk.
exists(set_var(strlit "key")(Val(Yj b slot 8))b),fin.
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold Yj;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite YeJu;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(Yd4I u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite<-(YeJo b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End QIV.

Module Qawe.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QIV QMO QkU Qac Qay Qdb.
Theorem YeJw {F}(s t:state 64 F)log n outer prior key:
code s=Yi ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->Yxu s log(w2n n)outer prior ->
let slot:=YgQ log(n-n2w 1)%w in
Yj s slot 0=Word(Yx outer) ->Yj s slot 8=Word key ->
evaluate(journal_body,s)=(None,t) ->
exists en fin rv,Ya en(strlit "t")(Yx outer) /\Ya en(strlit "key")key/\Yl en=Yl(set_global journal_key(ValWord(n-n2w 1)%w)s) /\Yl t=Yl fin/\
((reached journal_body s(Yh guestFn_htab_del)en/\evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/
(reached journal_body s(Yh guestFn_htab_set)en/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
exists ptr,Yj s slot 24=Word ptr/\Ya en(strlit "value")ptr/\Yf1 prior ptr)).
Proof.
intros C J N Pos Past slot Tab Key Run.
destruct(YeJv s t log n J N Pos Run)as(st&last&Below&R&T&K&Mem&Code&Initial&G&At&Choice&Exit).
fold slot in R,T,K;rewrite Tab in T;rewrite Key in K.
rewrite evaluate_eqn in Choice;cbn[YeJr evaluate_body]in Choice;destruct(eval st YeJl)as[[[test]| |]|]eqn:Guard in Choice;try discriminate Choice.
pose proof(branch_run YeJl YeJn YeJq st test Guard)as Branch.
destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(YbC _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_set")YeJm body ls rt)by(exists vs;exact(conj Args(conj Look(YkC _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
assert(History:Yxu st log(w2n n)outer prior)by(unfold Yxu,Yj;rewrite Mem;exact Past).
assert(Tgt:Yj st slot 0=Word(Yx outer))by(unfold Yj;rewrite Mem;exact Tab).
apply Bool.negb_true_iff in Flag;assert(Live:test<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(YeJp st log(w2n n)(n-n2w 1)%w outer prior test body ls rt ltac:(congruence)ltac:(lia)History R T Tgt Guard Live Enter)as(-> &Targ&ptr&V&Own).
unfold YeJm in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;
change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(YeJk 24))as[v|]eqn:Loaded in Args;[|discriminate Args];rewrite(YeJo st slot 24 v R Loaded)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj Targ(conj _(conj Initial(conj Exit(or_intror(conj Site(conj Ev(ex_intro _ ptr(conj _(conj V Own))))))))));[reflexivity|].
change(Some(Val(Yj st slot 24))=Some(ValWord ptr))in V;unfold Yj in V;rewrite Mem in V;now injection V.
- destruct(YbC _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(YkC _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj _(conj _(conj Initial(conj Exit(or_introl(conj Site Ev))))));reflexivity.
Qed.
End Qawe.

Module Q0I.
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
Import Parameters SourceSemantics.
Import alignment.
Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX.

Import QsC QarM Qawa QFT QarI Qf0 Qtv QvF.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition YeJx:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)])
(Call(Some(None,None))(strlit "htab_set")[loc "t";loc "slot";loc "l"]).
Definition YeJy:prog 64:=Assign Local(strlit "l")(RField 1(loc "m")).
Definition YeJz:prog 64:=If(Cmp Equal(RField 0(loc "m"))(Const(n2w 0)))YeJx YeJy.
Definition YeK0:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]
(Seq(Store(Op Add[loc "e";Const(n2w 8)])(loc "new_value"))(panLang.Return(Const(n2w 0)))).
Definition YT3:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[loc "t";loc "slot"]
(Dec(strlit "l")One(Const(n2w 0))(Seq YeJz YeK0)).
Example write_body_shape:Yh guestFn_add_storage_write=
DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Dec(strlit "t")One(panLang.Load One(Op Add[loc "ad";Const(n2w 0)]))YT3).
Proof. vm_compute;reflexivity. Qed.

Lemma inv_frame {F}(s t:state 64 F)heap tab R out:
Yl t=Yl s ->YeJW s heap tab R out ->YeJW t heap tab R out.
Proof. intros Fr I;change(YeJW(Yl t)heap tab R out);rewrite Fr;exact I. Qed.

Lemma Yor {F}(s:state 64 F)x v k:k<>x ->FLOOKUP(locals(set_var x v s))k=FLOOKUP(locals s)k.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YxK {F}(s:state 64 F)x v:FLOOKUP(locals(set_var x v s))x=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.

Example new_decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)).
Proof. vm_compute;reflexivity. Qed.
Example YeK1:FLOOKUP Yi(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Example upsert_decl:FLOOKUP Yi(strlit "lst_upsert_idx")=
Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)).
Proof. vm_compute;reflexivity. Qed.




 






 



 
End Q0I.

Module Qawf.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Open Scope N_scope.
Local Opaque evaluate Yi.


 
Definition remove_guard:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition YeK2:prog 64:=If(Cmp Equal(panLang.Load One(Op Add[RField 1(Var Local(strlit "sl"));Const(n2w 8)]))(Const(n2w 0)))
(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "slot")])panLang.Skip.
Definition YeK3:prog 64:=Call(Some(None,None))(strlit "bal_list_remove_idx")[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")].
Definition YeK4:prog 64:=DecCall(strlit "sl")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")]
(Seq remove_guard(Seq YeK3(Seq YeK2(panLang.Return(Const(n2w 0)))))).


Example remove_decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=
Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)).
Proof. vm_compute;reflexivity. Qed.
Example del_decl:exists ps,FLOOKUP Yi(strlit "htab_del")=Some(ps,(Yh guestFn_htab_del,One)) /\
ps=[(strlit "t",One);(strlit "key",One)].
Proof. eexists;split;[vm_compute;reflexivity|reflexivity]. Qed.

Lemma YeK5 {F}(s t:state 64 F)e:evaluate(panLang.Return e,s)<>(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];discriminate. Qed.
Lemma YeK6 {F}(s t:state 64 F)e r:evaluate(panLang.Return e,s)=(r,t) ->Yl t=Yl s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];intro E;injection E as _<-;reflexivity. Qed.
End Qawf.

Module QPP.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YeK7 {F}(s:state 64 F)heap(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):=
(forall rec r,rows rec r ->memory s rec=Word(Yx r) /\memaddrs s rec/\YeJc s heap r R/\
outside_regions R rec/\88<=w2n rec/\w2n rec+24<=w2n heap) /\
(forall rec r rec' r',rows rec r ->rows rec' r' ->(forall c k,YZ r c k ->YU rec' 24 c k) /\
(Yx r=Yx r' ->rec=rec' /\r=r') /\(Yx r<>Yx r' ->Yav(YZ r')r)).
Definition YeK8 {F}(s:state 64 F)heap rows R out:=YeK7 s heap rows R/\Y6g s heap R out.
Definition Y3G(rows:word 64->table_instance->Prop)rec0 r1:word 64->table_instance->Prop:=
fun rec r=>(rec<>rec0/\rows rec r) \/(rec=rec0/\r=r1).

Lemma YBL {F}(s:state 64 F)hp r c k:
YaP s hp r ->YZ r c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YiI s hp r c k Row Seg)as B.
destruct Row as((Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)) &_).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YZ,YJQ,YtE in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcZ,Qas.table_stride in*;nia.
Qed.

Lemma YeK9 {F}(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):
YeK7 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
YeK7 t stop rows R'.
Proof.
intros(Rows&Pairs)Le Dom Be Keep Ext Mono;split;[|exact Pairs].
intros rec r H;destruct(Rows rec r H)as(G&Ma&St&Out&B1&B2).
split;[rewrite Keep by(first[exact Out|lia]);exact G|split;[rewrite Dom;exact Ma|split;[exact(YeJg s t heap stop r R R' St Le Dom Be Keep Ext Mono)|]]].
split;[|lia].
intros b len R'b;destruct(Ext b len R'b)as[Rb|High];[exact(Out b len Rb)|left;lia].
Qed.

 
Lemma YeKA {F}(s t:state 64 F)heap stop rows R rec0 r0 r1:
let a0:=table_arrays_at r0 in
YeK7 s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
YnB base bytes(Yx r0)(array_keys a0)(array_nodes a0)(array_order a0)(YcZ a0)(Qas.table_stride r0) ->
YB base bytes x ->memory t x=memory s x) ->
YeJc t stop r1 R ->Yx r1=Yx r0 ->
(forall c k,YZ r1 c k ->YZ r0 c k \/w2n heap<=w2n c) ->
YeK7 t stop(Y3G rows rec0 r1)R.
Proof.
intros a0(Rows&Pairs)H0 Le Dom Be Frame St1 Addr Segs.
destruct(Rows rec0 r0 H0)as(G0&M0& (_&Row0&_) &_&_&_).
assert(RecKeep:forall rec r,rows rec r ->memory t rec=memory s rec).
{ intros rec r H;destruct(Rows rec r H)as(_&_&_&_&B1&B2).
apply(Frame rec 24 rec B1 ltac:(lia)B2);[|unfold YB;lia].
apply(proj1(Yfg(fun b n=>b=rec/\n=24)r0));[|split;reflexivity].
intros b n c k(-> & ->)Seg;exact(proj1(Pairs rec0 r0 rec r H0 H)c k Seg). }
split.
- intros rec r[(Ne&H)|(-> & ->)].
+destruct(Rows rec r H)as(G&Ma& (B32&Row&Ap&Ow) &Out&B1&B2).
assert(Na:Yx r0<>Yx r)by(intro E;destruct(proj1(proj2(Pairs rec0 r0 rec r H0 H))E)as(E1&_);exact(Ne(eq_sym E1))).
assert(Same:forall c k x,YZ r c k ->YB c k x ->memory t x=memory s x).
{ intros c k x Seg Cx;destruct(YBL s heap r c k Row Seg)as(C1&C2&C3).
apply(Frame c k x C1 C2 C3);[|exact Cx].
exact(proj1(Yfg(YZ r)r0)(proj2(proj2(Pairs rec0 r0 rec r H0 H))Na)c k Seg). }
split;[rewrite(RecKeep rec r H);exact G|split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]]].
split;[exact B32|split;[exact(YqI t heap stop r(Yep s t heap r Row Dom Be Same)Le)|split;[exact Ap|]]].
exact(YWo s t heap r _ _ Row Dom Same Ow).
+destruct(Rows rec0 r0 H0)as(_&_&_&Out&B1&B2).
split;[rewrite(RecKeep rec0 r0 H0),G0,Addr;reflexivity|split;[rewrite Dom;exact M0|split;[exact St1|split;[exact Out|lia]]]].
- assert(Hi:forall rec r c k,rows rec r ->YZ r c k ->w2n c+k<=w2n heap).
{ intros rec r c k H Seg;destruct(Rows rec r H)as(_&_& (_&Row&_) &_);exact(proj2(proj2(YBL s heap r c k Row Seg))). }
assert(Rb:forall rec r,rows rec r ->w2n rec+24<=w2n heap)by(intros rec r H;destruct(Rows rec r H)as(_&_&_&_&_&B);exact B).
intros rec r rec' r'[(Ne&H)|(-> & ->)][(Ne' &H')|(-> & ->)].
+exact(Pairs rec r rec' r' H H').
+destruct(Pairs rec r rec0 r0 H H0)as(P1&P2&P3).
split;[exact P1|split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1&_);contradiction|]].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs b n Sb)as[S0|High];[exact(P3 Na b n c k S0 Sc)|].
pose proof(Hi rec r c k H Sc);right;lia.
+destruct(Pairs rec0 r0 rec' r' H0 H')as(P1&P2&P3).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec' r' H');left;lia]|].
split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1&_);exfalso;exact(Ne'(eq_sym E1))|].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs c k Sc)as[S0|High];[exact(P3 Na b n c k Sb S0)|].
pose proof(Hi rec' r' b n H' Sb);left;lia.
+destruct(Pairs rec0 r0 rec0 r0 H0 H0)as(P1&_&_).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec0 r0 H0);left;lia]|].
split;[intros _;split;reflexivity|intros Na;contradiction].
Qed.

Lemma YeKB {F}(s:state 64 F)heap rows R rec r r':
YeK7 s heap rows R ->rows rec r ->rows rec r' ->r=r'.
Proof.
intros(Rows&Pairs)H H';destruct(Rows rec r H)as(G&_);destruct(Rows rec r' H')as(G' &_).
rewrite G in G';injection G' as E;exact(proj2(proj1(proj2(Pairs rec r rec r' H H'))E)).
Qed.
Lemma YeKC {F}(s:state 64 F)heap rows rows' R:
(forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->YeK7 s heap rows R ->YeK7 s heap rows' R.
Proof.
intros A B(Rows&Pairs);split;[intros rec r H;exact(Rows rec r(A _ _ H))|intros rec r rec' r' H H';exact(Pairs rec r rec' r'(A _ _ H)(A _ _ H'))].
Qed.


Lemma YeKD {F}(s t:state 64 F)heap rows R out:
Yl t=Yl s ->YeK8 s heap rows R out ->YeK8 t heap rows R out.
Proof.
intros Fr((Rows&Pairs) &Reg);split;[split;[|exact Pairs]|change(Y6g(Yl t)heap R out);rewrite Fr;exact Reg].
intros rec r H;destruct(Rows rec r H)as(G&Ma& (B&Row&Ap&Ow) &Rest).
split;[change(memory(Yl t)rec=Word(Yx r));rewrite Fr;exact G|split;[change(memaddrs(Yl t)rec);rewrite Fr;exact Ma|split;[|exact Rest]]].
split;[exact B|split;[exact(Yh3 s t heap r Fr Row)|split;[exact Ap|]]].
change(Yhc(Yl t)(Yx r)(n2w 32*n2w 8)%w(fun l=>R l 24));rewrite Fr;exact Ow.
Qed.

 









Example remove_body_exact:Yh guestFn_remove_storage_write=
DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip)
(Dec(strlit "t")One(panLang.Load One(Op Add[RField 1(Var Local(strlit "m"));Const(n2w 0)]))YeK4)).
Proof. vm_compute;reflexivity. Qed.

 
End QPP.

Module Qawg.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf QPP Qoh Qib Qdo QaS QpK Qte.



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
Import Parameters.
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak Qad QgT QZ Qae QaG QaK QaZ Qay QaD Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs QdM Qlw QiG Qm4 QuW Qw4 Qej Qec QaH QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Qjx Q2V QIX Q2F QgP Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX Qfi QSI QsT QSf Qa5 Qas QTf QaI QlP QTb QgD QaA Qbb QQc QTq QSV QB7 Qkk QHQ Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL QBI Ql2.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YeKE tab keys nodes order cap stride key size:
YlW tab nodes order cap ->YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j)in(YvA a keys((cap+1)*stride) /\YvA a tab 88) /\
YbY1 tab nodes cap a/\forall pos,w2n pos<=cap ->a<>Yfl order pos.
Proof.
intros(Header&Room&Lim)(_&Q)Fit j J a.
destruct(Q a(ex_intro _ j(conj J eq_refl)))as(OH&OK&ON&OO).
split;[exact(conj OK OH)|split;[split|]].
- intros off O Eq;rewrite Eq in OH;unfold YvA in OH;rewrite Yq in OH by(pose proof(w2n_lt nodes);lia);lia.
- intros idx off Bd O Eq;rewrite Eq in ON;unfold YvA in ON.
assert(Ow:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yq7 nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)Bd ltac:(lia))in ON;lia.
- intros pos Pos Eq;rewrite Eq in OO;unfold YvA in OO;rewrite(YMy _ _ _ Lim Pos)in OO;lia.
Qed.
Lemma YeKF(a keys idx:word 64)stride size cap:
YvA a keys((cap+1)*stride) ->w2n idx<=cap ->size<=stride ->
w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a.
Proof. unfold YvA;intros[L|H]I W;[left;nia|right;nia]. Qed.

Lemma YeKG {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:
code s=Yi ->Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w ->Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->
evaluate(Y7v,s)=(None,t) ->
locals t=locals s/\ (forall off,off+8<=88 ->Yj t tab off=Yj s tab off) /\
(forall a,w2n a+8<=w2n keys+idx*stride \/w2n keys+idx*stride+size<=w2n a ->memory t a=memory s a) /\
Qc9.YbL s Y7v(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YZm=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YZm;cbn[eval extra.OPT_MMAP];rewrite(Ydg _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YZm(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yq by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof(YaZA s YZm(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
Lemma YeKH {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a ->~YUF nodes idx a ->a<>Yfl order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YeKG two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YbXk u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
Lemma YeKI {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a ->~YUF nodes next a ->a<>Yfl order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YeKH pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp
(YXG pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.
Theorem YeKJ {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->YcT t key d=YcT s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YeKE _ _ _ _ _ _ _ _(proj1 Layout)Above Fit j J)as((KO&_) & (Header&Nodes) &Ord).
pose proof Layout as(_&_&_&_&Wd&_).
pose proof(YeKF _ keys next stride size cap KO Next Wd)as Lo.
pose proof(YeKI _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run)as Frame.
unfold YcT;fold j;f_equal;apply(YbY3 _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off&In&Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
Lemma YeKK tab keys nodes order cap stride key size j:
YlW tab nodes order cap ->YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->j<size ->
Yd6P tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(YeKE tab keys nodes order cap stride key size R S Fit j J)as((_&Loc) &Away&_).
split;[exact Away|intro E;rewrite E in Loc;unfold YvA in Loc;rewrite Yq in Loc by(destruct R as(Floor&_);pose proof(w2n_lt nodes);lia);lia].
Qed.

Theorem YeKL {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->Ydf s tab nl frontier cap stride ->nl<>n2w 0 ->YkI s nodes nl 0 successor ->
YIM s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
YSs t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzq by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj2(proj1(YeKE tab keys nodes order cap stride key size Ranges Above SR j J)))as Where.
rewrite Eq in Where;unfold YvA in Where;rewrite Yq in Where by(pose proof(w2n_lt keys);destruct Ranges as(Floor&_);lia);lia. }
pose proof(Yd6M s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run)as Copy.
destruct(Yd69 s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YIM t nodes root bits cap live tag).
{ apply(YZX s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ykd;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcT t(stored i)q=YcT s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbbP s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
assert(Qsame:YcT t key d=YcT s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YeKE tab keys nodes order cap stride key size Ranges Above SR j J)as((Loc&_) & (Hdr&Node) &Ord).
unfold YcT;fold j;f_equal;apply(YbY3 _ _ _ _ _ Run).
apply(Yd6N s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
exact(YeKF _ keys nl stride size cap Loc B Width).
- intros(off&In&Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybat s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.

Theorem YeKM {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->Ydf s tab(n2w 0)nl cap stride ->
YIM s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
YSs t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzq by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
pose proof(YbbW s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(YeKE tab keys nodes order cap stride key size Ranges Above SR j J)))64);lia)
M T V Head B Pos Lay Run)as Copy.
destruct(YbZE s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YIM t nodes root bits cap live tag).
{ apply(YZX s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ykd;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcT t(stored i)q=YcT s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbbP s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(YeKJ s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybat s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.

Theorem YeKN {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YbbU s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->
YcT s key d=Some side ->YcT s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->YcT s(stored nl)q=YcT s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->YcT s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size(pos+n2w 1)%w cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored(Layout& (Root&Tree&TL&Back&Entries) &Parent&TI&D8&D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(Ykd s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(YbZW s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&_&Bounds&_);pose proof Done as(_&_&_&_&_&_&_& (NewTree&_) &_).
pose proof Ranges as(Hdr&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(V&_)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> &_)|(V&_)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->Yk7 s nodes p n)by(intro V;destruct Parent as[(Z&_)|(_&_&H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YbY1 tab nodes cap(Ybbg(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzq;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply Yzq;pose proof(w2n_lt nodes);nia).
change(YbY1 tab nodes cap(byte_align(byte_offset(stored i)j)));apply(YbY2 _ _ _ _ _ Ranges);lia. }
assert(Away:YbY1 tab nodes cap(Ybbg key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(YeKE tab keys nodes order cap stride key size Ranges Above SR(w2n d/8)B))). }
split;[exact Done|rewrite<-word_mul_n2w;exact(Ybbx s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.

Theorem YeKO {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzx s tab ni size stride keys nodes order count cap ->YIR s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YSs s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
YDT s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbO nodes ni(n2w off))).
{ intros off Test;apply(YbZD entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(YbXi entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzx pre tab ni size stride keys nodes order count cap)by exact(YacE s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbbU pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YbY4 entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->YcT pre(stored i)q=YcT s(stored i)q).
{ intros i q B Q;change(YcT pre)with(YcT z);unfold YcT;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzq;pose proof(w2n_lt nodes);nia).
apply(YbY2 _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzq by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ykd;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbbP s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybat pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored).
apply(YeKN pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(YcT z key d=Some side);unfold YcT;rewrite Bytes;[exact Query|apply(proj1(proj2(YeKE tab keys nodes order cap stride key size Ranges Above SR(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(YcT pre(stored nl)q=YcT pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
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

Theorem YeKP {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzx s tab ni size stride keys nodes order count cap ->YIR s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YSs s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
Yan s tab 72 ni ->YkI s nodes ni 0 successor ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Link Code Bit T L N P K Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbO nodes ni(n2w off))).
{ intros off Test;destruct(Yd26 entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_&Dom&_);apply Dom;cbn[List.In];intuition congruence. }
destruct(Yd27 entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzx pre tab ni size stride keys nodes order count cap)by exact(YacE s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbbU pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(Yd6S entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->YcT pre(stored i)q=YcT s(stored i)q).
{ intros i q B Q;change(YcT pre)with(YcT z);unfold YcT;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzq;pose proof(w2n_lt nodes);nia).
apply(Yd6Q _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzq by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ykd;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbbP s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybat pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored).
apply(YeKN pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(YcT z key d=Some side);unfold YcT;rewrite Bytes;[exact Query|apply(YeKK tab keys nodes order cap stride key size(w2n d/8)Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(YcT pre(stored nl)q=YcT pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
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

Theorem YeKQ {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzx s tab ni size stride keys nodes order count cap ->YIR s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YSs s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(YDT s tab ni(n2w cap) \/(Yan s tab 72 ni/\exists successor,YkI s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head&succ&Next)].
- exact(YeKO s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(YeKP s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.

Theorem YeKR {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWd entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZE entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDT pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YIR pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZF entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YeKM entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored).
exact(YeKO pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YXG pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.

Theorem YeKS {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab next frontier cap stride ->YkI s nodes next 0 successor ->
((successor=n2w 0/\ni=frontier) \/(successor=ni/\exists tail,YkI s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored.
Proof.
intros count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yd5U entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd5V entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd69 entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDT pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkI pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YIR pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YeKL entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value(ValWord next)Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored).
exact(YeKQ pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YXG pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.

Theorem YeKT {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w((ni+n2w 1)%w)(Yj5 live ni frontier)(Ylb tag ni frontier d bits)[](YpI p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yz)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold Ytz in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(Ybc8 s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd2A s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(YeKR s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcTa t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold Ytz;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.

Theorem YeKU {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w(YRi frontier rest)(Yj5 live ni i)(Ylb tag ni i d bits)(tl rest)(YpI p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(Yd6K s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT&HT&PoolT&LinkedT&BalanceT&MaxT).
destruct(Yd6L s r pos frontier live tag i rest root Row)as(NxT&BoundT).
destruct Row as(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&Part&Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:YlW tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold Ytz in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrG rest=n2w 0/\ni=frontier) \/ (YrG rest=ni/\exists tail,YkI s ns ni 0 tail)) /\
w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YQ3;split.
+right;split;[reflexivity|exists(YrG rest);split;[exact JLink|exact(Yd6B s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(YeKS s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrG rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia)IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&PT&ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.

Theorem YeKV {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let i:=Yd6Y frontier slots in let ni:=Yd6Z frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live ni i)(Ylb tag ni i d bits)(tl(tl slots))(YpI p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(YeKT s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(YeKU s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.

Theorem YeKW {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let i:=Yd6Y frontier slots in let ni:=Yd6Z frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
YPa tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists p,Yrb t r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live ni i)(Ylb tag ni i d bits)(tl(tl slots))(YpI p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YJ6 s ns live tag stored(n2w(size*8)))in Parts;change(YOP s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaL s t Yjy ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 ns T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yrb u r pos frontier live tag slots root).
{ apply(YJi s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YCb u ns bits live tag stored n leaf d side)by(change(YCb(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Yk7 u ns)root d p n)by(change(insertion_parent live tag(Yk7(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:YcT u key d=Some side)by(change(YcT(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->YcT u key q=YcT u(stored leaf)q)by(change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(YeKV u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YJi fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
End Qawg.

Module Q7Q.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf QPP Qoh Qib Qdo QaS QpK Qte.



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
Import Parameters.
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak Qad QgT QZ Qae QaG QaK QaZ Qay QaD Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs QdM Qlw QiG Qm4 QuW Qw4 Qej Qec QaH QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Qjx Q2V QIX Q2F QgP Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX Qfi QSI QsT QSf Qa5 Qas QTf QaI QlP QTb QgD QaA Qbb QQc QTq QSV QB7 Qkk QHQ Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL QBI Ql2.

Import Qawg QawZ Q6G.

Import QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YeKX {F}(s t:state 64 F)r pos frontier live tag slots root w key leaf ret owns:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
YPa tab(array_keys a)nodes order cap(table_stride r)key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
YtG s nodes bits frontier owns ->YeJE t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Own Key Len Width Leaf Live Tag A Path Run Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&Links&Orders) &Parts&Prefix).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R&_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w' &fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrb pre r pos frontier live tag slots root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(ValWord w))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes))by exact(Ydg pre tab 40 nodes Tu ND NV).
assert(Lb:w2n leaf<=cap)by(pose proof(Before leaf Live);lia).
assert(Nb:w2n frontier<=cap+1)by lia.
pose proof(YeJ5 pre fin tab nodes order cap leaf w bits frontier owns ret R Lb Nb Read Iu Vu Own Up Alloc)as Af.
pose proof(proj1(Yd6e pre fin r pos frontier live tag slots root leaf(Word w)ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
assert(Lt:Yrb t r pos frontier live tag slots root).
{ apply(YJi fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post]. }
assert(At:YtG t nodes bits frontier owns)by(change(YtG(Yl t)nodes bits frontier owns);rewrite Frame;exact Af).
split;[left;exact Lt|exact(YeJG t r _ _ _ _ _ _ _ owns Lt At)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Kp:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(ValWord w))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Dp:Ya pre(strlit "d")d)by apply YaS.
assert(Ru:Yrb pre r pos frontier live tag slots root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
destruct(YeKW pre fin r pos frontier live tag slots root d(Word w)key side leaf ret Low Al Pos Ru Room Above SR M Tp Dp Vp Kp Cut Tag Side Opp Earlier Path New)as(p0&PostL).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
change(YJ6 s nodes live tag stored(n2w(size*8)))in Parts;rewrite<-word_mul_n2w in Parts;fold bits in Parts.
assert(Dist:YcT pre key d<>YcT pre(stored leaf)d)by(change(YcT s key d<>YcT s(stored leaf)d);rewrite Side,Opp;destruct side;discriminate).
destruct(YbaL pre fin Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top Dp Cut Kp Tag Parts
Dist Path(Ydg pre tab 40 nodes Tp ND NV)(Ydg pre tab 56 root Tp RD RV)New)
as(u&fin2& (n&p&I&L&P&Par&Strict&_) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Tp).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Dp).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(ValWord w))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Vp).
assert(Ru2:Yrb u r pos frontier live tag slots root).
{ apply(YJi s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(Yk7 u nodes)root d p n)by(change(insertion_parent live tag(Yk7(Yl u)nodes)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Au:YtG u nodes bits frontier owns)by(change(YtG(Yl u)nodes bits frontier owns);rewrite Fr;exact Alloc).
pose proof(YeJD u fin2 r pos frontier live tag slots root n p d w ret owns Low Al Pos Ru2 Room L Ju Strict Mu Tu Du Vu Own I P Tail Au)as Af.
assert(At:YtG t nodes bits(Yd6a frontier slots)owns).
{ change(YtG(Yl t)nodes bits(Yd6a frontier slots)owns);rewrite Frame,<-Final;exact Af. }
assert(Lt:Yrb t r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live(Yd6Z frontier slots)(Yd6Y frontier slots))
(Ylb tag(Yd6Z frontier slots)(Yd6Y frontier slots)d bits)(tl(tl slots))(YpI p0(Yd6Z frontier slots)root)).
{ apply(YJi fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact PostL]. }
split;[right;exists p0,d;exact Lt|exact(YeJG t r _ _ _ _ _ _ _ owns Lt At)].
Qed.

Theorem YeKY {F}(s t:state 64 F)r pos frontier live tag slots root w key ret owns:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
YPa tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YtG s nodes(n2w size*n2w 8)%w frontier owns ->
YeJE t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V Own K Width Run Alloc.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
assert(Rst:Yrb st0 r pos frontier live tag slots root)
by(apply(YJi s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row]).
assert(Mst:mapped st0)by exact(YQ _ entry _ _ Call M).
assert(Tst:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl).
assert(Vst:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w))by(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Kst:Ya st0(strlit "key")key)by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Lst:Ya st0(strlit "klen")(n2w size))by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Pst:lookup_path(YtN st0 nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf)
by(change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path).
assert(Ast:YtG st0 nodes(n2w size*n2w 8)%w frontier owns)
by(change(YtG(Yl st0)nodes(n2w size*n2w 8)%w frontier owns);rewrite F0;exact Alloc).
apply(YeJF last);[reflexivity|].
exact(YeKX st0 last r pos frontier live tag slots root w key leaf ret owns Low Al Pos Rst Room Above SR Mst Tst Vst Own Kst Lst Width L Valid Tag Adr Pst End Ast).
Qed.

Theorem YeKZ {F}(s t:state 64 F)hp r key w ret owns:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let bits:=(n2w size*n2w 8)%w in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(Qas.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Yhc s tab bits owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(QpK.relocated_row r hp nodes order)) /\
Yhc t tab bits owns.
Proof.
intros a tab size bits(Ready&Shape)Heap Al Lim Q M T K V Own Owned Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
pose proof(proj2(proj2 Q))as Sep.
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ split;[left;exact(proj2(Yd65 s t hp r(Word w)ret Ready Empty M T V Run))|].
exact(YeIz s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=YcZ a).
pose proof(YeJH s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- split;[exact(Yd68 s t hp r pos frontier live tag root key(Word w)ret Ready Pos Row Full Heap Al Lim Q M T K V Run)|].
exact(YeJ1 s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(YeKY s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as([Old|(p&d&New)] &Out).
+split;[left|exact Out].
split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+split;[left|exact Out].
pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Q7Q.

Module Qawh.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86.
Theorem YeKa {F}(s t:state 64 F)hp outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yx src) ->
Yau src=32 ->Yhc s(Yx outer)bits(Yf1 prior) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top row,(row=outer/\top=hp \/exists nodes order,row=relocated_row outer hp nodes order/\Yo t top/\aligned 3 top) /\
YaP t top row/\Yhc t(Yx row)bits(Yf1(src::prior)) /\YUD t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width(ns&next&N&End&Rows)Run.
assert(Old:Yhc s(Yx outer)bits(Yf1(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r&In&Ptr&Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:Yf1(src::prior)(Yx src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Empty|Key].
{ destruct(Yd65 s t hp outer(Word(Yx src))ret(proj1 Ready)Empty M T V Run)as(_&R).
pose proof(YeIz s t hp outer _ ret _(proj1 Ready)Empty M T V New Old Run)as Post.
exists hp,outer;exact(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post(YeJI t hp outer _ R Post)))). }
destruct(YeKZ s t hp outer key(Yx src)ret(Yf1(src::prior))
Ready H Al Fit Key M T K V New Old Run)as([R|(nodes&order&top&P&A&R)] &Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(YeJI t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(YeJI t top _ _ R Post).
Qed.
Theorem YeKb {F}(s t:state 64 F)hp outer sources ret:
let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yhc s(Yx outer)bits(Yf1 sources) ->
code s=Yi ->Ya s(strlit "t")(Yx outer) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YaP t hp outer/\Yhc t(Yx outer)bits(Yf1 sources) /\YUD t outer sources.
Proof.
intros bits Row Values C T Run;destruct(YeJb s t hp outer ret _ Row Values C T Run)as(R&V).
exact(conj R(conj V(YeJI t hp outer sources R V))).
Qed.
End Qawh.

Module QFk.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6.
Definition YeKc target query val:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local target;Var Local query;Var Local val].
Lemma YeKd {F}(s t:state 64 F)r value key target query val:
mapped s ->Ya s target(Yx r) ->Ya s query key ->Ya s val value ->
evaluate(YeKc target query val,s)=(None,t) ->
exists en fin rv,Yl en=Yl s/\Yl t=Yl fin/\
Ya en(strlit "t")(Yx r) /\Ya en(strlit "key")key/\Ya en(strlit "value")value/\
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(Yc1 s t None _ _ Run)as(body&ls&rt&rv&fin&Entry&Body&Frame&_).
pose proof Entry as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End QFk.

Module QGV.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QaWQ QaNm QFk Qdd QaK QaB Qaw.
Definition YeKe:=YeKc(strlit "inner")(strlit "key")(strlit "v").
Definition value_store:prog 64:=Store(Var Local(strlit "v"))(Var Local(strlit "value")).
Definition YHt:prog 64:=DecCall(strlit "v")One(strlit "alloc")[panLang.Const(n2w 32)]
(Seq value_store(Seq YeKe(panLang.Return(panLang.Const(n2w 0))))).


Lemma YeKf {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
exists en fin,mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\memaddrs en=memaddrs s/\be en=be s/\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(YeKe,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M H Fit Run;unfold YHt in Run.
destruct(YQ1 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&_&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdT entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yo s p)in P;unfold Yo in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaD value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaD YeKe _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybj _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[exact(YQ _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(YrW b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
End QGV.

Module Qawi.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qyw QlS.
Theorem YeKg {F}(s t:state 64 F)hp log outer inner prior key value ret:
let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Ybe s hp inner ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->Yav(fun b n=>b=log/\n=YJ)inner ->
Yav(YZ outer)inner ->mapped s ->Ya s(strlit "t")(Yx inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yhc s(Yx outer)bits(Yf1 prior) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\YaP t top outer/\
Yhc t(Yx outer)bits(Yf1 prior) /\YUD t outer prior.
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Owned Run.
destruct(YYa _ s s t hp log _ key value ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall r,Ybe s hp r ->Yav(fun b n=>b=log/\n=YJ)r ->
forall b len x,YZ r b len ->YB b len x ->memory en x=memory s x).
{ intros r(B&W&Wide&Rep)Away b len x Seg Cell;pose proof(YcA s hp _ _ _ _ Rep B Wide b len Seg);
pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg);apply Mem;unfold YB in Cell;unfold YU in*;lia. }
assert(Ready:Ybe en next inner).
{ pose proof Inner as(B&W&Wide&Rep);refine(conj B(conj W(conj Wide _)));exact(Yly s en hp next _ _ _(table_lanes inner)_ Rep(proj1 Grow)W eq_refl Dom Byte(Old inner Inner Inside)). }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Keep:forall b n x,YZ outer b n ->YB b n x ->memory t x=memory s x).
{ intros b len x Seg Cell;change(memory(Yl t)x=memory s x);rewrite Frame;transitivity(memory en x);[|exact(Old outer(proj1 Row)Outside b len x Seg Cell)].
apply(YGT en fin next inner key value rv x Ready P(proj2 Grow)Me Te Ke Ve SetRun).
pose proof(proj1 Row)as(Base&Width&Wide&Rep);destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(L&Size&High);exists b,len.
refine(conj L(conj Size(conj _(conj(proj1(Yfg _ _)Apart b len Seg)Cell))));lia. }
destruct(YGk(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYn en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq);rewrite Pt in Pq;injection Pq as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(YqI t hp top outer(Yep s t hp outer Row D B Keep)ltac:(lia))as R.
pose proof(YWo s t hp outer bits _ Row D Keep Owned)as O.
exists top;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
assert(Span:w2n hp<=w2n top<=w2n Yz)by lia;exact(conj Aq(conj Span(conj R(conj O(YeJI t top outer prior R O))))).
Qed.
End Qawi.

Module QFp.
Import Base.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import QT Q7Q Qmn Qnq Qcp QpK QY QaH Qdj QdM Qas Ql2 QQ Qae Qad Qfi Qa5 QaI QU.
Open Scope N_scope.
Theorem YeKh {F}(s t:state 64 F)hp row key value ret:
let a:=table_arrays_at row in let tab:=Yx row in let bytes:=Yau row in
YaP s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride row)key bytes ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp row \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row row hp nodes order).
Proof.
intros a tab bytes R H Al Hi Q M T K V Run.
assert(Values:Yhc s tab(n2w bytes*n2w 8)%w(fun _=>True)).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Nodes&_).
exists(array_nodes a),next;split;[exact Nodes|split;[apply Head;right;left;reflexivity|intros i v Low Tag Val;exact Logic.I]]. }
exact(proj1(YeKZ s t hp row key value ret(fun _=>True)R H Al Hi Q M T K V Logic.I Values Run)).
Qed.
End QFp.

Module Qawj.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab QFp.
Theorem YeKi {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
Yau row=Yau outer/\YaP t top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(YYa _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiI s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd6,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaP en next outer)by exact(YqI en hp next outer(Yep s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YGk(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYn en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,Yx r=Yx outer/\Yau r=Yau outer/\YaP fin top r).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|]];apply(YqI fin next top outer);[exact(proj2(Yd65 en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(YeKh en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj eq_refl(conj eq_refl(YqI fin next top outer Same More))).
+unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);exact(conj eq_refl(conj eq_refl Moved)). }
destruct After as(r&Id&Width&Done);exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(Yh3 fin t top r Frame Done)))));lia.
Qed.
End Qawj.

Module Qawk.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qyw QlS Qawi Qawj.
Theorem YeKj {F}(s t:state 64 F)hp log outer inner pre post key value ret:
let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->YaP s hp inner ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->Yav(fun b n=>b=log/\n=YJ)inner ->
Yav(YZ outer)inner ->mapped s ->Ya s(strlit "t")(Yx inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(Yd6 s(Yx inner) \/YoP(Yx inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcZ(table_arrays_at inner))(table_stride inner)key(Yau inner)) ->
Yhc s(Yx outer)bits(Yf1(List.app pre(inner::post))) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top updated,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\YaP t top outer/\
Yx updated=Yx inner/\Yau updated=Yau inner/\YaP t top updated/\
Yhc t(Yx outer)bits(Yf1(List.app pre(updated::post))) /\YUD t outer(List.app pre(updated::post)).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Q Owned Run.
destruct(YeKg s t hp log outer inner(List.app pre(inner::post))key value ret Row(proj1 Inner)H Fit Bound J Cap Outside Inside Apart M T K V Owned Run)
as(top&Pt&Al&Size&R&O&I).
destruct(YeKi s t hp log inner key value ret Inner H Fit Bound J Cap Inside Q M T K V Run)as(endp&updated&P&_&_&Addr&Width&Done).
unfold Yo in P,Pt;rewrite Pt in P;injection P as<-.
assert(Change:forall v,Yf1(List.app pre(inner::post))v ->Yf1(List.app pre(updated::post))v).
{ intros v(src&In&Id&W);apply List.in_app_iff in In as[L|[E|Rest]].
- exists src;split;[apply List.in_or_app;left;exact L|auto].
- subst src;exists updated;split;[apply List.in_or_app;right;left;reflexivity|split;congruence].
- exists src;split;[apply List.in_or_app;right;right;exact Rest|auto]. }
pose proof(YeJf t(Yx outer)bits _ _ Change O)as Registry.
exists top,updated;exact(conj Pt(conj Al(conj Size(conj R(conj Addr(conj Width(conj Done(conj Registry(YeJI t top outer _ R Registry))))))))).
Qed.
End Qawk.

Module Qawl.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab QFp QZe Qyw.
Theorem YeKk {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
Yau row=Yau outer/\YaP t top row/\(forall b n,w2n b+n<=w2n hp ->Yav(fun c len=>c=b/\len=n)outer ->Yav(fun c len=>c=b/\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YU b n log YJ ->
Yav(fun c len=>c=b/\len=n)outer ->YB b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(YYa _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiI s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd6,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaP en next outer)by exact(YqI en hp next outer(Yep s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YGk(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYn en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,Yx r=Yx outer/\Yau r=Yau outer/\YaP fin top r/\(forall b n,w2n b+n<=w2n hp ->Yav(fun c len=>c=b/\len=n)outer ->Yav(fun c len=>c=b/\len=n)r)).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|split;[|auto]]];apply(YqI fin next top outer);[exact(proj2(Yd65 en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(YeKh en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj eq_refl(conj eq_refl(conj(YqI fin next top outer Same More)(fun b n _ D=>D)))).
+unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(Yd7C fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r&Id&Width&Done&Disjoint);exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(Yh3 fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(Yl t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(YGT en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(Yfg _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold YB in Cell;unfold YU in ApartLog;lia.
Qed.
End Qawl.

Module Qawm.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab QFp QZe Qyw Qawl QlS.
Theorem YeKl {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
Yau row=Yau outer/\YaP t top row/\
(forall peer,YaP s hp peer ->Yav(fun b n=>b=log/\n=YJ)peer ->Yav(YZ peer)outer ->
YaP t top peer/\Yav(YZ peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(YeKk s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
as(top&row&P&A&Size&Id&Width&Done&Sep&Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,YZ peer b n ->Yav(fun c len=>c=b/\len=n)outer).
{ intros b n Seg c len d k[-> ->]D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YqI t hp top peer);[|exact(proj1 Size)].
apply(Yep s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base&Wd&Wide&Rep);destruct(YcA s hp _ _ _ _ Rep Base Wide b n Seg)as(Low&Len&High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold YU in*;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(YiI s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qawm.

Module Qawn.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qyw QlS QGV QFk Qawi Qawk Qawm QapG Qawl.
Lemma YeKm {F}(s:state 64 F)hp r(b:word64)n:
YaP s hp r ->w2n b+n<=w2n(Yx r) ->Yav(fun c len=>c=b/\len=n)r.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Bound c len d k[-> ->]Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Theorem YeKn {F}(s t:state 64 F)hp log inner key ret b n:
YaP s hp inner ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun c len=>c=log/\len=YJ)inner ->mapped s ->Ya s(strlit "inner")(Yx inner) ->Ya s(strlit "key")key ->
(Yd6 s(Yx inner) \/YoP(Yx inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcZ(table_arrays_at inner))(table_stride inner)key(Yau inner)) ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yx inner) ->YU b n log YJ ->
evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
forall x,YB b n x ->memory t x=memory s x.
Proof.
intros Inner H Fit Bound J Cap Inside M T K Q Low Len Prefix LogApart Run.
destruct(YeKf s t hp ret M H Fit Run)as(u&last&Mu&Loc&Gl&Span&Dom&Byte&Old&Write&End).
set(next:=Yab hp(n2w 32))in*.
destruct(YeKd u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Words:forall r,Ybe s hp r ->forall b len x,YZ r b len ->YB b len x ->memory en x=memory s x).
{ intros r(Base&W&Wide&Rep)c len x S Cell.
change(memory(Yl en)x=memory s x);rewrite Entry;apply Old;pose proof(YcA s hp _ _ _ _ Rep Base Wide c len S);unfold YB in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s|+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaP en next inner)by exact(YqI en hp next inner(Yep s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:Yd6 en(Yx inner) \/YoP(Yx inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcZ(table_arrays_at inner))(table_stride inner)key(Yau inner)).
{ destruct Q as[Z|Res].
- left;unfold Yd6,Yj in*;rewrite(Words inner(proj1 Inner)(Yx inner)88);[exact Z|left;auto|].
pose proof(YiI s hp inner(Yx inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc&Fit' &Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(YeKk en fin next log inner key hp rv Ri
ltac:(unfold Yo;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop&target&_&_&_&_&_&_&_&Keep).
pose proof(YiI s hp inner(Yx inner)88 Inner(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yl t)x=memory s x);rewrite End,Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YeKm en next inner b n Ri Prefix)Cell).
- change(memory(Yl en)x=memory s x);rewrite Entry;apply Old;unfold YB in Cell;lia.
Qed.
End Qawn.

Module QMw.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qah QfV QJG QeT QY.
Lemma YeKo {F}(s t:state 64 F)name hp:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->
evaluate(YeIZ name,s)=(None,t) ->Yan t hp 24(n2w 0).
Proof.
intros M H Base Fit Al Run.
destruct(Yc1 s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(Y1S en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Body)as(-> &top&New).
assert(After:YxE t hp top 32 32)by(change(YxE(Yl t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr&A&Span&Empty).
destruct Empty as(ks&ns&ord&half& (_&_&_&_&_&_&_&_&_&Count&_) &_);exact Count.
Qed.
End QMw.

Module QD0.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.


Import QaWQ QaNm QFk Qdd QaK QaB Qaw QGV QMw QC6 QJG Qah QeE Qa9.
Definition YDk:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition Yz2:prog 64:=If YDk Ypo(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))).
Definition Yqp:=Seq Yz2 YHt.


Import Qmn QtN Qcp QeP QIw QiH.
End QD0.

Module Qawo.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.


Import QaWQ QaNm QFk Qdd QaK QaB Qaw QGV QMw QC6 QJG Qah QeE Qa9 QVj QgB QD0 QaZ QwK.
Definition YeKp:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]
(Dec(strlit "inner")One(panLang.Const(n2w 0))Yqp).
End Qawo.

Module Qawp.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.


Import QaWQ QaNm QFk Qdd QaK QaB Qaw QGV QMw QC6 QJG Qah QeE Qa9 QVj QgB QD0 QaZ QwK Qawo QtN Qcp QiH Qmn QF2 QbD.
Lemma YeKq {F}(s t:state 64 F)hp outer prior addr ret:
mapped s ->YaP s hp outer ->Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior) ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
evaluate(YeKp,s)=(Some(panSem.Return ret),t) ->
exists en fin,Yl en=Yl s/\Yl t=Yl fin/\
(forall k,k<>strlit "inner" ->k<>strlit "m" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(Yqp,en)=(Some(panSem.Return ret),fin) /\
(eval en YDk=Some(ValWord(n2w 1)) \/exists src,List.In src prior/\Yau src=32/\
FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yx src)])).
Proof.
intros M Row Owned T Addr Run;unfold YeKp in Run.
destruct(YJS _ s s t _ _ _ _ _ ret(reached_root _ s)Run)
as(vs&b&ls&rt&val&z&last&Args&Look&_&Get&_&Rest&Exit).
assert(Sh:shape_of val=Comb[One;One]).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate,Get in Run;destruct(_&&_)%bool eqn:G in Run;[|discriminate Run];apply Bool.andb_true_iff in G as[G1 G2];apply bool_decide_spec in G1,G2;congruence. }
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,Addr;rewrite T,Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(start:=x)in Get end.
pose proof(Yyj start z _(proj1 M)Get)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&fin&V&Body& ->);injection V as<-.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin;refine(conj Frame(conj Exit(conj _(conj Body _)))).
- intros k N1 N2;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- assert(Name:FLOOKUP(locals en)(strlit "m")=Some val)by(unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YLz start z val Get)as[E|(u&x&_&_&E)].
+left;cbn[YDk eval];rewrite Name,E;reflexivity.
+right;destruct(YH2 val Sh)as(flag&value&Pair);pose proof E as Both;rewrite Pair in Both;injection Both as Flag Value;subst x.
assert(Found:evaluate(Yh guestFn_htab_get,start)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),z))by(rewrite<-E;exact Get).
destruct(YND start z(Yx outer)addr value _(proj1 M)eq_refl eq_refl
(YeJe s hp outer _ _ eq_refl Row Owned)Found)as(src&I&Id&Width).
exists src;split;[exact I|split;[exact Width|rewrite Name,Id;congruence]].
Qed.
End Qawp.

Module Qawq.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.


Import QaWQ QaNm QFk Qdd QaK QaB Qaw QGV QMw QC6 QJG Qah QeE Qa9 QVj QgB QD0 QaZ QwK Qawo QtN Qcp QiH Qmn QF2 QbD.
Definition YeKr:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Definition YeKs:exp 64:=Cmp asm.Equal(Var Local(strlit "a"))(panLang.Const(n2w 1)).
Definition YeKt:prog 64:=Seq(If YeKs(Raise(strlit "StateErr")(panLang.Const(n2w 3)))Skip)
(Dec(strlit "outer")One YeKr YeKp).
End Qawq.

Module Qawr.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq.
Definition YLR {F}(s:state 64 F)hp r key:=
Yd6 s(Yx r) \/YoP(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r)key(Yau r).
Lemma YeKu {F}(s t:state 64 F)hp r key:Yl t=Yl s ->YLR s hp r key ->YLR t hp r key.
Proof. intros E[Z|Q];[left;change(Yd6(Yl t)(Yx r));rewrite E;exact Z|right;exact Q]. Qed.
Definition YeKv {F}(s:state 64 F)ts hp log outer prior addr key owns peers:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yan s ts 32(Yx outer) /\
sourceBase<=w2n hp/\aligned 3 hp/\YcY s hp owns(outer::peers) /\(forall b n,owns b n ->w2n b+n<=w2n hp) /\owns log YJ/\
YLR s hp outer addr/\YaP s hp outer/\Yo s hp/\w2n hp<=w2n Yz/\w2n log+YJ<=dimword 64/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
(forall src,List.In src prior ->YaP s hp src/\Yav(fun b n=>b=log/\n=YJ)src/\Yav(YZ outer)src/\YLR s hp src key) /\
Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior).
End Qawr.

Module Qaws.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhu QaP.
Open Scope N_scope.

Import QaN Qds.
Fixpoint normal_tail_target(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) :option(prog 64) :=
if mark p then Some p else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>
if existsb(fun x=>bool_decide(x=k))keys then None else normal_tail_target mark keys b
|Seq a b=>if ordinary_with_bytes a&&forallb(fun x=>framed x a)keys
then normal_tail_target mark keys b else None
|_=>None end.
Lemma YeKw {F} mark keys p target:normal_tail_target mark keys p=Some target ->
forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s/\ reached root start target u/\ YAS keys s u/\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn[normal_tail_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as<-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption||reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YfQ p1 No _ _ _ A).
+pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ R E)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybk _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as ->_.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u&last&Path&Target&Slots&Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.
End Qaws.

Module QT7.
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
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam Qac Qaf Qch Qag QFD Qaws Qy5 QjP Qbr QY.
Definition Yee:=strlit "evm_key_buf".
Definition YeKx(p:prog 64):=match p with Seq(Call(Some(Some(Global,g),None))_ _)_=>bool_decide(g=Yee)|_=>false end.
Definition YeKy:=Seq(Ylk Yee 32)(Seq(Ylk(strlit "pre_hdr_buf")96)(panLang.Return(panLang.Const(n2w 0)))).
Lemma YeKz:normal_tail_target YeKx[](Yh guestFn_evm_init)=Some YeKy/\marked_check Yy0[](before_mark YeKx(Yh guestFn_evm_init))=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeL0 {F}(s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yee=Some(ValWord key) /\Yo t hp/\
w2n key+32+96<=w2n hp<=w2n Yz.
Proof.
intros M A Run;destruct YeKz as(Checked&Good).
destruct(YeKw _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(YjO _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfH _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(YafW Yy0 YIj _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)
as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YaD(Ylk Yee 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ysj u b Yee 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yab key(n2w 32))in*.
destruct(YaD(Ylk(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yo b next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysj b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists key,(Yab next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |lia].
- change(FLOOKUP(globals(Yl t))Yee=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)Yee=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(Yo(Yl t)(Yab next(n2w 96)));rewrite Exit;change(Yo y(Yab next(n2w 96)));unfold Yo;rewrite G',!FLOOKUP_UPDATE;reflexivity.
Qed.
End QT7.

Module Q8O.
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
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFN QT7 Qac.
Definition YeL1(f:funname):=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "evm_init")).
Definition YeL2(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "htab_new")|Call _ f _=>bool_decide(f=strlit "state_fresh_tx")||bool_decide(f=strlit "htab_new")|_=>false end.
Definition Y1c(f:funname):=existsb(fun k=>bool_decide(f=k))(List.map strlit["alloc";"blake2_init";"bls_consts_init";"bls_g1_accel_init";"bls_lib_init";"bls_precompiles_init";"bn254_accel_init";"bn254_accel_modmul";"bn254_init";"evm_init";"fp2_accel_init";"fp_accel_init";"fq_mul";"fq_neg";"header_init";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"keccak_init";"mem_init";"memcpy";"memzero";"mpt_init";"ripemd160_init";"secp256k1_init";"secp_accel_init_block";"sha256_init";"ssz_init";"trap_with";"u256_lt";"u256_is_zero";"u256_sub";"u256_ws_init"]).
Fixpoint past_calls(n:nat)(p:prog 64):prog 64:=match n,p with S j,Seq _ b=>past_calls j b|_,_=>p end.
Definition YDZ:=past_calls 13(Yh guestFn_main).
Definition YQh:=discard "evm_init" [].
Example evm_startup_checks:
forallb(YaG YeL2 Y1c)(functions guestAst)=true/\
forallb(YaG YeL2 writer_family)(functions guestAst)=true/\
forallb(entry_ok Yee YeL1)(functions guestAst)=true/\keeps_key Yee YeL1 YDZ=true/\
excludes_site YcEo YcEn YDZ=true/\YjS[]YDZ=true/\YhI YDZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeL3 {F}(s t:state 64 F):
mapped s ->Y8 s ->evaluate(YQh,s)=(None,t) ->
exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yee=Some(ValWord key) /\Yo t hp/\w2n key+128<=w2n hp<=w2n Yz.
Proof.
intros M A Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YeL0(set_locals ls(dec_clock s))z v M A Ev)as(key&hp&B&Al&K&P&Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
Theorem YeL4 {F}(s t u:state 64 F)p:
mapped s ->Y8 s ->evaluate(YQh,s)=(None,t) ->
reached YDZ t p u ->YeL2 p=true ->
exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeL3 s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yak _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ym9 YDZ t(w2n key+128)Ct _ YeL2 Obs Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
End Q8O.

Module Qawt.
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
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFN QT7 Qac Q8O Qp8.
Definition Y7q:=List.map(fun f=>discard f[])["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init"].
Definition YPs(xs:list(prog 64)):=List.fold_right(@Seq 64)(Seq YQh YDZ)xs.
Lemma YeL5 {F} p q(e u:state 64 F)target:
code e=Yi ->excludes_site YeL2 Y1c p=true ->YeL2 target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 evm_startup_checks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Definition YRT {F}(en:state 64 F)xs:=List.fold_left(fun(s:state 64 F)(p:prog 64)=>snd(evaluate(p,s)))xs en.
Lemma YeL6 {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YeL2 Y1c a&&arena_check Yy0 a)xs=true ->
mapped e ->Y8 e ->YeL2 p=true ->reached(YPs xs)e p u ->
exists key,sourceBase<=w2n key/\aligned 3 key/\
FLOOKUP(globals(YRT e(List.app xs[YQh])))Yee=Some(ValWord key) /\
FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YeL5 YQh YDZ e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YeL4 e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YRT;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yak _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YeL5 a(YPs rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YQ _ _ _ _ Run M)(YvZ Yy0 YIj _ Good e mid None M A Run Logic.I)Mark R)
as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YRT;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Definition Y5n {F}(start:state 64 F):=YRT(set_locals FEMPTY(dec_clock start))(YfX::List.app Y7q[YQh]).
Theorem YGG {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YeL2 p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y5n start))Yee=Some(ValWord key) /\
FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YfX(YPs Y7q))en p u)in Tail.
destruct(YeL5 YfX _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YeL6 Y7q mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(YxV en mid M Base Mem)Mark Rest)
as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y5n,YRT;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qawt.

Module Qawu.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab.
Theorem YeL7 {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yx src) ->
Yau src=32 ->Yhc s(Yx outer)bits(Yf1 prior) ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf1(src::prior)) /\YUD t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(YYa _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiI s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd6,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YeKa en fin next outer src prior key rv(YqI en hp next outer(Yep s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow)Q Me Te Ke Ve W(YWo s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop&r&Choice&Ready&Own&Index).
destruct(YGk(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYn en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(Order:w2n stop<=w2n top/\Yx r=Yx outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yo in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(Yh3 fin t top r Frame);exact(YqI fin stop top r Ready(proj1 Order))|].
change(Yhc(Yl t)(Yx r)bits(Yf1(src::prior)) /\YUD(Yl t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.
End Qawu.

Module Qawv.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qcj.
Lemma YeL8 {F}(s:state 64 F)hp r:
YaB s hp r ->Yan s(Yx r)24(n2w 0) ->
YaP s hp r/\Yd6 s(Yx r) /\
Yhc s(Yx r)(n2w(Yau r)*n2w 8)%w(Yf1[]).
Proof.
intros R Z;pose proof R as(B&W&Wide&Min&Ak&An&Ao&End&Shape).
destruct Shape as[(Lay&Head&Empty)|(pos&next& ((Lay&_) &_) &Range&Twice)].
2:{ destruct Lay as(_&_&_&_&_&_&_&_&_& (_&Count) &_);rewrite(proj2 Z)in Count;injection Count as<-;change(w2n next=2*0)in Twice;lia. }
split;[exact(conj(YaQ s hp r R)(or_introl Empty))|split;[exact Empty|]].
exists(array_nodes(table_arrays_at r)),(n2w 1).
destruct Lay as(_&_&_&_&_&_&_&_&Nodes&_);refine(conj Nodes(conj(Head 64 _(or_intror(or_introl eq_refl)))_)).
intros i v Bound;change(0<w2n i<1)in Bound;lia.
Qed.
End Qawv.

Module Qaww.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qawu QFk Qawl QapG.
Theorem YeL9 {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yx src) ->
YaP s hp src ->Yd6 s(Yx src) ->Yav(YZ src)outer ->
Yav(fun b n=>b=log/\n=YJ)src ->w2n log+YJ<=w2n hp ->
Yau src=32 ->Yhc s(Yx outer)bits(Yf1 prior) ->
evaluate(YeIm,s)=(None,t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf1(src::prior)) /\YUD t row(src::prior) /\
Yau row=Yau outer/\YaP t top src/\Yd6 t(Yx src) /\
Yav(fun b n=>b=log/\n=YJ)row/\Yav(YZ row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeKd s t outer(Yx src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q];[left;change(Yd6(Yl en)(Yx outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeL7 en fin hp log outer src prior key rv(Yh3 s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve W
ltac:(change(Yhc(Yl en)(Yx outer)bits(Yf1 prior));rewrite Entry;exact Owned)Body)
as(top&row&P&A&Size&Id&R&O&I).
destruct(YeKk en fin hp log outer key(Yx src)rv(Yh3 s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop&target&Hp&_&_&Id2&Width&Shape&Sep&Keep).
assert(Eq:target=row)by exact(Y5U fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,YZ src b n ->YB b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(YiI s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base&Wd&Wide&Rep);pose proof(YcA s hp _ _ _ _ Rep Base Wide b n S)as(Low&Len&High).
change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold YU in*;lia.
- intros c len d size[-> ->]D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Linked:YaP t top src)by exact(YqI t hp top src(Yep s t hp src Peer D B Words)(proj1 Size)).
assert(Z:Yd6 t(Yx src)).
{ unfold Yd6,Yj in*;rewrite(Words(Yx src)88);[exact Empty|left;auto|].
pose proof(YiI s hp src(Yx src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(Yh3 fin t top row Exit R)_)))).
split;[change(Yhc(Yl t)(Yx row)bits(Yf1(src::prior)));rewrite Exit;exact O|].
split;[change(YUD(Yl t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log YJ LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:Yav(fun d k=>d=c/\k=len)row).
{ apply Sep;[pose proof(YiI s hp src c len Peer Sseg);lia|].
intros d k y size[-> ->]Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold YU in*;lia.
Qed.
End Qaww.

Module Qawx.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG.
Definition YeLA key r:=Yau r=32/\w2n(key:word 64)+128<=w2n(Yx r).
Lemma YeLB {F}(s:state 64 F)hp key r:
aligned 3 hp ->YaP s hp r ->YeLA key r ->YLR s hp r key.
Proof.
intros Al(Ready&_) (Width&Low).
destruct Ready as(_&_&_&_&_&_&_&End&pos&z&ls&free&Lay&_).
right;eapply YdCn;[exact Lay|exact End|exact Al|left;lia].
Qed.
End Qawx.

Module QzD.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qawu QFk QJG Qawv QMw Qaww QeE Qah Qa9 Qawx.
Definition YeLC {F}(s:state 64 F)hp(log key:word64)outer prior:=
YaP s hp outer/\w2n log+YJ<=w2n(Yx outer) /\
(forall r,List.In r prior ->YaP s hp r/\YeLA key r/\w2n log+YJ<=w2n(Yx r) /\Yav(YZ outer)r) /\
(forall r q,List.In r prior ->List.In q prior ->Yx r<>Yx q ->Yav(YZ r)q).
Lemma YIx {F}(s:state 64 F)hp(log:word64)r:
YaP s hp r ->w2n log+YJ<=w2n(Yx r) ->Yav(fun b n=>b=log/\n=YJ)r.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Bound b n c k[-> ->]Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Definition YeLD updated(prior:list table_instance):=
List.filter(fun r=>negb(N.eqb(w2n(Yx r))(w2n(Yx updated))))prior.
Lemma YeLE updated prior r:List.In r(YeLD updated prior) <->
List.In r prior/\Yx r<>Yx updated.
Proof.
unfold YeLD;rewrite List.filter_In,negb_true_iff,N.eqb_neq;split;intros(I&D);split;try assumption.
- congruence.
- intro E;apply D;rewrite<-(n2w_w2n(Yx r)),<-(n2w_w2n(Yx updated));rewrite E;reflexivity.
Qed.
Theorem YeLF {F}(s t:state 64 F)hp top log key outer prior src updated:
YeLC s hp log key outer prior ->List.In src prior ->Yx updated=Yx src ->Yau updated=32 ->
YaP t top outer ->YaP t top updated ->
(forall peer,YaP s hp peer ->Yav(fun b n=>b=log/\n=YJ)peer ->Yav(YZ peer)src ->
YaP t top peer/\Yav(YZ peer)updated) ->
YeLC t top log key outer(updated::YeLD updated prior).
Proof.
intros(R&OL&Old&Pair)In Id Width Row Done Frame.
destruct(Old src In)as(Src& (_&KL) &JL&Sep).
assert(Each:forall q,List.In q(YeLD updated prior) ->
YaP t top q/\YeLA key q/\w2n log+YJ<=w2n(Yx q) /\Yav(YZ outer)q/\Yav(YZ q)updated).
{ intros q I;apply YeLE in I as(I&Neq);destruct(Old q I)as(Q&K&L&D).
destruct(Frame q Q(YIx s hp log q Q L)(Pair q src I In ltac:(congruence)))as(Qf&Df);auto. }
refine(conj Row(conj OL(conj _ _))).
- intros r[<-|I].
+refine(conj Done(conj(conj Width _)(conj _ _)));[congruence|congruence|exact(proj2(Frame outer R(YIx s hp log outer R OL)Sep))].
+destruct(Each r I)as(Q&K&L&D&_);auto.
- intros r q[<-|I][<-|J]Neq;[congruence|exact(YDt _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|].
apply YeLE in I,J;exact(Pair r q(proj1 I)(proj1 J)Neq).
Qed.
End QzD.

Module Qawy.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qawu QFk QJG Qawv QMw Qaww QeE Qah Qa9 Qawx QzD.
Lemma YeLG {F}(s t:state 64 F)hp log key outer prior:Yl t=Yl s ->
YeLC s hp log key outer prior ->YeLC t hp log key outer prior.
Proof.
intros Frame(R&L&Old&Apart);refine(conj(Yh3 s t hp outer Frame R)(conj L(conj _ Apart))).
intros q In;destruct(Old q In)as(Q&Tail);exact(conj(Yh3 s t hp q Frame Q)Tail).
Qed.
Lemma YeLH pre src post updated v:
Yau updated=32 ->Yf1(List.app pre(updated::post))v ->
Yf1(updated::YeLD updated(List.app pre(src::post)))v.
Proof.
intros Width(q&In&Ptr&Wide);destruct(classic(Yx q=Yx updated))as[E|D].
- exists updated;repeat split;[left;reflexivity|congruence|exact Width].
- exists q;split;[right;apply YeLE;split;[|exact D]|auto].
apply List.in_app_iff in In as[I|[<-|I]];[apply List.in_or_app;left;exact I|congruence|apply List.in_or_app;right;right;exact I].
Qed.
Theorem YeLI {F}(s t:state 64 F)hp top log key outer prior row src:
YeLC s hp log key outer prior ->w2n key+128<=w2n hp ->Yx src=hp ->Yau src=32 ->Yx row=Yx outer ->
YaP t top row ->YaP t top src ->Yav(YZ row)src ->
(forall peer,YaP s hp peer ->Yav(fun b n=>b=log/\n=YJ)peer ->Yav(YZ peer)outer ->
YaP t top peer/\Yav(YZ peer)row/\Yav(YZ peer)src) ->
YeLC t top log key row(src::prior).
Proof.
intros(R&OL&Old&Pair)Low Id Width RowPtr RR Fresh Sep Frame.
pose proof(YiI s hp outer(Yx outer)88 R(or_introl(conj eq_refl eq_refl)))as OuterEnd.
assert(Each:forall peer,List.In peer prior ->YaP t top peer/\YeLA key peer/\w2n log+YJ<=w2n(Yx peer) /\Yav(YZ row)peer/\Yav(YZ peer)src).
{ intros q I;destruct(Old q I)as(Q&K&L&D).
destruct(Frame q Q(YIx s hp log q Q L)(YDt _ _ D))as(Qf&D1&D2).
exact(conj Qf(conj K(conj L(conj(YDt _ _ D1)D2)))). }
refine(conj RR(conj _(conj _ _)));[congruence| |].
- intros r[<-|I].
+refine(conj Fresh(conj(conj Width _)(conj _ Sep)));rewrite Id;lia.
+destruct(Each r I)as(Q&K&L&D&_);auto.
- intros r q[<-|I][<-|J]Neq;[congruence|exact(YDt _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|exact(Pair r q I J Neq)].
Qed.
End Qawy.

Module Qw2.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy.
Definition YmG {F}(s:state 64 F)tx hp log key outer prior:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yan s tx 32(Yx outer) /\
sourceBase<=w2n hp/\aligned 3 hp/\Yo s hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
YeLC s hp log key outer prior/\Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior).
End Qw2.

Module QIE.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah Qa9.
Definition YeLJ tx outer prior b n:=
(b=tx/\n=72) \/YZ outer b n \/exists r,List.In r prior/\YZ r b n.
Theorem YeLK {F}(s t:state 64 F)tx hp top log key outer prior:
YmG s tx hp log key outer prior ->w2n tx+72<=w2n hp ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YeLJ tx outer prior b n ->YB b n a ->memory t a=memory s a) ->
YmG t tx top log key outer prior.
Proof.
intros(Ts& (Slot&Tab) &Base&Align&H&Fit&J&Cap&Dir&Owned)Tx Pt A Range G Dom Byte Keep.
destruct Dir as(Row&L&Old&Pair).
assert(Word:forall b n x,YZ outer b n ->YB b n x ->memory t x=memory s x)by(intros;apply(Keep b n);[right;left;assumption|assumption]).
assert(New:YeLC t top log key outer prior).
{ refine(conj(YqI t hp top outer(Yep s t hp outer Row Dom Byte Word)(proj1 Range))(conj L(conj _ Pair))).
intros r I;destruct(Old r I)as(Q&Tail);split;[|exact Tail].
apply(YqI t hp top r);[|lia];apply(Yep s t hp r Q Dom Byte);intros b n x Seg Cell.
apply(Keep b n x);[right;right;exists r;auto|exact Cell]. }
assert(Field:Yan t tx 32(Yx outer)).
{ split;[rewrite Dom;exact Slot|unfold Yj in*;rewrite(Keep tx 72);[exact Tab|left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Range)(conj _(conj _(conj New(YWo s t hp outer _ _ Row Dom Word Owned))))))))));try lia;
rewrite G by(cbn;tauto);assumption.
Qed.
Theorem YeLL {F}(s t:state 64 F)tx hp log key outer prior target addr value rv:
YmG s tx hp log key outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->
Ybe s hp target ->Yav(YeLJ tx outer prior)target ->
mapped s ->Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")addr ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top,w2n hp<=w2n top/\YmG t tx top log key outer prior.
Proof.
intros Dir Base Tx Target Apart M T K V Run;pose proof Dir as(_&_&_&Align&H&Fit&_&_& (R&_&Rows&_) &_).
destruct(YoS s t hp rv M H Align Fit Run)as(Names&top&Pt&Al&Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exists top;split;[lia|].
apply(YeLK s t tx hp top log key outer prior Dir Tx Pt Al Size);[|exact D|exact B|].
- intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)];
[exact(Yap _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- intros b n x Seg Cell;apply(YGT s t hp target addr value rv x Target H Fit M T K V Run).
exists b,n;assert(Sz:88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ destruct Seg as[(-> & ->)|[O|(r&I&S)]];[lia| |].
- destruct(proj1 R)as(L&W&Wide&Rep);exact(YcA s hp _ _ _ _ Rep L Wide b n O).
- destruct(proj1(proj1(Rows r I)))as(L&W&Wide&Rep);exact(YcA s hp _ _ _ _ Rep L Wide b n S). }
destruct Sz as(L&N&End);exact(conj L(conj N(conj End(conj(proj1(Yfg _ _)Apart b n Seg)Cell)))).
Qed.
End QIE.

Module Qawz.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QkU QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP.
Definition YeLM {F}(s t:state 64 F)(hp:word 64)outer:=forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->
Yav(fun c len=>c=b/\len=n)outer ->YB b n x ->memory t x=memory s x.
Definition YeLN outer row(hp:word 64):=row=outer \/exists ns ord,row=QpK.relocated_row outer hp ns ord.
Theorem YeLO {F}(s t:state 64 F)tx hp top log buf outer row prior:
YmG s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->YeLM s t hp outer ->
YeLN outer row hp ->YaP t top row ->
Yhc t(Yx row)(n2w(Yau row)*n2w 8)%w(Yf1 prior) ->
YmG t tx top log buf row prior.
Proof.
intros(Ts& (Slot&Tab) &Base&Align&H&Fit&J&Cap& (R&L&Old&Pair) &Owned)Tx Order Pt A Size G Dom Byte Keep Form New Values.
assert(Id:Yx row=Yx outer)by(destruct Form as[->|(ns&ord& ->)];reflexivity).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:Yan t tx 32(Yx row)).
{ split;[rewrite Dom;exact Slot|unfold Yj in*;rewrite Id,(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(YeKm s hp outer tx 72 R Order)|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Dir:YeLC t top log buf row prior).
{ refine(conj New(conj _(conj _ Pair)));[rewrite Id;exact L|].
intros peer I;destruct(Old peer I)as(P&K&Before&Apart).
assert(Other:Yav(YZ peer)outer)by(exact(YDt _ _ Apart)).
assert(Fr:YaP t top peer).
{ apply(YqI t hp top peer);[|lia];apply(Yep s t hp peer P Dom Byte);intros b n x Seg Cell.
destruct(proj1 P)as(Low&Width&Wide&Rep);destruct(YcA s hp _ _ _ _ Rep Low Wide b n Seg)as(B&N&End).
apply(Keep b n x B N End);[intros c len d k[-> ->]D;exact(Other b n d k Seg D)|exact Cell]. }
refine(conj Fr(conj K(conj Before _)));destruct Form as[->|(ns&ord& ->)];[exact Apart|].
apply YDt;intros b n c k Seg Sg.
pose proof(YiI s hp peer b n P Seg)as Below.
exact(Yd7C t outer hp ns ord top b n(proj1 New)Below(Other b n _ _ Seg(or_introl(conj eq_refl eq_refl)))b n c k(conj eq_refl eq_refl)Sg). }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Dir Values)))))))));try lia;rewrite G by(cbn;tauto);assumption.
Qed.
End Qawz.

Module QHU.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QkU QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb QBI Qb2 QfL Qte Qaq Qawn Qio Qawl.
Definition YXs(hp:word 64)r(key:word 64):=exists stop:word 64,
aligned 3 key/\aligned 3 stop/\w2n key+Yau r<=w2n stop/\w2n stop<=w2n hp/\
forall b len,YZ r b len ->w2n stop<=w2n b \/w2n b+len<=w2n key.
Lemma YeLP hp r key:YXs hp r key ->
let a:=table_arrays_at r in YoP(Yx r)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key(Yau r).
Proof.
intros(stop&Ak&Az&End&Top&Apart)a.
assert(Cells:forall x,Ycy key(Yau r)x ->w2n key<=w2n x/\w2n x+8<=w2n stop).
{ apply aligned_iff in Ak,Az;change(w2n key mod 8=0)in Ak;change(w2n stop mod 8=0)in Az.
intros x(j&Size& ->);rewrite(Yns key(Yau r)j ltac:(pose proof(w2n_lt hp);lia)Size);lia. }
assert(Outside:forall x b len,Ycy key(Yau r)x ->YZ r b len ->YvA x b len).
{ intros x b len Read Seg;destruct(Cells x Read);destruct(Apart b len Seg);unfold YvA;[left|right];lia. }
assert(Header:YZ r(Yx r)88)by(left;auto).
split;[intros x Read;split;[destruct(Cells x Read);lia|exact(Outside x _ _ Read Header)]|split;[lia|]].
assert(Keys:YZ r(array_keys a)((YcZ a+1)*table_stride r))by(right;left;auto).
split;[destruct(Apart _ _ Keys);[left|right];lia|].
intros x Read;repeat split;apply(Outside x _ _ Read);[exact Header|exact Keys|right;right;left;auto|right;right;right;auto].
Qed.
Lemma YeLQ {F}(s:state 64 F)hp row top:
YaP s hp row ->aligned 3 hp ->aligned 3 top ->w2n hp+Yau row<=w2n top ->YXs top row hp.
Proof.
intros R A B End;exists top;refine(conj A(conj B(conj End(conj(N.le_refl _)_)))).
intros b len Seg;right;exact(YiI s hp row b len R Seg).
Qed.
Lemma Y7p hp row key next:YXs hp row key ->w2n hp<=w2n next ->YXs next row key.
Proof. intros(stop&A&B&End&Top&Apart)Grow;exists stop;repeat first[assumption|split|lia]. Qed.
Lemma YeLR {F}(s:state 64 F)hp row key next nodes order:
YXs hp row key ->YaP s next(QpK.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
YXs next(QpK.relocated_row row hp nodes order)key.
Proof.
intros(stop&Ak&Az&End&Top&Apart)((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Grow.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
exists stop;refine(conj Ak(conj Az(conj End(conj(N.le_trans _ _ _ Top Grow)_)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact Top.
- left;cbn[QpK.relocated_row Yx table_arrays_at array_keys array_nodes array_order]in*;lia.
- left;cbn[QpK.relocated_row Yx table_arrays_at array_keys array_nodes array_order]in*;lia.
Qed.
End QHU.

Module QGp.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QkU QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb QBI Qb2 QfL Qte Qaq Qawn Qio Qawl QHU.
Definition YkS {F}(s:state 64 F)log count hp outer:=forall i,w2n i<count ->
Yj s(YgQ log i)0=Word(Yx outer) ->exists key,
Yj s(YgQ log i)8=Word key/\YXs hp outer key.
Lemma YeLS {F}(s:state 64 F)log hp outer:YkS s log 0 hp outer.
Proof. intros i Below;lia. Qed.
Lemma YKZ {F}(s t:state 64 F)log count oldcount hp next outer row:
count<=oldcount ->Yx row=Yx outer ->
(forall i off,w2n i<count ->(off=0 \/off=8) ->Yj t(YgQ log i)off=Yj s(YgQ log i)off) ->
(forall key,YXs hp outer key ->YXs next row key) ->
YkS s log oldcount hp outer ->YkS t log count next row.
Proof.
intros Bound Id Frame Move Hist i I Target;rewrite Id,(Frame i 0 I(or_introl eq_refl))in Target.
destruct(Hist i ltac:(lia)Target)as(key&K&Region);exists key;split;[rewrite(Frame i 8 I(or_intror eq_refl));exact K|exact(Move key Region)].
Qed.
End QGp.

Module Qax0.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah Qa9 QIE QEZ QAa Qay.
Lemma YeLT {F}(s t:state 64 F)tx hp log key outer prior:Yl t=Yl s ->
YmG s tx hp log key outer prior ->YmG t tx hp log key outer prior.
Proof.
intros Frame(Ts&Slot&Base&A&H&Fit&J&Cap&Dir&Owned).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
refine(conj _(conj _(conj Base(conj A(conj _(conj Fit(conj _(conj _(conj(YeLG s t _ _ _ _ _ Frame Dir)_))))))))).
- rewrite G;exact Ts.
- change(Yan(Yl t)tx 32(Yx outer));rewrite Frame;exact Slot.
- unfold Yo;rewrite G;exact H.
- rewrite G;exact J.
- rewrite G;exact Cap.
- change(Yhc(Yl t)(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior));rewrite Frame;exact Owned.
Qed.
End Qax0.

Module QJ2.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Lemma YeLU {F}(s en:state 64 F)tx hp log buf outer prior i:
YmG s tx hp log buf outer prior ->w2n tx+72<=w2n hp ->
Yl en=Yl(set_global journal_key(ValWord i)s) ->YmG en tx hp log buf outer prior.
Proof.
intros Dir Tx Frame;pose proof Dir as(_&_&_&Al&H&Fit&_).
apply(YeLT(set_global journal_key(ValWord i)s)en _ _ _ _ _ _ Frame).
refine(YeLK s(set_global journal_key(ValWord i)s)tx hp hp log buf outer prior Dir Tx _ Al(conj(N.le_refl _)Fit)_ eq_refl eq_refl _).
- unfold Yo,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k[<-|[<-|[<-|[]]]];unfold journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros;reflexivity.
Qed.
Lemma YeLV {F}(s t:state 64 F)log count newcount hp top outer row prior:
88<=w2n log ->w2n log+YJ<=w2n(Yx outer) ->count<=YbE ->newcount<=count ->
YaP s hp outer ->YaP t top row ->w2n hp<=w2n top ->YeLN outer row hp ->
YeLM s t hp outer ->YkS s log count hp outer ->Yxu s log count outer prior ->
YkS t log newcount top row/\Yxu t log newcount row prior.
Proof.
intros Low End Cap Fewer Row New Grow Form Keep Keys Ptrs.
pose proof(YiI s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
assert(Id:Yx row=Yx outer)by(destruct Form as[->|(ns&ord& ->)];reflexivity).
assert(Word:forall i off,w2n i<newcount ->off+8<=32 ->Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off In Size;destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos&Last).
unfold Yj;apply(Keep log YJ _ Low ltac:(change(24<=16777216);lia)ltac:(lia)(YeKm s hp outer log YJ Row End)).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YKZ s t log newcount count hp top outer row Fewer Id _ _ Keys).
+intros i off In[->| ->];apply Word;lia.
+intros key K;destruct Form as[->|(ns&ord& ->)];[exact(Y7p hp outer key top K Grow)|exact(YeLR t hp outer key top ns ord K New Grow)].
- intros i In Target Flag;rewrite Id,(Word i 0 In ltac:(lia))in Target;rewrite(Word i 16 In ltac:(lia))in Flag;rewrite(Word i 24 In ltac:(lia));exact(Ptrs i ltac:(lia)Target Flag).
Qed.
End QJ2.

Module Qax1.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QQ Qawh QZD Qcp Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qawn QIE Qaq QzD Qw2 QaH QlS Qnw QZe QeE Qa9 QIw QeP Qawz QHU Qkk Qyw Qnq Qmn Qah QlP QkU.
Theorem YeLW {F}(s t:state 64 F)tx hp log buf outer prior key ptr rv:
YmG s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")ptr ->
Yf1 prior ptr ->YXs hp outer key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top row,w2n hp<=w2n top/\YeLN outer row hp/\YeLM s t hp outer/\
YmG t tx top log buf row prior.
Proof.
intros Dir Tx Ord M T K V(src&In&Id&Width)Region Run.
pose proof Dir as(_&_&_&A&H&Fit&_&_& (R&_) &O).
destruct(YoS s t hp rv M H A Fit Run)as(Names&top&Pt&Al&Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Keep:YeLM s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(YGT s t hp outer key ptr rv x(proj1 R)H Fit M T K V Run).
exists b,n;exact(conj Low(conj Len(conj End(conj(proj1(Yfg _ _)Apart b n(conj eq_refl eq_refl))Cell)))). }
rewrite<-Id in V;destruct(YeKa s t hp outer src prior key rv R H A Fit(or_intror(YeLP hp outer key Region))M T K V Width O Run)
as(stop&row&Mode&New&Values&_).
assert(Shape:YeLN outer row hp/\Yau row=Yau outer/\w2n stop<=w2n top).
{ destruct Mode as[(-> & ->)|(ns&ord& -> &Ptr&_)].
- split;[left;reflexivity|auto;split;[reflexivity|lia]].
- unfold Yo in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
split;[right;exists ns,ord;reflexivity|split;[reflexivity|lia]]. }
destruct Shape as(Form&W&Bound).
exists top,row;refine(conj(proj1 Size)(conj Form(conj Keep _))).
refine(YeLO s t tx hp top log buf outer row prior Dir Tx Ord Pt Al Size _ D B Keep Form(YqI t stop top row New Bound)_).
- intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)];
[exact(Yap _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- rewrite W;destruct Values as(ns&nx&S1&S2&Rows).
exists ns,nx;refine(conj S1(conj S2 _));intros i value L Tg Vl.
destruct(Rows i value L Tg Vl)as(q& [Eq|I] &Addr&Sz);[subst q;exists src;auto|exists q;auto].
Qed.
Theorem YeLX {F}(s t:state 64 F)tx hp log buf outer prior rv:
YmG s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->
code s=Yi ->Ya s(strlit "t")(Yx outer) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->
YeLM s t hp outer/\YmG t tx hp log buf outer prior.
Proof.
intros Dir Tx Ord C T Run;pose proof Dir as(_&_&_&A&H&Fit&_&_& (R&_) &O).
destruct(YeJb s t hp outer rv _ R O C T Run)as(New&Values).
assert(Keep:YeLM s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(YvG s t outer hp rv(proj1 R)C T Run).
intros(c&k&Sg&Start&Finish);pose proof(Apart b n c k(conj eq_refl eq_refl)Sg)as Sep.
unfold YB in Cell;unfold YU in Sep;destruct Sep;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Pt:Yo t hp)by(unfold Yo;rewrite(QlP.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)C Run);exact H).
split;[exact Keep|];refine(YeLO s t tx hp hp log buf outer outer prior Dir Tx Ord Pt A(conj(N.le_refl _)Fit)_ D B Keep(or_introl eq_refl)New Values).
intros k[<-|[<-|[<-|[]]]];[apply(QlP.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)C Run)| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)];
[exact(Yap _ _ Jt(Yh guestFn_htab_del,s)C eq_refl _ _ Run)|exact(Yap _ _ Ct(Yh guestFn_htab_del,s)C eq_refl _ _ Run)].
Qed.
End Qax1.

Module QKh.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qaf Qa0 ProtectedGlobal QiZ.
Lemma YeLY {F}(s t:state 64 F)n:
mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w).
Proof.
intros M N Run;rewrite YeJu in Run;destruct(Ya4 _ _ _ _ Run)as(mid&Dec&Tail).
pose proof(evaluate_code_invariant _ _ _ _ Dec)as C;rewrite(proj1 M)in C.
rewrite(ProtectedGlobal.globals_check_sound journal_key _(@YvW F journal_key 16)journal_tail(f_equal fst YapH)mid t _ C Tail).
rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-|discriminate Dec].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QKh.

Module QJO.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QIV QMO QkU Qac Qay Qdb.
Theorem YeLZ {F}(s t:state 64 F)log n:
code s=Yi ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
let i:=(n-n2w 1)%w in let slot:=YgQ log i in exists en fin rv,
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yj s slot 8)) /\
Yl en=Yl(set_global journal_key(ValWord i)s) /\Yl t=Yl fin/\
((reached journal_body s(Yh guestFn_htab_del)en/\evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/
(reached journal_body s(Yh guestFn_htab_set)en/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
FLOOKUP(locals en)(strlit "value")=Some(Val(Yj s slot 24)))).
Proof.
intros C J N Pos Run i slot.
destruct(YeJv s t log n J N Pos Run)as(st&last&Below&R&T&K&Mem&Code&Initial&Names&At&Choice&Exit).
fold i slot in R,T,K,Initial;rewrite evaluate_eqn in Choice;cbn[YeJr evaluate_body]in Choice;destruct(eval st YeJl)as[[[test]| |]|]eqn:G in Choice;try discriminate Choice.
pose proof(branch_run YeJl YeJn YeJq st test G)as Branch;destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(YbC _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_set")YeJm body ls rt)by(exists vs;exact(conj Args(conj Look(YkC _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
unfold YeJm in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;
change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(YeJk 24))as[v|]eqn:E in Args;[|discriminate Args];rewrite(YeJo st slot 24 v R E)in Args;unfold Yj in Args;rewrite Mem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_intror(conj Site(conj Ev eq_refl))))))).
- destruct(YbC _ _ _ _ _ Choice Logic.I)as(vs&body&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(Enter:QJ.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(YkC _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_introl(conj Site Ev)))))).
Qed.
End QJO.

Module Qax2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qawd Qaq Qak Qth QAE QaC Qawn Qyw Qas Qad QaO QaI QZ Qcp QiH Qkk QQ QN QT QU Qae QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeLa {F}(s t:state 64 F)log count outer prior:
count<=YbE ->w2n log+YJ<=dimword 64 ->
(forall x,YB log YJ x ->memory t x=memory s x) ->
Yxu s log count outer prior ->Yxu t log count outer prior.
Proof.
intros Cap Fit Keep Past i Below.
assert(Cells:forall off,off+8<=32 ->Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros off Size;destruct(YxY log i ltac:(lia)Fit)as(Pos&End).
unfold Yj;apply Keep;unfold YB;rewrite Yq by lia;lia. }
rewrite(Cells 0 ltac:(lia)),(Cells 16 ltac:(lia)),(Cells 24 ltac:(lia));apply Past;exact Below.
Qed.
Theorem YeLb {F}(s t:state 64 F)hp row log count outer prior key value ret:
YaP s hp row ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->
Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
88<=w2n log ->w2n log+YJ<=w2n(Yx row) ->w2n log+YJ<=w2n hp ->count<=YbE ->
Yxu s log count outer prior ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yxu t log count outer prior.
Proof.
intros Row H Lim M T K V Low Before Top Cap Past Run;pose proof(w2n_lt hp).
apply(YeLa s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(YGT s t hp row key value ret x(proj1 Row)H Lim M T K V Run).
exists log,YJ;refine(conj Low(conj _(conj Top(conj _ Cell)))).
- change(24<=16777216);lia.
- exact(proj1(Yfg _ row)(YeKm s hp row log YJ Row Before)_ _(conj eq_refl eq_refl)).
Qed.
Theorem YeLc {F}(s t:state 64 F)hp row log count outer prior ret:
YaP s hp row ->code s=Yi ->Ya s(strlit "t")(Yx row) ->
w2n log+YJ<=w2n(Yx row) ->count<=YbE ->
Yxu s log count outer prior ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
Yxu t log count outer prior.
Proof.
intros Row C T Before Cap Past Run;pose proof(w2n_lt(Yx row)).
apply(YeLa s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(YvG s t row hp ret(proj1 Row)C T Run);intros(b&n&Seg&Start&End).
pose proof(YeKm s hp row log YJ Row Before log YJ b n(conj eq_refl eq_refl)Seg)as Apart.
unfold YB in Cell;unfold YU in Apart;destruct Apart;lia.
Qed.
End Qax2.

Module QIN.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QQ Qawh QZD Qcp Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qawn QIE Qaq QzD Qw2 QaH QlS Qnw QZe QeE Qa9 QIw QeP Qawz QHU Qkk Qyw Qnq Qmn Qah QlP QkU QaI QaC Qax2.
Definition YeLd tx log outer prior b n:=YeLJ tx outer prior b n \/(b=log/\n=YJ).
Definition YeLe {F}(en:state 64 F)tx hp log outer prior:=
exists r,Ya en(strlit "t")(Yx r) /\Ybe en hp r/\Yav(YeLd tx log outer prior)r.
Theorem YeLf {F}(s t:state 64 F)tx hp log buf outer prior rv:
YmG s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+YJ<=w2n hp ->
mapped s ->YeLe s tx hp log outer prior ->
((exists addr value,Ya s(strlit "key")addr/\Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top,w2n hp<=w2n top/\YmG t tx top log buf outer prior/\
forall x,YB log YJ x ->memory t x=memory s x.
Proof.
intros Dir Low End LoJ LogEnd M(r&T&R&Apart) [ (addr&v&K&V&SetRun)|Del].
all:pose proof Dir as(_&_&_&A&H&Fit&_).
- destruct(YeLL s t tx hp log buf outer prior r addr v rv Dir Low End R ltac:(intros b n c k Reg Seg;exact(Apart b n c k(or_introl Reg)Seg))M T K V SetRun)as(top&Grow&Done).
exists top;refine(conj Grow(conj Done _));intros x Cell.
apply(YGT s t hp r addr v rv x R H Fit M T K V SetRun).
exists log,YJ;refine(conj LoJ(conj _(conj LogEnd(conj _ Cell)))).
+change(24<=16777216);lia.
+exact(proj1(Yfg _ r)Apart log YJ(or_intror(conj eq_refl eq_refl))).
- pose proof(YvG s t r hp rv R(proj1 M)T Del)as Writes.
assert(Keep:forall b n x,YeLd tx log outer prior b n ->YB b n x ->memory t x=memory s x).
{ intros b n x Reg Cell;apply Writes;intros(c&k&Seg&Start&Finish);pose proof(Apart b n c k Reg Seg)as Sep.
unfold YB in Cell;unfold YU in Sep;destruct Sep;lia. }
exists hp;split;[lia|split;[|intros x Cell;exact(Keep log YJ x(or_intror(conj eq_refl eq_refl))Cell)]].
destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
refine(YeLK s t tx hp hp log buf outer prior Dir End _ A(conj(N.le_refl _)Fit)_ D B _).
+unfold Yo;rewrite(QlP.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact H.
+intros k[<-|[<-|[<-|[]]]];[apply(QlP.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Del)| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)];
[exact(Yap _ _ Jt(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)|exact(Yap _ _ Ct(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)].
+intros b n x Seg Cell;exact(Keep b n x(or_introl Seg)Cell).
Qed.
End QIN.

Module Qax3.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qaf Qa0 ProtectedGlobal QiZ.
Import QKh.
Theorem YeLg {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->YmG s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->88<=w2n log ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=YbE ->
Yxu s log(w2n n)outer prior ->YkS s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in Yj s(YgQ log i)0=Word(Yx outer) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord i) /\(forall x,YB log YJ x ->memory t x=memory s x) /\exists top row,w2n hp<=w2n top/\Yx row=Yx outer/\
YmG t tx top log buf row prior/\Yxu t log(w2n i)row prior/\YkS t log(w2n i)top row.
Proof.
intros M Dir Tx Order Low Count(Pos&Cap)Ptrs Keys i Target Run;split;[exact(YeLY s t n M Count Run)|].
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key&K0&Reg).
pose proof Dir as(_&_&_&_&_&_&J&_& (R&Log&_) &_).
pose proof(YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(YeJw s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en&fin&rv&T&K&Before&After&Branch).
pose proof(YeLU s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
assert(Result:exists top row,w2n hp<=w2n top/\YeLN outer row hp/\YeLM en fin hp outer/\YmG fin tx top log buf row prior).
{ destruct Branch as[(At&Del)|(At&SetRun&ptr&V0&V&Own)].
- destruct(YeLX en fin tx hp log buf outer prior rv Den Tx Order(YP _ _(proj1 M)_ _ At)T Del)as(Keep&Done).
exists hp,outer;exact(conj(N.le_refl _)(conj(or_introl eq_refl)(conj Keep Done))).
- exact(YeLW en fin tx hp log buf outer prior key ptr rv Den Tx Order(path_mapped _ _ _ _ M At)T K V Own Reg SetRun). }
destruct Result as(top&row&Grow&Form&Keep&Done).
pose proof(YeLT fin t _ _ _ _ _ _ After Done)as Dt.
pose proof Dt as(_&_&_&_&_&_&_&_& (New&_) &_).
assert(Word:YeLM s t hp outer).
{ intros b k x B Len End Apart Cell;change(memory(Yl t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Keep b k x B Len End Apart Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
destruct(YeLV s t log(w2n n)(w2n i)hp top outer row prior Low Log Cap ltac:(lia)R New Grow Form Word Keys Ptrs)as(KeysT&PtrT).
split;[intros x Cell;exact(Word log YJ x Low ltac:(change(24<=16777216);lia)ltac:(lia)(YeKm s hp outer log YJ R Log)Cell)|].
exists top,row;refine(conj Grow(conj _(conj Dt(conj PtrT KeysT))));destruct Form as[->|(ns&ord& ->)];reflexivity.
Qed.
End Qax3.

Module QKz.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB Qax3.
Definition YeLh {F}(s t:state 64 F)log:=forall x,YB log YJ x ->memory t x=memory s x.
End QKz.

Module QED.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.

Import QJO QkU.
Local Opaque guestAst.
Definition Yss {F}(s:state 64 F)log count(allowed:word 64 ->word 64 ->Prop):=
forall i,w2n i<count ->exists tab key old,
Yj s(YgQ log i)0=Word tab/\Yj s(YgQ log i)8=Word key/\
Yj s(YgQ log i)24=Word old/\allowed tab key.

Lemma YeLi {F}(s:state 64 F)log A:Yss s log 0 A.
Proof. intros i I;lia. Qed.

Theorem YeLj {F} root(start s t:state 64 F)deleting tail log n tab key flag old ret A:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->w2n log+YJ<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
Yss s log(w2n n)A ->A tab key ->
reached root start(Ye4i deleting tail)s ->evaluate(Ye4i deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
globals z=globals s/\Yss z log(w2n n+1)A.
Proof.
intros J N Cap Room T K O Hist Good Site Run.
destruct(Ye4j _ _ _ _ _ _ _ _ _ _ _ _ _ J N Cap Room T K O Site Run)
as(z&fin&Z&Ev&Exit&G& (Tab&Key&Flag&Old) &Frame).
exists z,fin;refine(conj Z(conj Ev(conj Exit(conj G _)))).
intros i Below;destruct(classic(i=n))as[->|Ne].
- exists tab,key,old;auto.
- assert(Lt:w2n i<w2n n)by(assert(w2n i<>w2n n)by(intro E;apply Ne;rewrite<-(n2w_w2n i),<-(n2w_w2n n);now rewrite E);lia).
destruct(Hist i Lt)as(a&k&v&H1&H2&H3&H4).
exists a,k,v;rewrite !(Frame i _ Lt)by lia;auto.
Qed.
End QED.

Module QHZ.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED.
Lemma YeLk {F}(s t:state 64 F)log count n A:
Yss s log n A ->count<=n ->n<=YbE ->w2n log+YJ<=dimword 64 ->
YeLh s t log ->Yss t log count A.
Proof.
intros Hist Cut Cap Fit Keep i I;destruct(Hist i ltac:(lia))as(tab&key&old&T&K&V&Ok).
assert(Word:forall off,off+8<=32 ->Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros off Size;destruct(YxY log i ltac:(lia)Fit)as(Pos&End).
unfold Yj;apply Keep;unfold YB;rewrite Yq by lia;lia. }
exists tab,key,old;rewrite !(Word _)by lia;auto.
Qed.
End QHZ.

Module Qax4.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QQ Qawh QZD Qcp Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qawn QIE Qaq QzD Qw2 QaH QlS Qnw QZe QeE Qa9 QIw QeP Qawz QHU Qkk Qyw Qnq Qmn Qah QlP QkU QaI QaC Qax2.

Import QIN.
Definition YeLl {F}(en fin:state 64 F)rv:=
(exists k v,Ya en(strlit "key")k/\Ya en(strlit "value")v/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin).
Lemma YeLm {F}(s t:state 64 F)hp row base len rv:
Ybe s hp row ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx row) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->Yav(fun b n=>b=base/\n=len)row ->YeLl s t rv ->
forall x,YB base len x ->memory t x=memory s x.
Proof.
intros R H Fit M T Lo Size End Apart[(k&v&K&V&SetRun)|Del]x Cell.
- apply(YGT s t hp row k v rv x R H Fit M T K V SetRun).
exists base,len;exact(conj Lo(conj Size(conj End(conj(proj1(Yfg _ row)Apart base len(conj eq_refl eq_refl))Cell)))).
- apply(YvG s t row hp rv R(proj1 M)T Del);intros(b&n&Seg&Start&Finish).
pose proof(Apart base len b n(conj eq_refl eq_refl)Seg)as Sep.
unfold YB in Cell;unfold YU in Sep;destruct Sep;lia.
Qed.
Theorem YeLn {F}(s t:state 64 F)tx hp log buf outer rows rv:
YmG s tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->mapped s ->
(YeLe s tx hp log outer rows \/
exists r,YaP s hp r/\Ya s(strlit "t")(Yx r) /\w2n tx+72<=w2n(Yx r)) ->
YeLl s t rv ->forall x,YB tx 72 x ->memory t x=memory s x.
Proof.
intros(_&_&_&_&H&Fit&_)Low End M[(r&T&R&Apart)|(r&R&T&Order)]Run.
- refine(YeLm s t hp r tx 72 rv R H Fit M T Low ltac:(lia)End _ Run).
intros b n c k E S;exact(Apart b n c k(or_introl(or_introl E))S).
- exact(YeLm s t hp r tx 72 rv(proj1 R)H Fit M T Low ltac:(lia)End(YeKm s hp r tx 72 R Order)Run).
Qed.
End Qax4.

Module Qax5.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qaf Qa0 ProtectedGlobal QiZ.
Import QKh.

Import Qax3 Qax4.
Lemma YeLo {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->YmG s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=YbE ->
Yxu s log(w2n n)outer prior ->YkS s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in Yj s(YgQ log i)0=Word(Yx outer) ->evaluate(journal_body,s)=(None,t) ->
forall x,YB tx 72 x ->memory t x=memory s x.
Proof.
intros M Dir Tx Order Count(Pos&Cap)Ptrs Keys i Target Run.
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key&K0&Reg).
pose proof Dir as(_&_&_&_&H&Fit&J&_& (R&Log&_) &_).
pose proof(YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(YeJw s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en&fin&rv&T&K&Before&After&Branch).
pose proof(YeLU s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
pose proof Den as(_&_&_&_&_&_&_&_& (Re&_) &_).
assert(Fin:forall x,YB tx 72 x ->memory fin x=memory en x).
{ destruct Branch as[(At&Del)|(At&SetRun&ptr&V0&V&Own)].
- apply(YeLn en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_intror Del)).
- apply(YeLn en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_introl(ex_intro _ key(ex_intro _ ptr(conj K(conj V SetRun)))))). }
intros x Cell;change(memory(Yl t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Fin x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before).
Qed.
End Qax5.

Module QHy.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB Qax3.

Import Qax5 QKz.
Definition YeLp {F}(s t:state 64 F)tx log:=forall x,
YB tx 72 x \/YB log YJ x ->memory t x=memory s x.
End QHy.

Module Qax6.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah Qa9 QIE QEZ QAa Qay QaR QapG Qb1 Qbt Qbd.

Import QIN QaQ QacS QaA QaC QaH QaW.
Definition YeLq {F}(s:state 64 F)bs tx msg tab:=exists base rows spec,
((base=bs/\rows=List.app block_rows[YaF]) \/(base=tx/\rows=tx_rows) \/(base=msg/\rows=message_access_rows)) /\
List.In spec rows/\Yan s base(record_offset spec)tab.

Lemma YeLr {F}(s:state 64 F)base rows items spec tab:
List.Forall2(YaR s base)rows items ->List.In spec rows ->Yan s base(record_offset spec)tab ->
exists r,List.In r items/\Yx r=tab.
Proof.
intros R I(_&Read);destruct(Ybl s base rows items spec R I)as(pre&r&post& -> & (_&Eq) &_).
exists r;split;[apply List.in_or_app;right;left;reflexivity|congruence].
Qed.

Theorem YeLs {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns tab:
Y7 s bs tx msg fence first owns ->owns tx 72 ->owns log YJ ->
(forall r,List.In r prior ->forall b n,YZ r b n ->owns b n) ->
YmG s tx hp log key outer prior ->Ya s(strlit "t")tab ->tab<>Yx outer ->
YeLq s bs tx msg tab ->YeLe s tx hp log outer prior.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)Tx Log Covered
(_&Slot&_&_&H&_&_&_& (R&_) &_)T Other(base&specs&spec&Which&InSpec&Entry).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(items:=List.app(List.app old fresh)warm)in*.
assert(Member:exists r,List.In r items/\Yx r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(YeLr s bs _ _ spec tab Bl InSpec Entry)as(r&I&E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeLr s tx _ _ spec tab Tr InSpec Entry)as(r&I&E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeLr s msg _ _ spec tab W InSpec Entry)as(r&I&E);exists r;split;[unfold items;apply List.in_or_app;auto|exact E]. }
destruct Member as(r&I&Id).
pose(os:=Build_record_table 32 20 24 8).
assert(Io:List.In os tx_rows)by(unfold tx_rows,os;cbn;tauto).
destruct(YeLr s tx _ _ os(Yx outer)Tr Io Slot)as(o&O&Address).
assert(Oi:List.In o items)by(unfold items;apply List.in_or_app;left;apply List.in_or_app;auto).
assert(Eq:o=outer)by(exact(Y5U s hp hp o outer(proj1(proj1 Group o Oi))(proj1 R)Address));subst o.
destruct(proj1 Group r I)as(Ready&Apart).
exists r;refine(conj _(conj Ready _));[rewrite Id;exact T|].
intros b n c k[[(-> & ->)|[Seg|(q&Q&Seg)]]|(-> & ->)]S.
- exact(Apart _ _ _ _ Tx S).
- exact(proj2 Group r outer I Oi ltac:(congruence)_ _ _ _ Seg S).
- exact(Apart _ _ _ _(Covered q Q b n Seg)S).
- exact(Apart _ _ _ _ Log S).
Qed.
End Qax6.

Module Qax7.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.

Import Qck QaT Qax Qao QcP.
Definition journal_name f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "jdel").
Definition journal_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>journal_name f|_=>false end.
Definition YeLt off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition YeLu(f:funname)(x:exp 64):bool:=
match x with
|panLang.Load One(Op asm.Add[Var Global g;Const off])=>bool_decide(g=strlit "ts")&&
((w2n off=?64)|| (bool_decide(f=strlit "jset")&&((w2n off=?16)||(w2n off=?48))))
|Var Local g=>bool_decide(g=strlit "outer")||(bool_decide(f=strlit "jset")&&bool_decide(g=strlit "inner"))
|_=>false end.
Definition YeLv(p:prog 64):bool:=match p with
|panLang.Call _ f(x::_)=>YeLu f x|_=>false end.
Definition YeLw(p:prog 64):bool:=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")|_=>false end.
Example journal_origin_checks:
forallb(YqF YeLw journal_name)(functions guestAst)=true/\
forallb(YaG(YhU YeLw(fun _=>false))(fun _=>true))(functions guestAst)=true/\
forallb YeLv(YeZ journal_call QG.entry_call)=true/\
List.length(YeZ journal_call QG.entry_call)=7%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeLx {F}(start en:state 64 F)body:
code start=Yi ->(body=Yh guestFn_jset \/body=Yh guestFn_jdel) ->
reached QG.entry_call start body en ->
exists kind f x xs caller ls rt,reached QG.entry_call start(panLang.Call kind f(x::xs))caller/\
journal_name f=true/\YeLu f x=true/\QJ.entry_call caller f(x::xs)body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros C Kind At;destruct journal_origin_checks as(Names&Parents&Sites&_).
assert(M:YeLw body=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Yf8 YeLw(fun _=>false)journal_name Names Parents QG.entry_call start en body C eq_refl eq_refl At M)
as(p&u&Seen&_& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
assert(Mark:journal_call p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact N).
pose proof(Yc5 journal_call _ _ _ _ C Seen Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)Sites p Member)as Allowed.
destruct p;try discriminate Allowed;destruct Call as[-> ->];destruct args as[|x xs];[discriminate Allowed|].
eexists;exists f,x,xs,u,ls,rt;exact(conj Seen(conj N(conj Allowed(conj Enter eq_refl)))).
Qed.
End Qax7.

Module Qax8.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah Qa9 QIE QEZ QAa Qay QaR QapG Qb1 Qbt Qbd.

Import QIN QaQ QacS QaA QaC QaH QaW.

Import Qax7 Qax6 Qao.
Lemma YeLy {F}(s:state 64 F)tx off tab:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->eval s(YeLt off)=Some(ValWord tab) ->
Yan s tx off tab.
Proof.
intros G Read;cbn[YeLt eval extra.OPT_MMAP]in Read;rewrite G in Read.
change(mem_load One(tx+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)as[D|No];[|discriminate Read].
split;[exact D|injection Read as Eq;exact Eq].
Qed.
End Qax8.

Module Qax9.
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
Import QT QU Qbf QaC QgO QH3 QaZV QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeLz:=Dec(strlit "klen")One Yd4L(Yd0P Ye4c).
Lemma YeM0 {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbE ->w2n log+YJ<=dimword 64 ->
Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start YeLz s ->evaluate(YeLz,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\
YQA s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R Ye4c root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ye4d root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
exists z,fin,(Yab hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qax9.

Module QaxA.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QarH Qawd QgO Qax9 QH3 QtN Qas QY QZ.
Definition YeM1 deleting tail:=Dec(strlit "klen")One Yd4L(Yd0P(Ye4i deleting tail)).


Theorem YeM2 {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
Yxu s log(w2n n)outer prior ->
(tab=Yx outer ->Ye4g deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr/\Yf1 prior ptr) ->
reached root start(YeM1 deleting tail)s ->evaluate(YeM1 deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\Yxu z log(w2n n+1)outer prior.
Proof.
intros M H Fit LogEnd J N Room T O Past New At Run.
unfold YeM1 in At,Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off In Size;destruct(YxY log i ltac:(lia)Bound)as(Pos&End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }
assert(History:Yxu mid log(w2n n)outer prior).
{ intros i In Table Flag;rewrite(Word i 0 In ltac:(lia))in Table;rewrite(Word i 16 In ltac:(lia))in Flag;
rewrite(Word i 24 In ltac:(lia));exact(Past i In Table Flag). }
destruct(YeJi root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret outer prior Jm Nm Room Bound Tm K Om History
ltac:(intros Id Pos;injection Id as Id;exact(New Id Pos))Record Body)as(z&fin&Next&Pub&Fz&Final).
exists z,fin;exact(conj Next(conj Pub(conj(eq_trans Frame Fz)Final))).
Qed.
End QaxA.

Module QaxB.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY.
Theorem YeM3 {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaP s hp outer ->Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior) ->
Yxu s log(w2n n)outer prior ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n n<YbE/\Yxu z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=Yx outer ->Ye4g false(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr/\Yf1 prior ptr).
{ intros Eq;apply(YeJj read mid hp outer prior tab addr x y false(proj1 M)eq_refl eq_refl
(Yh3 s read hp outer eq_refl Row)ltac:(exact(YWo s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(discriminate)ltac:(congruence)). }
assert(PastB:Yxu b log(w2n n)outer prior).
{ unfold Yxu,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(YeM2 root start b last false YFw hp log n tab(Word x)(Word y)ret outer prior Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z&fin&Next' &Pub&Fz&Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End QaxB.

Module QaxC.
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
Import Qbg QaB QT Qaag QU QaC QgO Qax9 QH3 QaZV QQ QbD QJ Qac Qag QqY Qfd QN QaZ Qad QlH Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeM4:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 5)])Skip.
Lemma YeM5 {F}(s t:state 64 F)cap:code s=Yi ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(YeM4,s)=(None,t) ->
t=s/\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold YeM4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Ya8B s t _ None C E).
Qed.
Definition YeM6:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "old")))(Const(n2w 0)).
Definition YeM7:=Seq YeM4 YeLz.
Definition YeM8:=If YeM6(panLang.Return(Const(n2w 0)))Skip.
Lemma YeM9 {F} root(start s t:state 64 F)ret:
reached root start(Seq YeM8 YeM7)s ->
evaluate(Seq YeM8 YeM7,s)=(Some(panSem.Return ret),t) ->
Yl t=Yl s \/(reached root start YeM7 s/\evaluate(YeM7,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeM8,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in G;cbn[YeM8 evaluate_body]in G;destruct(eval s YeM6)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;[rewrite(return_state _ _ _ _ G);reflexivity|rewrite evaluate_eqn in G;discriminate G].
- assert(U:u=s).
{ rewrite evaluate_eqn in G;cbn[YeM8 evaluate_body]in G;destruct(eval s YeM6)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;try congruence;destruct(_<=?_)in G;congruence. }
subst u;right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.



Definition YeMA:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq YeM8 YeM7).
Example journal_delete_shape:Yh guestFn_jdel=YeMA.
Proof. reflexivity. Qed.
Theorem YeMB {F} root(start s t:state 64 F)hp log ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/exists z fin next,
reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\
YQA s z hp next log/\
(forall k,List.In k[strlit "t";strlit "key"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M H Fit Bound J Cap At Run;rewrite journal_delete_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
destruct(YeM9 root start b last ret Next Body)as[Early|(Visit&Work)].
- left;change(Yy(Yl t)=Yy s);rewrite End,Early.
unfold Yy;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl.
- right;destruct(YaD YeM4 YeLz b last ret eq_refl Work)as(u&Guard&Tail).
destruct(YeM5 b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
assert(Path:reached root start YeLz b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tab:exists tab,Ya b(strlit "t")tab).
{ destruct(returned_decl _ _ _ _ _ _ _ Tail)as(xv&z&Read&_);unfold Yd4L in Read;cbn[increment eval extra.OPT_MMAP]in Read.
destruct(FLOOKUP(locals b)(strlit "t"))as[[[w]| |]|]eqn:Tb in Read;try discriminate Read;exists w;exact Tb. }
destruct Tab as(tab&Tb);assert(O:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YeM0 root start b last hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb O Path Tail)
as(z&fin&hp' &Seen&Pub&Last&_&Align&Range&Names&Domain&Byte&Protect&Locals).
destruct(evaluate_invariants _ _ _ _ Get)as(D&_&B&_).
exists z,fin,hp';split;[exact Seen|split;[exact Pub|split;[exact(eq_trans End Last)|]]].
split;[exact Align|split;[exact Range|split;[now rewrite Names,G|]]].
split;[rewrite Domain;exact D|split;[rewrite Byte;exact B|split]].
+intros a Away Outside;rewrite(Protect a Away Outside);exact(f_equal(fun m=>m a)Mem).
+intros k In;rewrite(Locals k ltac:(cbn[List.In]in*;tauto)).
destruct In as[<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaxC.

Module QaxD.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH3 QaxC Qax9 Qaah QaxA Qawd QarH QAE Qag Qmn QtN Qas QiH Qcp Qaf QgB Quz QY.
Theorem YeMC {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaP s hp outer ->Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior) ->
Yxu s log(w2n n)outer prior ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yy t=Yy s) \/exists z fin,reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n n<YbE/\Yxu z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_delete_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yl last=Yl b ->Yy t=Yy s).
{ intro Fm;change(Yy(Yl t)=Yy s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn YeM8)in Body;
cbn[YeM8 YeM6 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _<-;reflexivity. }
destruct(YeM9 root start b last ret Next Body)as[Same|(Visit&Work)];[left;exact(Early Same)|right].
destruct(YaD YeM4 YeLz b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeM5 b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start YeLz b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=Yx outer ->Ye4g true(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr/\Yf1 prior ptr).
{ intros Eq;apply(YeJj read mid hp outer prior tab addr x y true(proj1 M)eq_refl eq_refl
(Yh3 s read hp outer eq_refl Row)ltac:(exact(YWo s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(intros;exact Positive)ltac:(congruence)). }
assert(PastB:Yxu b log(w2n n)outer prior).
{ unfold Yxu,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(YeM2 root start b last true YKV hp log n tab(Word x)(Word y)ret outer prior Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z&fin&Next' &Pub&Fz&Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End QaxD.

Module QaxE.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qax2 Qawd Qak Qth QH3 Qeu QfF Qaf QJ Qac Qaa Qab QG QQ Qcp Qas Qad QaO QaI QZ QN QT QU Qae QY QaC.
Open Scope N_scope.
Definition YeMD(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Definition YeME f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
Definition YeMF:=checked_frame_control YeMD YeME.
Example journal_control_checked:YeMF YFw=true/\YeMF YKV=true/\YeMF(Yh guestFn_state_restore)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YeMG {F}(en:state 64 F)(log:word 64):=exists hp row key value,
YaP en hp row/\Yo en hp/\w2n hp<=w2n Yz/\Ya en(strlit "t")(Yx row) /\
Ya en(strlit "key")key/\Ya en(strlit "value")value/\w2n log+YJ<=w2n(Yx row) /\w2n log+YJ<=w2n hp.
Definition YeMH {F}(en:state 64 F)(log:word 64):=exists hp row,
YaP en hp row/\Ya en(strlit "t")(Yx row) /\w2n log+YJ<=w2n(Yx row).
Local Opaque evaluate Yi guestAst.
Theorem YeMI {F} root(start s t:state 64 F)p log count outer prior ret:
mapped start ->88<=w2n log ->count<=YbE ->YeMF p=true ->
(forall en,reached root start(Yh guestFn_htab_set)en ->YeMG en log) ->
(forall en,reached root start(Yh guestFn_htab_del)en ->YeMH en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
Yxu s log count outer prior ->Yxu t log count outer prior.
Proof.
intros M Low Cap Check Sets Deletes At Run Past.
set(P:=fun u:state 64 F=>Yxu u log count outer prior).
assert(Calls:Yxc root start P YeME).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold YeME in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Sets en Site)as(h&r&k&v&Row&H&Fit&T&K&V&Before&Top).
exact(YeLb en fin h r log count outer prior k v rv Row H Fit(path_mapped _ _ _ _ M Site)T K V Low Before Top Cap Hist Ev).
- assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h&r&Row&T&Before).
exact(YeLc en fin h r log count outer prior rv Row(YP _ _(proj1 M)_ _ Site)T Before Cap Hist Ev). }
assert(Global:forall q,YeMD q=true ->YFp root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[x|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _<-;exact Hist. }
exact(YLm root start P(proj1 M)YeMD YeME Calls Global p Check s t _ At Run Logic.I Past).
Qed.
End QaxE.

Module QaxF.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QarH Qawd QgO Qax9 QH3 QtN Qas QY QZ QaxA QHU QGp Qcp Qdz Qdj QaH Qaw.
Lemma YeMJ {F}(s:state 64 F)hp row bytes:
YaP s hp row ->Ya s(strlit "t")(Yx row) ->eval s Yd4L=Some(ValWord bytes) ->
w2n bytes=Yau row.
Proof.
intros((_&Wide&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)T Read.
destruct Lay as(_&_&_&_&_& (_&Size) &_).
unfold Yd4L in Read;cbn[increment eval extra.OPT_MMAP]in Read;rewrite T in Read.
change(mem_load One(Yx row+(n2w 0+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord bytes))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)in Read;[|discriminate Read].
unfold Yj in Size;rewrite Size in Read;injection Read as<-;destruct Wide as[[->|[->|[->| ->]]]| ->];reflexivity.
Qed.
Theorem YeMK {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->YaP s hp outer ->YkS s log(w2n n)hp outer ->
reached root start(YeM1 deleting tail)s ->evaluate(YeM1 deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s Yd4L=Some(ValWord bytes) /\reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n hp+w2n bytes<=w2n(Yab hp bytes)<=w2n Yz/\Yo z(Yab hp bytes) /\YkS z log(w2n n+1)(Yab hp bytes)outer.
Proof.
intros M H Fit LogEnd J N Room T O Align Row Past At Run.
unfold YeM1 in At,Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off In Size;destruct(YxY log i ltac:(lia)Bound)as(Pos&End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }
destruct(Ye4j root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Fz&Names& (Target&Copy&_) &Keep).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yo;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
intros i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key&K0&Reg);exists key;split.
+rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+exact(Y7p hp outer key(Yab hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeLQ s hp outer(Yab hp bytes)Row Align).
+unfold Yab;apply aligned_align.
+rewrite Id in T;rewrite<-(YeMJ s hp outer bytes Row T Read);exact Span.
Qed.
End QaxF.

Module QaxG.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp QaxF.
Theorem YeML {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaP s hp outer ->aligned 3 hp ->
YkS s log(w2n n)hp outer ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n n<YbE/\w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yo z top/\YkS z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YkS b log(w2n n)hp outer).
{ unfold YkS,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaP b hp outer)by(exact(YhG s b hp outer Mem Dom Byte Row)).
destruct(YeMK root start b last false YFw hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe).
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
End QaxG.

Module QaxH.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH3 QaxC Qax9 Qaah QaxA Qawd QarH QAE Qag Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp QaxF.
Theorem YeMM {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaP s hp outer ->aligned 3 hp ->
YkS s log(w2n n)hp outer ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yy t=Yy s) \/exists top z fin,reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n n<YbE/\w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yo z top/\YkS z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_delete_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yl last=Yl b ->Yy t=Yy s).
{ intro Fm;change(Yy(Yl t)=Yy s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn YeM8)in Body;
cbn[YeM8 YeM6 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _<-;reflexivity. }
destruct(YeM9 root start b last ret Next Body)as[Same|(Visit&Work)];[left;exact(Early Same)|right].
destruct(YaD YeM4 YeLz b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeM5 b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start YeLz b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:YkS b log(w2n n)hp outer).
{ unfold YkS,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaP b hp outer)by(exact(YhG s b hp outer Mem Dom Byte Row)).
destruct(YeMK root start b last true YKV hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe).
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
End QaxH.

Module QaxI.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QaxB QaxD QaxE Qab Qaa Qag QH3.
Definition YAk {F} root(s:state 64 F)log:=
(forall en,reached root s(Yh guestFn_htab_set)en ->YeMG en log) /\
(forall en,reached root s(Yh guestFn_htab_del)en ->YeMH en log).
Theorem YeMN {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaP s hp outer ->Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior) ->
Yxu s log(w2n n)outer prior ->88<=w2n log ->YAk(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Yxu t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low(Sets&Deletes)Run.
destruct(YeM3(Yh guestFn_jset)s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as(z&fin&At&Pub&Frame&Room&Hist).
pose proof(YeMI(Yh guestFn_jset)s z fin YFw log(w2n n+1)outer prior ret
M Low ltac:(lia) (proj1 journal_control_checked)Sets Deletes At Pub Hist)as Final.
change(Yxu(Yl t)log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
Theorem YeMO {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaP s hp outer ->Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf1 prior) ->
Yxu s log(w2n n)outer prior ->88<=w2n log ->YAk(Yh guestFn_jdel)s log ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yy t=Yy s) \/Yxu t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low(Sets&Deletes)Run.
destruct(YeMC(Yh guestFn_jdel)s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as[Same|(z&fin&At&Pub&Frame&Room&Hist)];[left;exact Same|right].
pose proof(YeMI(Yh guestFn_jdel)s z fin YKV log(w2n n+1)outer prior ret
M Low ltac:(lia) (proj1(proj2 journal_control_checked))Sets Deletes At Pub Hist)as Final.
change(Yxu(Yl t)log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
End QaxI.

Module QaxJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qax2 Qawd Qak Qth QH3 Qeu QfF Qaf QJ Qac Qaa Qab QG QQ Qcp Qas Qad QaO QaI QZ QN QT QU Qae QY QaC.
Open Scope N_scope.
Import QaxE Qaq Qawn Qyw Qkk.
Local Opaque evaluate Yi guestAst.
Theorem YeMP {F} root(start s t:state 64 F)p log x ret:
mapped start ->88<=w2n log ->YB log YJ x ->YeMF p=true ->
(forall en,reached root start(Yh guestFn_htab_set)en ->YeMG en log) ->
(forall en,reached root start(Yh guestFn_htab_del)en ->YeMH en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t x=memory s x.
Proof.
intros M Low Cell Check Sets Deletes At Run.
set(P:=fun u:state 64 F=>memory u x=memory s x).
assert(Calls:Yxc root start P YeME).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold YeME in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Sets en Site)as(h&r&k&v&Row&H&Fit&T&K&V&Before&Top).
unfold P in*;rewrite<-Hist;apply(YGT en fin h r k v rv x(proj1 Row)H Fit(path_mapped _ _ _ _ M Site)T K V Ev).
exists log,YJ;refine(conj Low(conj _(conj Top(conj _ Cell)))).
+change(24<=16777216);lia.
+exact(proj1(Yfg _ r)(YeKm en h r log YJ Row Before)_ _(conj eq_refl eq_refl)).
- assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h&r&Row&T&Before).
unfold P in*;rewrite<-Hist;apply(YvG en fin r h rv(proj1 Row)(YP _ _(proj1 M)_ _ Site)T Ev).
intros(b&len&Seg&Start&End);pose proof(YeKm en h r log YJ Row Before log YJ b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YB in Cell;unfold YU in Apart;destruct Apart;lia. }
assert(Global:forall q,YeMD q=true ->YFp root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[value|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _<-;exact Hist. }
exact(YLm root start P(proj1 M)YeMD YeME Calls Global p Check s t _ At Run Logic.I eq_refl).
Qed.
End QaxJ.

Module QaxK.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QarH Qawd QgO Qax9 QH3 QtN Qas QY QZ QaxA QHU QGp Qcp Qdz Qdj QaH Qaw QED.
Theorem YeMQ {F} root(start s t:state 64 F)deleting tail hp log n tab flag(old:word 64)ret(A:word 64 ->word 64 ->Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
A tab hp ->Yss s log(w2n n)A ->
reached root start(YeM1 deleting tail)s ->evaluate(YeM1 deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s Yd4L=Some(ValWord bytes) /\reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n hp+w2n bytes<=w2n(Yab hp bytes)<=w2n Yz/\Yo z(Yab hp bytes) /\Yss z log(w2n n+1)A.
Proof.
intros M H Fit LogEnd J N Room T O Good Past At Run.
unfold YeM1 in At,Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off In Size;destruct(YxY log i ltac:(lia)Bound)as(Pos&End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }

assert(Hist:Yss mid log(w2n n)A).
{ intros i I;destruct(Past i I)as(a&k&v&Tab&Key&Saved&Allowed).
exists a,k,v;rewrite !(Word i _ I)by lia;auto. }
destruct(YeLj root start mid done_ deleting tail log n tab hp flag old ret A Jm Nm Room Bound Tm K Om Hist Good Record Body)
as(z&fin&Next&Pub&Fz&Names&Targets).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ Targets)))))).
unfold Yo;rewrite Names,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaxK.

Module QaxL.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QaxB QaxD QaxE Qab Qaa Qag QH3.

Import QaxG QaxH QaxI QaxJ QGp QHU QAE QZ QaO.
Lemma YeMR {F} root(start z fin t:state 64 F)p log count top outer ret:
mapped start ->88<=w2n log ->w2n log+YJ<=dimword 64 ->count<=YbE ->
YAk root start log ->YeMF p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->YkS z log count top outer ->
YkS t log count top outer.
Proof.
intros M Low Fit Cap(Sets&Dels)Check Site Run Exit Past.
refine(YKZ z t log count count top top outer outer ltac:(lia)eq_refl _(fun k R=>R)Past).
intros i off Below Off;unfold Yj;change(Yj(Yl t)(YgQ log i)off=Yj z(YgQ log i)off);rewrite Exit.
assert(Cell:Qaq.YB log YJ(YgQ log i+n2w off)%w).
{ destruct(YxY log i ltac:(lia)Fit)as(Pos&End).
unfold Qaq.YB;rewrite Yq by lia;destruct Off;lia. }
exact(YeMP root start z fin p log _ ret M Low Cell Check Sets Dels Site Run).
Qed.
End QaxL.

Module QaxM.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp QaxF QED QaxK QaxH QaxL QaxI QaxJ QaxE Qaq QH3 QaxD.
Theorem YeMS {F} root(start s t:state 64 F)hp log n tab ret(A:word 64 ->word 64 ->Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
A tab hp ->Yss s log(w2n n)A ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n n<YbE/\w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yo z top/\Yss z log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Yss b log(w2n n)A).
{ unfold Yss,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(YeMQ root start b last false YFw hp log n tab(Word x)y ret A Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe).
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
Import QH3 QaxC Qax9 Qaah QaxA Qawd QarH QAE Qag Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp QaxF.
Theorem YeMT {F} root(start s t:state 64 F)hp log n tab ret(A:word 64 ->word 64 ->Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
A tab hp ->Yss s log(w2n n)A ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yy t=Yy s) \/exists top z fin,reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n n<YbE/\w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yo z top/\Yss z log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_delete_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yl last=Yl b ->Yy t=Yy s).
{ intro Fm;change(Yy(Yl t)=Yy s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn YeM8)in Body;
cbn[YeM8 YeM6 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _<-;reflexivity. }
destruct(YeM9 root start b last ret Next Body)as[Same|(Visit&Work)];[left;exact(Early Same)|right].
destruct(YaD YeM4 YeLz b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeM5 b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start YeLz b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:Yss b log(w2n n)A).
{ unfold Yss,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(YeMQ root start b last true YKV hp log n tab(Word x)y ret A Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe).
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
End QaxM.

Module QaxN.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QaxB QaxD QaxE Qab Qaa Qag QH3.

Import QaxG QaxH QaxI QaxJ QGp QHU QAE QZ QaO QED QaxM.
Lemma YeMU {F} root(start z fin t:state 64 F)p log count(A:word 64 ->word 64 ->Prop)ret:
mapped start ->88<=w2n log ->w2n log+YJ<=dimword 64 ->count<=YbE ->
YAk root start log ->YeMF p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->Yss z log count A ->
Yss t log count A.
Proof.
intros M Low Fit Cap(Sets&Dels)Check Site Run Exit Past.
intros i Below;destruct(Past i Below)as(a&k&v&Tab&Key&Saved&Allowed).
assert(Kept:forall off,off+8<=32 ->Yj t(YgQ log i)off=Yj z(YgQ log i)off).
{ intros off Off;unfold Yj;change(Yj(Yl t)(YgQ log i)off=Yj z(YgQ log i)off);rewrite Exit.
assert(Cell:Qaq.YB log YJ(YgQ log i+n2w off)%w).
{ destruct(YxY log i ltac:(lia)Fit)as(Pos&End).
unfold Qaq.YB;rewrite Yq by lia;lia. }
exact(YeMP root start z fin p log _ ret M Low Cell Check Sets Dels Site Run). }
exists a,k,v;rewrite !(Kept _)by lia;auto.
Qed.
Theorem YeMV {F}(s t:state 64 F)hp log n tab ret(A:word 64 ->word 64 ->Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->A tab hp ->
Yss s log(w2n n)A ->88<=w2n log ->YAk(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z,reached(Yh guestFn_jset)s YFw z/\Yo z top/\w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yss t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(YeMS _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as(top&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys).
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(YeMU _ s z fin t YFw log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Site Ev Exit Keys).
Qed.
Theorem YeMW {F}(s t:state 64 F)hp log n tab ret(A:word 64 ->word 64 ->Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->A tab hp ->
Yss s log(w2n n)A ->88<=w2n log ->YAk(Yh guestFn_jdel)s log ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/exists top z,reached(Yh guestFn_jdel)s YKV z/\Yo z top/\w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yss t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(YeMT _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as[Same|(top&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys)];[left;exact Same|right].
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(YeMU _ s z fin t YKV log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Site Ev Exit Keys).
Qed.
End QaxN.

Module QDy.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah Qa9 QIE QEZ QAa Qay QaR QapG Qb1 Qbt Qbd.

Import QIN QaQ QacS QaA QaC QaH QaW.

Import Qax7 Qax6 Qao.

Import Qax8 QaxN QED QaxI QH3 QaT.
Definition Yv6 {F}(en:state 64 F)tx(outer:word 64)prior(tab key:word 64):Prop:=
(exists off,List.In off[16;48;64] /\Yan en tx off tab) \/tab=outer \/Yf1 prior tab.
End QDy.

Module QaxO.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ Qax6 QaR.

Import QDy QaW QaQ QaH.

Import QHy Qbi.
Lemma YeMX {F}(s t:state 64 F)tx log off tab:
w2n tx+72<=dimword 64 ->off+8<=72 ->memaddrs t=memaddrs s ->YeLp s t tx log ->
Yan s tx off tab ->Yan t tx off tab.
Proof.
intros Room Size D Save(Access&Val);split;[rewrite D;exact Access|].
assert(Cell:YB tx 72(tx+n2w off)%w)by(unfold YB;rewrite Yq by lia;lia).
unfold Yj in*;rewrite(Save _(or_introl Cell));exact Val.
Qed.
End QaxO.

Module QaxP.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ Qax6 QaR.

Import QDy QaW QaQ QaH.

Import QHy Qbi.

Import QaxO.
Definition YeMY(top:word 64)(old:table_instance)(next:word 64)(row:table_instance):=
Yx row=Yx old/\Yau row=Yau old/\w2n top<=w2n next/\
forall b len,YZ row b len ->YZ old b len \/w2n top<=w2n b.




Lemma YeMZ top old next row key:YeMY top old next row ->
YXs top old key ->YXs next row key.
Proof.
intros(Id&Size&Grow&Regions)(stop&A&B&Fits&Low&Apart).
exists stop;split;[exact A|split;[exact B|split;[rewrite Size;exact Fits|split;[lia|]]]].
intros b len Seg;destruct(Regions b len Seg)as[S|Fresh];[exact(Apart b len S)|left;lia].
Qed.














Lemma YeMa {F}(s:state 64 F)hp row next nodes order:
YaP s next(QpK.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
YeMY hp row next(QpK.relocated_row row hp nodes order).
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Grow.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
split;[reflexivity|split;[reflexivity|split;[exact Grow|]]].
intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- left;left;auto.
- right;apply N.le_refl.
- right;cbn[QpK.relocated_row Yx table_arrays_at array_keys array_nodes array_order]in*;lia.
- right;cbn[QpK.relocated_row Yx table_arrays_at array_keys array_nodes array_order]in*;lia.
Qed.
Theorem YeMb {F}(s t:state 64 F)tx log count oldcount hp next oldrows rows:
count<=oldcount ->oldcount<=YbE ->w2n log+YJ<=dimword 64 ->
YeLp s t tx log ->
(forall r,List.In r oldrows ->w2n tx+72<=w2n(Yx r) /\YkS s log oldcount hp r) ->
(forall r,List.In r rows ->exists old,List.In old oldrows/\YeMY hp old next r) ->
forall r,List.In r rows ->w2n tx+72<=w2n(Yx r) /\YkS t log count next r.
Proof.
intros Le Cap Fit Frame Hist Move r I;destruct(Move r I)as(old&O&Line).
destruct(Hist old O)as(Low&Keys);pose proof Line as(Id&_);split;[rewrite Id;exact Low|].
apply(YKZ s t log count oldcount hp next old r Le Id);[|intros k;exact(YeMZ hp old next r k Line)|exact Keys].
intros i off Lt Off;assert(Size:off+8<=32)by(destruct Off as[->| ->];lia).
destruct(YxY log i ltac:(lia)Fit)as(Pos&End).
unfold Yj;apply Frame;right;unfold YB;rewrite Yq by lia;lia.
Qed.
End QaxP.

Module QaxQ.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qawe QkU QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE Qaq QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz Qawx.
Lemma YeMc prior src row:
List.In src prior ->Yx row=Yx src ->Yau row=32 ->Yau src=32 ->
forall ptr,Yf1(row::YeLD row prior)ptr<->Yf1 prior ptr.
Proof.
intros In Id W S ptr;split.
- intros(q& [<-|Other] &A&Width);[exists src;split;[exact In|split;congruence]|].
exists q;apply YeLE in Other;exact(conj(proj1 Other)(conj A Width)).
- intros(q&I&A&Width);destruct(classic(Yx q=Yx row))as[Eq|Ne].
+exists row;split;[left;reflexivity|split;congruence].
+exists q;split;[right;apply YeLE;auto|auto].
Qed.
Theorem YeMd {F}(s t:state 64 F)tx hp top log buf outer prior src row:
YmG s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(Yx src) ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->YeLM s t hp src ->
YeLN src row hp ->YaP t top row ->
YmG t tx top log buf outer(row::YeLD row prior).
Proof.
intros Dir In Tx Order Pt A Size G Dom Byte Keep Form New.
destruct Dir as(Ts& (Slot&Tab) &Base&Align&H&Fit&J&Cap&Dir&Owned).
pose proof Dir as(R&JL&Old&Pairs).
destruct(Old src In)as(Src& (Width&Buf) &L&Sep).
assert(Id:Yx row=Yx src/\Yau row=32)by(destruct Form as[->|(ns&ord& ->)];exact(conj eq_refl Width)).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(YiI s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:Yan t tx 32(Yx outer)).
{ split;[rewrite Dom;exact Slot|unfold Yj in*;rewrite(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(YeKm s hp src tx 72 Src Order)|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Cells:forall q,YaP s hp q ->Yav(YZ q)src ->forall b n x,YZ q b n ->YB b n x ->memory t x=memory s x).
{ intros q((Low&Wide&W&Rep) &_)Apart b n x Seg Cell.
destruct(YcA s hp _ _ _ _ Rep Low W b n Seg)as(B&Len&End).
exact(Keep b n x B Len End ltac:(intros c k d l[-> ->]D;exact(Apart b n d l Seg D))Cell). }
assert(Peers:forall q,YaP s hp q ->Yav(YZ q)src ->YaP t top q/\Yav(YZ q)row).
{ intros q Q Apart;split.
- apply(YqI t hp top q);[exact(Yep s t hp q Q Dom Byte(Cells q Q Apart))|lia].
- destruct Form as[->|(ns&ord& ->)];[exact Apart|];intros b n c k Seg Sg.
exact(Yd7C t src hp ns ord top b n(proj1 New)(YiI s hp q b n Q Seg)
(Apart b n _ _ Seg(or_introl(conj eq_refl eq_refl)))b n c k(conj eq_refl eq_refl)Sg). }
pose proof(YeLF s t hp top log buf outer prior src row Dir In(proj1 Id)(proj2 Id)(proj1(Peers outer R Sep))New
ltac:(intros q Q _ Apart;exact(Peers q Q Apart)))as Done.
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done _)))))))));try lia;try(rewrite G by(cbn;tauto);assumption).
destruct(YWo s t hp outer _ _ R Dom(Cells outer R Sep)Owned)as(ns&nx&N1&N2&Rows).
exists ns,nx;refine(conj N1(conj N2 _));intros i value B Tg Vl;apply(proj2(YeMc prior src row In(proj1 Id)(proj2 Id)Width value));exact(Rows i value B Tg Vl).
Qed.
End QaxQ.
