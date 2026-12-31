From Candidate Require Import ProofBatch0006 ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0055 ProofBatch0071 ProofBatch0047 ProofBatch0019 ProofBatch0040 ProofBatch0011 ProofBatch0002 ProofBatch0028 ProofBatch0024 ProofBatch0051 ProofBatch0023 ProofBatch0012 ProofBatch0054 ProofBatch0058 ProofBatch0056 ProofBatch0046 ProofBatch0018 ProofBatch0004 ProofBatch0035 ProofBatch0021 ProofBatch0013 ProofBatch0057 ProofBatch0044 ProofBatch0014 ProofBatch0063 ProofBatch0039 ProofBatch0025 ProofBatch0070 ProofBatch0059 ProofBatch0065 ProofBatch0010 ProofBatch0037 ProofBatch0032 ProofBatch0052 ProofBatch0041 ProofBatch0066 ProofBatch0008 ProofBatch0001 ProofBatch0005 ProofBatch0038 ProofBatch0043 ProofBatch0049 ProofBatch0029 ProofBatch0036 ProofBatch0034 ProofBatch0042 ProofBatch0050 ProofBatch0053 ProofBatch0022 ProofBatch0020 ProofBatch0064 ProofBatch0045 ProofBatch0067 ProofBatch0009 ProofBatch0060 ProofBatch0069 ProofBatch0068 ProofBatch0026 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0061.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
Module Qaxv.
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
Import QZ QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcI Qaa QaP Qa7 Qab QtC QL3 QKv QaE.
Import QaZ ProtectedGlobal.
Import Qar.
Import QaT.
Import QLV.
Definition YeK3(top:word 64)(old:table_instance)(next:word 64)(row:table_instance):=Yq row=Yq old/\Yav row=Yav old/\w2n top<=w2n next/\ forall b len,YV row b len ->YV old b len \/w2n top<=w2n b.
Lemma YeK4 top old next row key:YeK3 top old next row ->YZC top old key ->YZC next row key.
Proof.
intros(Id&Size&Grow&Regions)(stop&A&B&Fits&Low&Apart).
exists stop;split;[exact A|split;[exact B|split;[rewrite Size;exact Fits|split;[lia|]]]].
intros b len Seg;destruct(Regions b len Seg)as[S|Fresh];[exact(Apart b len S)|left;lia].
Qed.
Lemma YeK5 {F}(s:state 64 F)hp row next nodes order:YaR s next(QtC.relocated_row row hp nodes order) ->w2n hp<=w2n next ->YeK3 hp row next(QtC.relocated_row row hp nodes order).
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Grow.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
split;[reflexivity|split;[reflexivity|split;[exact Grow|]]].
intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- left;left;auto.
- right;apply N.le_refl.
- right;cbn[QtC.relocated_row Yq table_arrays_at array_keys array_nodes array_order]in*;lia.
- right;cbn[QtC.relocated_row Yq table_arrays_at array_keys array_nodes array_order]in*;lia.
Qed.
Theorem YeK6 {F}(s t:state 64 F)tx log count oldcount hp next oldrows rows:count<=oldcount ->oldcount<=YbN ->w2n log+YP<=dimword 64 ->YeJM s t tx log -> (forall r,List.In r oldrows ->w2n tx+72<=w2n(Yq r) /\YlH s log oldcount hp r) -> (forall r,List.In r rows ->exists old,List.In old oldrows/\YeK3 hp old next r) ->forall r,List.In r rows ->w2n tx+72<=w2n(Yq r) /\YlH t log count next r.
Proof.
intros Le Cap Fit Frame Hist Move r I;destruct(Move r I)as(old&O&Line).
destruct(Hist old O)as(Low&Keys);pose proof Line as(Id&_);split;[rewrite Id;exact Low|].
apply(YMK s t log count oldcount hp next old r Le Id);[|intros k;exact(YeK4 hp old next r k Line)|exact Keys].
intros i off Lt Off;assert(Size:off+8<=32)by(destruct Off as[->| ->];lia).
destruct(YyS log i ltac:(lia)Fit)as(Pos&End).
unfold Yj;apply Frame;right;unfold YA;rewrite Yo by lia;lia.
Qed.
End Qaxv.
Module Qaxw.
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
Import QZ QN QT QJ Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcI Qad Qaa QaP Qa7 Qae QjI Qab Qbi QaxI Qar QDl QAH QaK Q4v QOT Qfj QaxV.
Lemma YeK7 prior src row:List.In src prior ->Yq row=Yq src ->Yav row=32 ->Yav src=32 ->forall ptr,Ygm(row::YeIk row prior)ptr<->Ygm prior ptr.
Proof.
intros In Id W S ptr;split.
- intros(q& [<-|Other] &A&Width);[exists src;split;[exact In|split;congruence]|].
exists q;apply YeIl in Other;exact(conj(proj1 Other)(conj A Width)).
- intros(q&I&A&Width);destruct(classic(Yq q=Yq row))as[Eq|Ne].
+exists row;split;[left;reflexivity|split;congruence].
+exists q;split;[right;apply YeIl;auto|auto].
Qed.
Theorem YeK8 {F}(s t:state 64 F)tx hp top log buf outer prior src row:Ynr s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(Yq src) ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->YeIt s t hp src ->YeIu src row hp ->YaR t top row ->Ynr t tx top log buf outer(row::YeIk row prior).
Proof.
intros Dir In Tx Order Pt A Size G Dom Byte Keep Form New.
destruct Dir as(Ts& (Slot&Tab) &Base&Align&H&Fit&J&Cap&Dir&Owned).
pose proof Dir as(R&JL&Old&Pairs).
destruct(Old src In)as(Src& (Width&Buf) &L&Sep).
assert(Id:Yq row=Yq src/\Yav row=32)by(destruct Form as[->|(ns&ord& ->)];exact(conj eq_refl Width)).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(Yjf s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:Yao t tx 32(Yq outer)).
{ split;[rewrite Dom;exact Slot|unfold Yj in*;rewrite(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(YeIJ s hp src tx 72 Src Order)|]].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Cells:forall q,YaR s hp q ->Yau(YV q)src ->forall b n x,YV q b n ->YA b n x ->memory t x=memory s x).
{ intros q((Low&Wide&W&Rep) &_)Apart b n x Seg Cell.
destruct(YcF s hp _ _ _ _ Rep Low W b n Seg)as(B&Len&End).
exact(Keep b n x B Len End ltac:(intros c k d l[-> ->]D;exact(Apart b n d l Seg D))Cell). }
assert(Peers:forall q,YaR s hp q ->Yau(YV q)src ->YaR t top q/\Yau(YV q)row).
{ intros q Q Apart;split.
- apply(YrJ t hp top q);[exact(YeM s t hp q Q Dom Byte(Cells q Q Apart))|lia].
- destruct Form as[->|(ns&ord& ->)];[exact Apart|];intros b n c k Seg Sg.
exact(Yd5O t src hp ns ord top b n(proj1 New)(Yjf s hp q b n Q Seg) (Apart b n _ _ Seg(or_introl(conj eq_refl eq_refl)))b n c k(conj eq_refl eq_refl)Sg). }
pose proof(YeIm s t hp top log buf outer prior src row Dir In(proj1 Id)(proj2 Id)(proj1(Peers outer R Sep))New ltac:(intros q Q _ Apart;exact(Peers q Q Apart)))as Done.
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done _)))))))));try lia;try(rewrite G by(cbn;tauto);assumption).
destruct(YYx s t hp outer _ _ R Dom(Cells outer R Sep)Owned)as(ns&nx&N1&N2&Rows).
exists ns,nx;refine(conj N1(conj N2 _));intros i value B Tg Vl;apply(proj2(YeK7 prior src row In(proj1 Id)(proj2 Id)Width value));exact(Rows i value B Tg Vl).
Qed.
End Qaxw.
Module Qaxx.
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
Import QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcI Qad QaP Qa7 Qae QjI Qab QtC QaxI Qar QDl QAH QqV QeB QOT QaxV QL3 Qmk QCj Qag QoL Qaxw QJe QrK QaE.
Theorem YeK9 {F}(s t:state 64 F)tx hp log buf outer prior src rv:Ynr s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(Yq src) ->88<=w2n log ->mapped s ->Ya s(strlit "t")(Yq src) -> ((exists addr value,Ya s(strlit "key")addr/\Ya s(strlit "value")value/\YZC hp src addr/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->exists top row,w2n hp<=w2n top/\YeIu src row hp/\YaR t top row/\ Ynr t tx top log buf outer(row::YeIk row prior) /\forall x,YA log YP x ->memory t x=memory s x.
Proof.
intros Dir In Tx Ord Low M T Op;pose proof Dir as(_&_&_&A&H&Fit&_&_& (_&_&Old&_) &_).
destruct(Old src In)as(R& (Width&_) &End&_).
pose proof(Yjf s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Result:exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YeIu src row hp/\YaR t top row/\ (forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s/\be t=be s/\YeIt s t hp src).
{ destruct Op as[(key&value&K&V&Reg&Run)|Run].
- destruct(YpM s t hp rv M H A Fit Run)as(Names&top&Pt&Al&Size).
assert(New:exists row,YeIu src row hp/\YaR t top row).
{ destruct(YeIE s t hp src key value rv R H A Fit(YeIw hp src key Reg)M T K V Run)as[Same|(ns&ord&ht&Ht&_&Moved)].
- exists src;exact(conj(or_introl eq_refl)(YrJ t hp top src Same(proj1 Size))).
- unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-;exists(QtC.relocated_row src hp ns ord);split;[right;exists ns,ord;reflexivity|exact Moved]. }
all:destruct New as(row&Form&New);exists top,row;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);refine(conj Pt(conj Al(conj Size(conj Form(conj New(conj _(conj D(conj B _)))))))).
all:try solve[intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)];[exact(Yap _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)]].
all:intros b n x B0 Len E Apart Cell;apply(YIa s t hp src key value rv x(proj1 R)H Fit M T K V Run);exists b,n;exact(conj B0(conj Len(conj E(conj(proj1(YfH _ src)Apart b n(conj eq_refl eq_refl))Cell)))).
- destruct(Yd46 s t hp src rv(proj1 R)(proj2 R)(proj1 M)T Run)as(Rep&Shape).
assert(New:YaR t hp src)by(destruct(proj1 R)as(Base&Wide&W&_);exact(conj(conj Base(conj Wide(conj W Rep)))Shape)).
assert(Pt:Yn t hp)by(unfold Yn;rewrite(QoL.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Run);exact H).
exists hp,src;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);refine(conj Pt(conj A(conj(conj(N.le_refl _)Fit)(conj(or_introl eq_refl)(conj New(conj _(conj D(conj B _)))))))).
+intros k[<-|[<-|[<-|[]]]];[apply(QoL.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Run)| |];destruct journal_globals_fixed as[(Js&Jt)(Cs&Ct)];[exact(Yap _ _ Jt(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _ Ct(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)].
+intros b n x L Size Top Apart Cell;apply(Ywu s t src hp rv(proj1 R)(proj1 M)T Run);intros(c&k&Seg&Start&Finish).
pose proof(Apart b n c k(conj eq_refl eq_refl)Seg)as Sep;unfold YA in Cell;unfold YU in Sep;destruct Sep;lia. }
destruct Result as(top&row&Pt&Al&Size&Form&New&Names&D&B&Keep).
exists top,row;refine(conj(proj1 Size)(conj Form(conj New(conj _ _)))).
- exact(YeK8 s t tx hp top log buf outer prior src row Dir In Tx Ord Pt Al Size Names D B Keep Form New).
- intros x Cell;apply(Keep log YP x Low ltac:(change(24<=16777216);lia)ltac:(lia)(YeIJ s hp src log YP R End)Cell).
Qed.
End Qaxx.
Module Qaxy.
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
Import QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcI QaP Qa7 Qab QDl QaxV QKv QaE.
Import ProtectedGlobal.
Import QaT.
Import QLV.
Import Qaxv.
Definition YeKA hp prior next rows:=forall r,List.In r rows ->exists old,List.In old prior/\YeK3 hp old next r.
Lemma YeKB hp prior next:w2n hp<=w2n next ->YeKA hp prior next prior.
Proof.
intros Grow r I;exists r;split;[exact I|split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]].
Qed.
Lemma YeKC {F}(s:state 64 F)hp prior src next row:List.In src prior ->w2n hp<=w2n next ->YeIu src row hp ->YaR s next row ->YeKA hp prior next(row::YeIk row prior).
Proof.
intros In Grow Form Row r[<-|Other].
- exists src;split;[exact In|];destruct Form as[->|(nodes&order& ->)].
+split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]].
+exact(YeK5 s hp src next nodes order Row Grow).
- apply YeIl in Other;exact(YeKB hp prior next Grow r(proj1 Other)).
Qed.
Theorem YeKD {F}(s t:state 64 F)tx log count oldcount hp next prior src row:count<=oldcount ->oldcount<=YbN ->w2n log+YP<=dimword 64 ->YeJM s t tx log ->List.In src prior ->w2n hp<=w2n next ->YeIu src row hp ->YaR t next row -> (forall r,List.In r prior ->w2n tx+72<=w2n(Yq r) /\YlH s log oldcount hp r) ->forall r,List.In r(row::YeIk row prior) ->w2n tx+72<=w2n(Yq r) /\YlH t log count next r.
Proof.
intros Le Cap Fit Frame I Grow Form Row Keys;exact(YeK6 s t tx log count oldcount hp next prior _ Le Cap Fit Frame Keys(YeKC t hp prior src next row I Grow Form Row)).
Qed.
End Qaxy.
Module Qaxz.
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
Import QZ QU QN QT QJ QwT Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qa7 QjI Qab QDl QAH QL3 QKv QaE.
Import ProtectedGlobal.
Import QaT.
Import QLV.
Import Qaxw.
Import Qaxx Qaxy Qaxa.
Theorem YeKE {F}(s t:state 64 F)tx hp log buf outer prior src i count key rv:Ynr s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->88<=w2n log ->mapped s ->w2n i<count ->count<=YbN ->w2n log+YP<=dimword 64 -> (forall r,List.In r prior ->w2n tx+72<=w2n(Yq r) /\YlH s log count hp r) ->Yj s(YhA log i)0=Word(Yq src) ->Yj s(YhA log i)8=Word key ->Ya s(strlit "t")(Yq src) ->Ya s(strlit "key")key -> ((exists v,Ya s(strlit "value")v/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->exists top rows,w2n hp<=w2n top/\YeKA hp prior top rows/\(forall ptr,Ygm rows ptr<->Ygm prior ptr) /\Ynr t tx top log buf outer rows/\ YeJM s t tx log/\(forall r,List.In r rows ->w2n tx+72<=w2n(Yq r) /\YlH t log(w2n i)top r).
Proof.
intros Dir Member Tx Low M Lt Cap Fit Hist Tab K0 T K Op.
destruct(Hist src Member)as(Order&Keys);destruct(Keys i Lt Tab)as(actual&Read&Reg);rewrite K0 in Read;injection Read as<-.
assert(Act:(exists addr v,Ya s(strlit "key")addr/\Ya s(strlit "value")v/\YZC hp src addr/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)).
{ destruct Op as[(v&V&E)|E];[left;exists key,v;auto|right;exact E]. }
destruct(YeK9 s t tx hp log buf outer prior src rv Dir Member Tx Order Low M T Act)as(top&row&Grow&Form&New&After&Frame).
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Ready&_) &_).
destruct(Ready src Member)as(R& (Width&_) &_).
pose proof(Yjf s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Run:YeJI s t rv)by(destruct Op as[(v&V&E)|E];[left;exists key,v;auto|right;exact E]).
assert(Keep:YeJM s t tx log).
{ intros x[Cell|Cell];[|exact(Frame x Cell)];refine(YeJK s t tx hp log buf outer prior rv Dir Tx ltac:(lia)M _ Run x Cell).
right;exists src;auto. }
assert(Ids:Yq row=Yq src/\Yav row=32)by(destruct Form as[->|(ns&ord& ->)];exact(conj eq_refl Width)).
exists top,(row::YeIk row prior);refine(conj Grow(conj(YeKC t hp prior src top row Member Grow Form New)(conj(YeK7 prior src row Member(proj1 Ids)(proj2 Ids)Width)(conj After(conj Keep _))))).
exact(YeKD s t tx log(w2n i)count hp top prior src row ltac:(lia)Cap Fit Keep Member Grow Form New Hist).
Qed.
End Qaxz.
Module QFJ.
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
Import QZ QN QT QJ QwT Qax8 Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qa7 QjI Qab QAH QKv QaE Qm4 QaxW.
Import ProtectedGlobal.
Import QaT.
Import QLV.
Import Qaxv.
Import QaxZ Qaxb Qaxy.
Definition YYh {F}(s:state 64 F)(tx:word 64)log count hp rows:=forall r,List.In r rows ->w2n tx+72<=w2n(Yq r) /\YlH s log count hp r.
Definition YQj {F}(s:state 64 F)tx(floor:word 64)log buf address prior count:=exists hp outer rows,(forall ptr,Ygm rows ptr<->Ygm prior ptr) /\ w2n floor<=w2n hp/\Yq outer=address/\Ynr s tx hp log buf outer rows/\ Yyl s log count outer rows/\YlH s log count hp outer/\YYh s tx log count hp rows.
Lemma YeKF {F}(s t:state 64 F)tx floor log buf address prior count:Yl t=Yl s ->YQj s tx floor log buf address prior count ->YQj t tx floor log buf address prior count.
Proof.
intros Frame(hp&outer&rows&Registry&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof(f_equal(@memory 64 F)Frame:memory t=memory s)as Mem.
exists hp,outer,rows;refine(conj Registry(conj Grow(conj Id(conj(YeJ0 s t _ _ _ _ _ _ Frame Dir)(conj _(conj _ _)))))).
- unfold Yyl,Yj;rewrite Mem;exact Ptr.
- unfold YlH,Yj;rewrite Mem;exact Keys.
- unfold YYh,YlH,Yj;rewrite Mem;exact Inner.
Qed.
Lemma YeKG {F}(s t:state 64 F)tx floor log buf address prior count:mapped s ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->0<w2n count<=YbN ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->YQj s tx floor log buf address prior(w2n count) ->Yj s(YhA log(count-n2w 1)%w)0=Word address ->evaluate(journal_body,s)=(None,t) ->YeJM s t tx log/\YQj t tx floor log buf address prior(w2n(count-n2w 1)%w).
Proof.
intros M Tx Ord Low Cap C(hp&outer&rows&Registry&Grow&Id&Dir&Ptr&Keys&Inner)Target B.
destruct(YeJD s t tx hp log buf outer rows count M Dir Tx ltac:(congruence)Low C Cap Ptr Keys ltac:(congruence)B)as(_&Save&top&row&More&Addr&Post&Retained&Copies).
pose proof(YeJL s t tx hp log buf outer rows count M Dir Tx ltac:(congruence)C Cap Ptr Keys ltac:(congruence)B)as TxSave.
assert(Keep:YeJM s t tx log)by(intros x[Cell|Cell];[exact(TxSave x Cell)|exact(Save x Cell)]).
split;[exact Keep|];exists top,row,rows;refine(conj Registry(conj(N.le_trans _ _ _ Grow More)(conj(eq_trans Addr Id)(conj Post(conj Retained(conj Copies _)))))).
pose proof Dir as(_&_&_&_&_&_&_&_& (R&L&_) &_).
pose proof(Yjf s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Lt:w2n(count-n2w 1)%w<=w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);lia).
exact(YeK6 s t tx log _ _ hp top rows rows Lt(proj2 Cap)ltac:(pose proof(w2n_lt hp);lia)Keep Inner(YeKB hp rows top More)).
Qed.
End QFJ.
Module Qay0.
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
Import QZ QU QN QT QJ QwT Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qa7 Qab QAH QaE.
Import ProtectedGlobal.
Import QMT.
Import QLV Qaxa Qaxv Qaxz QFJ Qaxy.
Lemma YeKH {F}(en fin:state 64 F)tx hp log buf outer rows count i tab key rv:Ynr en tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+YP<=w2n hp ->mapped en ->w2n i<count ->count<=YbN ->YYh en tx log count hp rows ->Yj en(YhA log i)0=Word tab ->Yj en(YhA log i)8=Word key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (YeJB en tx hp log outer rows \/exists src,List.In src rows/\Yq src=tab) -> ((exists v,Ya en(strlit "value")v/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) ->exists top rs,w2n hp<=w2n top/\(forall ptr,Ygm rs ptr<->Ygm rows ptr) /\ Ynr fin tx top log buf outer rs/\YeJM en fin tx log/\YYh fin tx log(w2n i)top rs.
Proof.
intros Dir Tx Ord Low Bound M Lt Cap Hist Target Copy T K Kind Op;destruct Kind as[Ext|(src&I& <-)].
- assert(Act:YeJI en fin rv)by(destruct Op as[(v&V&E)|E];[left;exists key,v;auto|right;exact E]).
destruct(YeJC en fin tx hp log buf outer rows rv Dir Tx Ord Low Bound M Ext Act)as(top&Grow&After&Save).
assert(Keep:YeJM en fin tx log)by(intros x[Cell|Cell];[exact(YeJK en fin tx hp log buf outer rows rv Dir Tx Ord M(or_introl Ext)Act x Cell)|exact(Save x Cell)]).
exists top,rows;refine(conj Grow(conj(fun ptr=>iff_refl _)(conj After(conj Keep _)))).
exact(YeK6 en fin tx log(w2n i)count hp top rows rows ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia)Keep Hist(YeKB hp rows top Grow)).
- destruct(YeKE en fin tx hp log buf outer rows src i count key rv Dir I Tx Low M Lt Cap ltac:(pose proof(w2n_lt hp);lia)Hist Target Copy T K Op)as(top&rs&Grow&Move&Registry&After&Saved&Post).
exists top,rs;auto 8.
Qed.
End Qay0.
Module Qay1.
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
Import Qa7 Qau QT QN Qhi Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import QDu.
Import QaT.
Import pan_commonProps.
Lemma YEH {A B:Type}(P:A->B->Prop)xs ys i x:List.Forall2 P xs ys ->List.nth_error xs i=Some x ->exists y,List.nth_error ys i=Some y/\P x y.
Proof.
intros R;revert i;induction R as[|a b xs ys H More IH];intros[|i]At;cbn in At;try discriminate;[injection At as<-;exists b;auto|exact(IH i At)].
Qed.
End Qay1.
Module Qay2.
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
Import Qa7 Qau QaK QT QU QN Qhi Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QZ QaP.
Import QAH QDu QaQ.
Import QMT QaT QaE QaK Qa0.
Import pan_commonProps.
Import Qaxc Qay1 QMT.
Lemma YeKI off:List.In off[16;48;64] ->exists i spec,List.nth_error tx_rows i=Some spec/\record_offset spec=off/\i<>3%nat.
Proof.
intros[<-|[<-|[<-|[]]]];[exists 1%nat,(Build_record_table 16 20 24 32)|exists 5%nat,(Build_record_table 48 32 32 8)|exists 7%nat,(Build_record_table 64 52 56 8)];repeat split;discriminate.
Qed.
Theorem YeKJ {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns off tab:YZ s bs tx msg fence first owns ->owns tx 72 ->owns log YP -> (forall r,List.In r prior ->forall b n,YV r b n ->owns b n) ->Ynr s tx hp log key outer prior ->Ya s(strlit "t")tab ->List.In off[16;48;64] ->Yao s tx off tab ->YeJB s tx hp log outer prior.
Proof.
intros Live Seen Log Inner Dir T Ix Slot;destruct(YeKI off Ix)as(i&spec&At&Off&Ne).
pose proof Live as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&Bl&Tr&W&Group&ND&Bounds).
destruct(YEH _ _ _ i spec Tr At)as(r&Ar& (Sr&_)).
destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(o&Ao& (So&_)).
pose proof(proj2(proj1(proj2 Dir)))as OuterValue.
assert(Diff:tab<>Yq outer).
{ destruct Sr as(_&Rv);rewrite Off,(proj2 Slot)in Rv;injection Rv as Id.
destruct So as(_&Ov);change(Yj s tx 32=Word(Yq o))in Ov;rewrite OuterValue in Ov;injection Ov as Io.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND;apply NoDup_app_remove_l in ND.
intros Same;apply Ne;apply(proj1(List.NoDup_nth_error _)ND i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,Ar;discriminate.
- rewrite !List.nth_error_map,Ar,Ao;cbn;congruence. }
apply(YeJP s bs tx hp log key outer prior msg fence first owns tab Live Seen Log Inner Dir T Diff).
exists tx,tx_rows,spec;split;[right;left;auto|split;[eapply List.nth_error_In;exact At|rewrite Off;exact Slot]].
Qed.
End Qay2.
Module Qay3.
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
Import Qae QhS Qaa Qad QN QT Qa6 QaZ Qao Qbb Qgv Qab.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QaL QXi Qha QcI Qar Qbi Qbv.
Import QrW QDj Qi5 Qfj Qmk.
Theorem YeKK {F}(s t:state 64 F)floor hp child account storage target ret:Yfp s floor child account storage ->YH child ->w2n floor<=w2n hp ->Ybj s hp target ->Yau(YV account)target ->Yau(YV storage)target ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq target) -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yfp t floor child account storage/\(forall x,w2n Yy<=w2n x ->memory t x=memory s x).
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Fr Grow Ready Aa Ab Ptr Limit M T Run.
assert(Inv:memaddrs t=memaddrs s/\be t=be s).
{ destruct Run as[(key&value&K&V&E)|E];destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);auto. }
assert(High:forall x,w2n Yy<=w2n x ->memory t x=memory s x).
{ destruct Run as[(key&value&K&V&E)|E].
- exact(YMN s t hp target key value ret Ready Ptr Limit M T K V E).
- intros x H;apply(Ywu s t target hp ret Ready(proj1 M)T E).
destruct Ready as(Base&Width&Wide&Contents);intros(b&n&Seg&Start&End).
destruct(YcF s hp _ _ _ _ Contents Base Wide b n Seg)as(_&_&Top);lia. }
assert(P:forall r,YaR s floor r ->Yau(YV r)target ->YaR t floor r).
{ intros r R Sep;apply(YeM s t floor r R(proj1 Inv)(proj2 Inv)).
pose proof R as((Base&Width&Wide&Contents) &_).
intros b n x Seg Own;destruct(YcF s floor _ _ _ _ Contents Base Wide b n Seg)as(Low&Len&Top).
destruct Run as[(key&value&K&V&E)|E].
- exact(Yk7 s t hp target key value ret Ready Ptr Limit M T K V E b n x Low Len ltac:(lia)(proj1(YfH _ _)Sep b n Seg)Own).
- apply(Ywu s t target hp ret Ready(proj1 M)T E);intros(c&k&Hit&Start&End).
pose proof(Sep b n c k Seg Hit)as S;unfold YA in Own;unfold YU in S;destruct S;lia. }
assert(Keep:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply High;destruct Fr as(Low&End&_);change(w2n Yy<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact High].
unfold Yfp;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.
Theorem YeKL {F}(s t:state 64 F)floor hp child account storage target ret:Yfp s floor child account storage ->YH child ->w2n floor<=w2n hp ->Ybj s hp target ->Yau(YV account)target ->Yau(YV storage)target ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq target) -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yfp t floor child account storage.
Proof.
intros Rows Fr Grow Ready Aa Ab Ptr Limit M T Run.
exact(proj1(YeKK s t floor hp child account storage target ret Rows Fr Grow Ready Aa Ab Ptr Limit M T Run)).
Qed.
End Qay3.
Module Qay4.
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
Import QhS QN QT Qa6 Qao Qbb Qgv Qab.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QXi Qha.
Import QJ Qeg.
Definition YeKM f:=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "htab_del").
End Qay4.
Module Qay5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QgU Qag QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import QaL Qcd Qha ProtectedGlobal Qag.
Definition delete_family:=Ydx(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import Qao Qcv Qi5 Qbv Qay2 QaQ QAH QGE Qxr Qay1 QaT.
Theorem YeKN {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns child floor a b tab k:YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows -> (forall r,List.In r rows ->forall c n,YV r c n ->owns c n) ->Yfp s floor child a b ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->YwZ s tx(Yq outer)rows tab k ->exists r,Yq r=tab/\Ybj s hp r/\ Yau(YV a)r/\Yau(YV b)r.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Dir Covered C Ac St Known.
pose proof Dir as(_&Slot&_&_&Ptr&_&_&_&Directory&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yq a=Yq ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yq b=Yq ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Aeq:a=account)by(exact(Ya8 s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya8 s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
assert(Selected:(exists r,List.In r(old++fresh) /\Yq r=tab) \/Ygm rows tab).
{ destruct Known as[(off&Ix&Bind)|[Eq|Reg]];[left|left|now right].
- destruct(YeKI off Ix)as(i&spec&At&Off&_).
destruct(YEH _ _ _ i spec Tx At)as(r&I& ((L&S) &_)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
rewrite Off,(proj2 Bind)in S;congruence.
- destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tx eq_refl)as(r&I& ((L&S) &_)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
change(Yj s tx 32=Word(Yq r))in S;rewrite(proj2 Slot)in S;congruence. }
destruct Selected as[(r&Ir&Id)|(r&Ir&Id&Width)].
- assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q[account;storage] ->Yq r<>Yq q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2(map Yq(old++fresh))[Yq storage](Yq account)Unique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir.
- change(List.NoDup(map Yq(old++fresh)++[Yq account;Yq storage]))in Unique.
pose proof(List.NoDup_remove_1(map Yq(old++fresh))[Yq storage](Yq account)Unique)as TailUnique.
apply(List.NoDup_remove_2(map Yq(old++fresh))[](Yq storage)TailUnique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir. }
exists r;refine(conj Id(conj(proj1(proj1 Group r R))_));rewrite Aeq,Beq;split.
+exact(proj2 Group r account R Ia(Dis account ltac:(cbn;auto))).
+exact(proj2 Group r storage R Ib(Dis storage ltac:(cbn;auto))).
- exists r;refine(conj Id(conj(proj1(proj1(proj1(proj2(proj2 Directory))r Ir)))_)).
rewrite Aeq,Beq;split;intros warm_base warm_len region_base region_len W Seg;first[pose proof(proj2(proj1 Group account Ia)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep|pose proof(proj2(proj1 Group storage Ib)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep];unfold YU in*;tauto.
Qed.
Import QJ.
End Qay5.
Module QId.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal Qco Qad.
Import Qaf Ql1 Qul.
Import PlacedSites Qa6 RunInvCont.
Import SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb Qax Qbw QvK QcT.
Import SiteTracker QuG QjF QeN.
Import QqW Qj9 Qws QoA Qex QqR QHR.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition okLo {F}(L:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->L<=w2n p.
Definition okGLo {F}(L:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->L<=w2n p.
Lemma okLo_keep {F} L env pr(s u:state 64 F):okLo L env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okLo L(ck pr env)u.
Proof. intros O K x c p I Lk;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px)in Lk;exact(O x c p I' Lk). Qed.
Lemma YeKO {F} H L env(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okLo L env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ydgp _ _ _ P)as(r&I&Le);destruct(Ydgo s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma YeKP {F} H L stat(s:state 64 F)e n a:H<dimword 64 ->okG H stat s ->okGLo L stat s ->Ydgs stat e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold Ydgs in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ydgp _ _ _ P)as(r&I&Le);destruct(Ydgr s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma YeKQ {F}(s:state 64 F)x i(p iv k a:word 64)b H L:H<dimword 64 ->FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->w2n p+b*w2n k<=H ->L<=w2n p -> (eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->L<=w2n a.
Proof.
intros Hd Lx Li Lt Room Lo E;destruct(Ydgk s i iv k Li)as(M1&M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YJw _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->;cbn[eval]in A1;rewrite Lx in A1;injection A1 as<-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as<-.
- rewrite wadd by(rewrite YYX by exact Mk;nia);rewrite YYX by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite YYX by exact Mk;nia);rewrite YYX by exact Mk;nia.
Qed.
Lemma YeKR {F} stat H L env ix(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okLo L env s ->okIx ix s ->okG H stat s ->okGLo L stat s ->YQG stat env ix e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol Oi Og Ogl P E;apply orb_true_iff in P as[P|P];[|exact(YeKP H L stat s e n a Hd Og Ogl P E)].
apply orb_true_iff in P as[P|P];[exact(YeKO H L env s e n a Hd O Ol P E)|].
unfold Ydgx in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln&Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] &Ib&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(Ydgp _ _ _ Q2)as(r&Ir&Le).
pose proof(Ydgw e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YJw _ _ _ _ E)as(aa&bb&A1&B1&_);cbn[eval]in A1;cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p&iv&Lx&Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Ol _ _ _ Ir Lx)as Lo;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(YeKQ s x i p iv k a bnd H L Hd Lx Li Lt ltac:(nia)Lo _).
destruct o;[left|right];exact E.
Qed.
Lemma YeKS {F} stat H L env(s:state 64 F)x e0 val:H<dimword 64 ->okH H env s ->okLo L env s ->okG H stat s ->okGLo L stat s ->eval s e0=Some val ->okLo L(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Ol Og Ogl Ev.
assert(Kp:okLo L(ck(neqv x)env)(set_var x val s))by(apply(okLo_keep L env _ s _ Ol);intros k K;apply Yg7;exact(YsR x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as ->.
destruct(Ydgo s e0 y c p0 Pf Ev)as(p&Lp&Wa);pose proof(O _ _ _(Ydgm _ _ _ Ag)Lp)as Bd;pose proof(Ol _ _ _(Ydgm _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as ->.
destruct(Ydgr s e0 g c p0 Gf Ev)as(p&Lp&Wa);pose proof(Og _ _ _(Ydgm _ _ _ Ag)Lp)as Bd;pose proof(Ogl _ _ _(Ydgm _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
Qed.
Theorem YeKT {F}(x z:state 64 F)args b ls rt(nv:word 64)v L:code x=Yi ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] -> (exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\L<=w2n p.
Proof.
intros C(vs&A' &Lk&_)A(hp&Hp&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in Lk;destruct(Yd8 _ _ _ _ _ _ _ _ Yex Lk)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdU(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|exact Hle].
Qed.
Section BAct.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.
Lemma YeKU se env ix p(s:state 64 F)q u:lreach b e p s ->chk isW wreq spec inS stat se env ix p=true ->okH H env s ->okLo L env s ->okIx ix s ->sok se s ->lchild p s q u ->exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true/\okH H env' u/\okLo L env' u/\okIx ix' u/\sok se' u.
Proof.
intros At A O Ol Oi So Lc;pose proof(Yda b e p s C At)as Cs.
destruct Lc;cbn[chk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|split;[|exact(YFB se s x sh val So(eq_sym H1))]]]].
+exact(Ydh3 isW wreq spec inS stat H env s x e0 val Hd O(HG _ _ At)H0).
+exact(YeKS stat H L env s x e0 val Hd O Ol(HG _ _ At)(HGl _ _ At)H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yg7;exact(YsR x k K).
- exists se,env,ix;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split;[|split]]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+apply(okLo_keep L env _ s u Ol);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YGa(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split;[|split]]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+apply(okLo_keep L env _ s _ Ol);intros k K;reflexivity.
+exact(Ydh0 g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !YdNM;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>assert(NE:YcLU r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);split; [apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |split;[apply(okLo_keep L env _ s u Ol);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |exact(sok_SP se(dec_clock s)u So(YGa(p,dec_clock s)r u Ev NE))]]]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split;[|split]]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okLo_keep L env _ s _ Ol);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(Ydh2 se s _ key So);intros x N;rewrite Yg7 by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|].
assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
assert(Six:okIx(ck(neqv key)ix)(set_var key val(set_locals(locals s)u))).
{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
assert(KeepL:okLo L(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okLo_keep L env _ s _ Ol);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
assert(Sv:sok((key,sh)::se)(set_var key val(set_locals(locals s)u))).
{ lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFB se _ key sh val So' Hs)end. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact(conj Keep(conj KeepL(conj Six Sv)))].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact(conj Keep(conj KeepL(conj Six Sv)));destruct(cval a0)as[w|]eqn:Cw;[|exact(conj Keep(conj KeepL(conj Six Sv)))].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(Ydgn s a0 w Cw);reflexivity).
destruct(HA key sh _ q s At)as(hp&Hp&Lh&Hh).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YdMV s u _ body ls rt w val Cs En Ar'(ex_intro _ hp(conj Hp Hh))Ev)as(pp& -> &Bd);destruct(YeKT s u _ body ls rt w(ValWord pp)L Cs En Ar'(ex_intro _ hp(conj Hp Lh))Ev)as(pq&Eq&Lq)end.
injection Eq as<-.
split;[|split;[|exact(conj Six Sv)]].
+intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-;lia.
+intros x0 c0 p0[Eq|I];[|exact(KeepL x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-;exact Lq.
Qed.
Theorem YeKV se env ix q(u:state 64 F):chk isW wreq spec inS stat se env ix b=true ->okH H env e ->okLo L env e ->okIx ix e ->sok se e ->lreach b e q u ->exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true/\okH H env' u/\okLo L env' u/\okIx ix' u/\sok se' u.
Proof.
intros A O Ol Oi So R;induction R as[|p s q u R IH Lc];[exists se,env,ix;auto|].
destruct IH as(se' &env' &ix' &A' &O' &Ol' &Oi' &S');exact(YeKU se' env' ix' p s q u R A' O' Ol' Oi' S' Lc).
Qed.
End BAct.
Import QEp.
Section BEntry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma YeKW {F} L(s:state 64 F)f args bd ls rt:code s=Yi ->entry_call s f args bd ls rt ->fcheck isW wreq spec inS stat f=true -> (forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a) ->okLo L(env0 spec f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs&Av&Lk&_)Fc Sp;unfold lookup_code in Lk;rewrite C in Lk.
unfold fcheck,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in Lk;[injection Lk as<- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck).
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQM _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdhC;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x c p I Lx;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lx;rewrite(Look j x sh Nj)in Lx.
destruct(YdhF _ _ _ j _ Av Lx)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
Qed.
Lemma YeKX {F} H L env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->okH H env s ->okLo L env s ->okIx ix s ->okG H stat s ->okGLo L stat s ->forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd A Wf O Ol Oi Og Ogl j r x a I N E;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(_&A).
rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YeKR stat H L env ix s x r a Hd O Ol Oi Og Ogl P E).
Qed.
End BEntry.
Lemma YeKY(a dst:word 64)ws:w2n a+8<=w2n dst ->w2n dst+8*LENGTH ws<dimword 64 ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le Hi;cbn[misses_words];[exact I|].
cbn[LENGTH]in Hi;split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite wadd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Lemma YeKZ(a dst:word 64):w2n a+8<=w2n dst ->a<>byte_align dst.
Proof.
intros Le E;pose proof(YdPG dst)as Bw;rewrite<-E in Bw.
pose proof(N.div_mod(w2n dst)8 ltac:(lia))as Dm;pose proof(N.mod_lt(w2n dst)8 ltac:(lia))as Ml;lia.
Qed.
  Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem YeKa b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix,chk isW wreq spec inS stat se env ix q=true/\okH H env u/\okLo L env u/\okIx ix u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(YeKV isW wreq spec inS stat H L rb start C Hd HS _ _ _ se0 en0[]q u Root Ro Rl(okIx_nil _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdhG rb start _ _ _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdhG rb start _ _ _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGlall p s(YdhG rb start _ _ _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&Ap&Op&Olp&Oip&Sp).
pose proof(Ydh8 isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
pose proof(YkE isW rb start _ _ _ _ A)as Rp.
destruct(YdhA isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s Rp))as(Si&Bds).
pose proof(YJ _ _ C _ _ Rp)as Cs.
destruct(Qj6.entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab&Ob&Sb).
pose proof(YeKW isW wreq spec inS stat L s f args bd ls rt Cs En(Fall f Si) (YeKX isW wreq spec inS stat H L env ix f args s Hd Cok Wf Op Olp Oip(HGall p s Rp)(HGlall p s Rp)))as Olb.
refine(YeKV isW wreq spec inS stat H L bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _ _[]q u Ab Ob Olb(okIx_nil _)Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YkE isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YkE isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGlall p0 s0(YkE isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
  Theorem YeKb b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->YjY de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,w2n a+8<=L ->misses_words a dst(flatten v).
Proof.
intros A K D V a La;destruct(YeKa _ _ _ _ A)as(se&env&ix&Ap&Op&Olp&Oip&Sp).
pose proof(Ydh6 isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(YkE isW rb start _ _ _ _ A))Sp D V)as Up.
cbn[chk]in Ap;rewrite K in Ap;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate Ap].
pose proof(YeKR stat H L env ix s de(8*n)dst Hd Op Olp Oip(HGall _ _(YkE isW rb start _ _ _ _ A))(HGlall _ _(YkE isW rb start _ _ _ _ A))Ap D)as Lo.
apply YeKY;lia.
Qed.
Theorem YeKc b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->forall a,w2n a+8<=L ->a<>byte_align dst.
Proof.
intros A D a La;destruct(YeKa _ _ _ _ A)as(se&env&ix&Ap&Op&Olp&Oip&Sp).
cbn[chk]in Ap.
pose proof(YeKR stat H L env ix s de 1 dst Hd Op Olp Oip(HGall _ _(YkE isW rb start _ _ _ _ A))(HGlall _ _(YkE isW rb start _ _ _ _ A))Ap D)as Lo.
apply YeKZ;lia.
Qed.
End BGlobal.
End QId.
Module Qay6.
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
Import QN QT Qbb QfC QaP QZh.
Import alignment.
Import Qau Qa7.
Import QN QT Qab Qf1 QiQ QJ QaP QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qon.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeKd tab(heap hp:word 64)keys nodes ord cap stride key size:YpJ tab heap keys nodes ord cap stride key size ->w2n heap<=w2n hp ->YpJ tab hp keys nodes ord cap stride key size.
Proof.
intros(A&K&D)Le;split;[intros x Q;destruct(A x Q)as(B&O);split;[lia|exact O]|split;[lia|exact D]].
Qed.
End Qay6.
Module Qay7.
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
Import QN QT Qbb QfC QaP QZh.
Import alignment.
Import Qau QOT Qgg Qa7.
Import Qjj.
Import QjI.
Import QN QT Qab Qf1 QiQ QJ QaP Qc5 QZh.
Import SourceSemantics.
Import extra.
Import QjI QiQ.
Import QTz.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QCU QXi Qha QaBZ Qc5 QaT.
Import Qeg Qms Qhi Qgq Qj0 Qnm Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition fresh_row(tab ks ns ord:word 64)half:=Build_table_instance tab 32 4(Build_table_arrays ks ns ord half).
Lemma YeKe {F}(s:state 64 F)heap tab(R:word 64->N->Prop)owns:sourceBase<=w2n tab ->YAD s heap tab 32 32 owns -> (forall b n,R b n ->w2n b+n<=w2n tab) ->exists ks ns ord half,YeHA s heap(fresh_row tab ks ns ord half)R/\ (forall c k,YV(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
Proof.
intros Base(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_)Below.
exists ks,ns,ord,half.
pose proof Lay as((TR&NR&OR) &KF&KN&_).
assert(Segs:forall c k,YV(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
{ intros c k Seg;unfold YV,YIS,Yth,fresh_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yq]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
split;[|exact Segs].
split;[reflexivity|split;[split|split]].
- split;[exact Base|split;[right;reflexivity|split;[unfold Qau.table_stride;cbn;lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),(n2w 1),(fun _=>False),[];split;[exact Lay|split;[exact Head|split;[exact(YcTf s tab ns(n2w 1)(2*half)32(fun _=>False)Head)|]]].
split;[reflexivity|split;[change(0<1<=2*half);lia|split;[intros i[]|left;split;[reflexivity|split;[exact Empty|intros i[]]]]]].
- left;exact Empty.
- intros b n c k Rb Seg;pose proof(Below b n Rb);pose proof(Segs c k Seg);left;lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&Ns&_).
exists ns,(n2w 1);split;[exact Ns|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v I;change(0<w2n i<1)in I;lia.
Qed.
  Lemma YeKf {F}(s:state 64 F)heap stop rows R ad r:YeHe s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(Yq r) ->w2n ad+24<=w2n stop ->memory s ad=Word(Yq r) ->memaddrs s ad ->YeHA s stop r R ->outside_regions R ad -> (forall c k,YV r c k ->w2n(Yq r)<=w2n c) -> (forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->YeHe s stop(fun rec q=>rows rec q \/(rec=ad/\q=r))R.
Proof.
intros(Rows&Pairs)Le Floor Gap Room Cell Dom St Out Segs Below HS.
assert(OldSeg:forall rec q c k,rows rec q ->YV q c k ->w2n c+k<=w2n heap).
{ intros rec q c k H Seg;destruct(Rows rec q H)as(_&_& (_&Row&_) &_);exact(proj2(proj2(YC5 s heap q c k Row Seg))). }
assert(OldRec:forall rec q,rows rec q ->w2n rec+24<=w2n heap)by(intros rec q H;destruct(Rows rec q H)as(_&_&_&_&_&B);exact B).
split.
- intros rec q[H|(-> & ->)].
+destruct(Rows rec q H)as(G&M& (B32&Row&Ap&Ow) &O&B1&B2).
split;[exact G|split;[exact M|split;[|split;[exact O|lia]]]].
split;[exact B32|split;[exact(YrJ s heap stop q Row HS)|split;[exact Ap|exact Ow]]].
+split;[exact Cell|split;[exact Dom|split;[exact St|split;[exact Out|lia]]]].
- intros rec q rec' q'[H|(-> & ->)][H'|(-> & ->)].
+exact(Pairs rec q rec' q' H H').
+split;[intros c k Seg;pose proof(OldSeg rec q c k H Seg);right;lia|split].
*intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec q(Yq q)88 H(or_introl(conj eq_refl eq_refl)));rewrite E in*;lia.
*intros _ b n c k Sb Sc;pose proof(Segs b n Sb);pose proof(OldSeg rec q c k H Sc);right;lia.
+split;[intros c k Seg;pose proof(Segs c k Seg);pose proof(OldRec rec' q' H');left;lia|split].
*intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec' q'(Yq q')88 H'(or_introl(conj eq_refl eq_refl)));rewrite<-E in*;lia.
*intros _ b n c k Sb Sc;pose proof(Segs c k Sc);pose proof(OldSeg rec' q' b n H' Sb);left;lia.
+split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|split;[intros _;split;reflexivity|intros N;contradiction]].
Qed.
End Qay7.
Module QqH.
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
Import QN QT QU Qa1 QaD Qt7 Qbb QfC QaZ Q5i Qag Qae Qad QaP Qar Qf4 QIT Qatv QYE QY1 Q0H Qax7 QuD QZh.
Import alignment.
Import Qau QOT Q3D Qmk QoL Qa7.
Import Qf4 QuD QWi Qyg QIT QBD Q4g Qatq QatR Qjj.
Import QjI.
Import QN QT QU Qad QQ Qae Qab Qa1 Qax QaD Qf1 QiQ QJ QaP Qar QwM Q0j QHP Qt7 QYE Qax6 QZh QY1 Q26.
Import SourceSemantics.
Import extra.
Import QjI QHP QiQ QaD Qt7 Q0j QwM.
Import QaxA QrW Qjc QtC.
Import Q99.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QCU QXi Qha QaBZ Qon Qawz Qay6 QaT.
Import Qeg Qms Qhi Qgq Qj0 Qnm Qh8 QTz.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section Protected.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition YeKg(heap:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):=forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n heap/\(forall b' n',R b' n' ->YU b n b' n') /\ forall rec r,rows rec r ->(forall c k,YV r c k ->YU b n c k) /\YU b n rec 24.
Definition frozen(s:state 64 F):=forall b n a,X b n ->YA b n a ->memory s a=memory s0 a.
Definition YeKh(s:state 64 F)heap rows R:=YeHe s heap rows R/\YeKg heap rows R/\frozen s.
Definition Yfi(s:state 64 F)heap rows R out:=YeKh s heap rows R/\Y8K s heap R out.
Lemma YeKi(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):YeKh s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) -> (forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->YeKh t stop rows R'.
Proof.
intros(G&XS&Fz)Le Dom Be Keep Ext Mono.
split;[exact(YeHg s t heap stop rows R R' G Le Dom Be Keep Ext Mono)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1&B2&B3&Ap&Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[|exact Rw]]]].
intros b' n' R'b;destruct(Ext b' n' R'b)as[Rb|High];[exact(Ap b' n' Rb)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(_&_&B3&Ap&_).
rewrite Keep;[exact(Fz b n a Xb Ca)| |unfold YA in Ca;lia].
intros b' n' Rb;pose proof(Ap b' n' Rb)as A;unfold YU,YA,outside_bytes in*;lia.
Qed.
Lemma YeKj(s t:state 64 F)heap stop rows R rec0 r0 r1:let a0:=table_arrays_at r0 in YeKh s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->YoF base bytes(Yq r0)(array_keys a0)(array_nodes a0)(array_order a0)(Yc9 a0)(Qau.table_stride r0) ->YA base bytes x ->memory t x=memory s x) ->YeHA t stop r1 R ->Yq r1=Yq r0 -> (forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c) ->YeKh t stop(Y59 rows rec0 r1)R.
Proof.
intros a0(G&XS&Fz)H0 Le Dom Be Frame St1 Addr Segs.
split;[exact(YeHh s t heap stop rows R rec0 r0 r1 G H0 Le Dom Be Frame St1 Addr Segs)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1&B2&B3&Ap&Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec r[(_&H)|(-> & ->)];[exact(Rw rec r H)|].
destruct(Rw rec0 r0 H0)as(S0&Rc);split;[|exact Rc].
intros c k Seg;destruct(Segs c k Seg)as[S|High];[exact(S0 c k S)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(B1&B2&B3&_&Rw).
rewrite(Frame b n a B1 B2 B3);[exact(Fz b n a Xb Ca)| |exact Ca].
apply(proj1(YfH(fun b' n'=>b'=b/\n'=n)r0));[|split;reflexivity].
intros b' n' c k(-> & ->)Seg;exact(proj1(Rw rec0 r0 H0)c k Seg).
Qed.
Lemma YeKk(s:state 64 F)heap rows rows' R: (forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->YeKh s heap rows R ->YeKh s heap rows' R.
Proof.
intros A B(G&XS&Fz);split;[exact(YeHj s heap rows rows' R A B G)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1&B2&B3&Ap&Rw);split;[exact B1|split;[exact B2|split;[exact B3|split;[exact Ap|]]]].
intros rec r H;exact(Rw rec r(A _ _ H)).
Qed.
Lemma YeKl(s t:state 64 F)heap heap' rows R R' rec0 r0:YeHe s heap rows R ->rows rec0 r0 ->YeKh t heap'(Y59 rows rec0 r0)R' ->YeKh t heap' rows R'.
Proof.
intros G H0 G';apply(YeKk t heap'(Y59 rows rec0 r0)rows R');[| |exact G'].
- intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(YeHi s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]].
- intros rec r H;unfold Y59 in H;destruct H as[(_&H)|(-> & ->)];[exact H|exact H0].
Qed.
Lemma Ypp(s t:state 64 F)heap rows R out:Yl t=Yl s ->Yfi s heap rows R out ->Yfi t heap rows R out.
Proof.
intros Fr((G&XS&Fz) &Reg).
destruct(YeHk s t heap rows R out Fr(conj G Reg))as(G' &Reg').
split;[split;[exact G'|split;[exact XS|]]|exact Reg'].
intros b n a Xb Ca;change(memory(Yl t)a=memory s0 a);rewrite Fr;exact(Fz b n a Xb Ca).
Qed.
Lemma YeKm(s:state 64 F)heap rows R out:Yfi s heap rows R out ->88<=w2n heap.
Proof. intros(_&Below&_&_&_&Ro&_);destruct(Below out 96 Ro);lia. Qed.
End Protected.
Section ProtectedSteps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Lemma YeKn(s:state 64 F)heap rows R out rec0 r0:Yfi X s0 s heap rows R out ->rows rec0 r0 ->Yfi X s0 s heap(Y59 rows rec0 r0)R out.
Proof.
intros((G&XS&Fz) &Reg)H0;split;[|exact Reg].
apply(YeKk X s0 s heap rows _ R);[|intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(YeHi s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]]|exact(conj G(conj XS Fz))].
intros rec r H;unfold Y59 in H;destruct H as[(_&H)|(-> & ->)];[exact H|exact H0].
Qed.
Lemma YeKo(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):YeKh X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) -> (forall a,w2n a+8<=w2n heap ->outside_regions R a ->memory t a=memory s a) ->YeKh X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(YeKi X s0 s t heap stop rows R R' G Le Dom Be(fun a O B=>Same a B O)Widen(fun l H=>Incl l 24 H)).
Qed.
Lemma YeKp(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):YeKh X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) -> (forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->YeKh X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(YeKo s t heap stop rows R R' G Le Dom Be Incl Widen(fun a B _=>Same a B)).
Qed.
Theorem YeKq(s t:state 64 F)rows heap R out rv:YeKh X s0 s heap rows R ->YeGq R heap ->YeGr s out R ->mapped s ->Yn s heap ->w2n heap<=w2n Yy ->88<=w2n heap ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data hp,rv=ValWord heap/\Yn t hp/\w2n heap<=w2n hp<=w2n Yy/\ YeKh X s0 t hp rows(YeGt R heap data) /\YeGq(YeGt R heap data)hp/\ YeGr t out(YeGt R heap data) /\YeGt R heap data heap 24/\ w2n heap+24<=w2n data/\aligned 3 hp.
Proof.
intros State Below Data M Hp Limit Floor Esz Cap Run.
destruct(Ye2L s t heap 40 2(Yi6(n2w 0)(memory s(n2w 0)))rv(proj1 M)Hp Limit Esz Cap ltac:(lia)ltac:(lia)ltac:(change(80<18446744073709551616);lia)ltac:(intros a Own;cbn[Yi6 cells]in Own;subst a;change(w2n(n2w 0:word 64))with 0;lia)Run)as(data&hp& -> &Head&Ht&Room&Layout).
pose proof Layout as((N0&N8&N16) &_&_&_&_&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
assert(Same:forall a,w2n a+8<=w2n heap ->memory t a=memory s a)by(intros a B;exact(YdJ9 s t heap _ a M Hp Limit B Run)).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[exact Ht|split;[lia|]]].
assert(Al:aligned 3 hp).
{ destruct(YdJA s t heap _(proj1 M)Hp Limit Run)as(e&c&_&_&Ht' &_).
unfold Yn in Ht,Ht';rewrite Ht in Ht';injection Ht' as ->;unfold Yac;apply aligned_align. }
split;[|split;[|split;[|split;[right;left;split;reflexivity|split;[exact Head|exact Al]]]]].
- apply(YeKp s t heap hp rows R _ State ltac:(lia)Dom Endian).
+intros b len H;left;exact H.
+intros b len[H|[(-> &_)|(-> &_)]];[left;exact H|right;lia|right;lia].
+exact Same.
- intros b len[H|[(-> & ->)|(-> & ->)]].
+destruct(Below b len H)as(B1&B2&B3);lia.
+lia.
+lia.
- intros l data' used slots[Rl|[(-> &_)|(_&Bad)]]Sl;[| |lia].
+left;destruct(Below l 24 Rl)as(_&_&L3).
apply(Data l data' used slots Rl).
destruct Sl as(V&Rest);split;[|exact Rest].
apply(YeGu s t l data' used slots ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact V].
intros a B;apply Same;lia.
+right;right.
destruct Sl as((V0&_&V16) &_&_&_&_&_& (_&Bd)).
rewrite N0 in V0;injection V0 as ->.
rewrite N16 in V16.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in V16;cbn beta iota in V16.
rewrite !w2n_n2w in V16;change(dimword 64)with 18446744073709551616 in V16.
rewrite !N.mod_small in V16 by lia.
split;[reflexivity|lia].
Qed.
Theorem YeKr(s t:state 64 F)rows heap R out l data count cap idx rv:YeKh X s0 s heap rows R ->YeGq R heap ->YeGr s out R ->regions_disjoint R ->R l 24 ->YRU s out l data count cap 40 ->mapped s ->Yn s heap ->w2n heap<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->exists stop base used slots ptr,Yn t stop/\w2n heap<=w2n stop<=w2n Yy/\ rv=ValWord ptr/\w2n base<=w2n ptr/\w2n ptr+40<=w2n base+slots*40/\ w2n l+24<=w2n base/\0<slots/\Ye4 t l base used slots/\used<=slots/\w2n base+slots*40<=w2n stop/\ ((base=data/\slots=cap/\stop=heap) \/(base=heap/\slots=cap*2/\stop=Yac heap(n2w(40*cap*2)))) /\ (forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w) /\ YeKh X s0 t stop rows(YeH0 R heap base slots) /\YeGq(YeH0 R heap base slots)stop/\ YeGr t out(YeH0 R heap base slots) /\regions_disjoint(YeH0 R heap base slots).
Proof.
intros State Below Data Disj Rl Sl M Hp Limit L W Id Run.
pose proof Sl as(V&Count&Cap&Wd&Before&SepL& (_&DataLimit)).
pose proof(Data l data count cap Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1&_&L3).
destruct(Below data(cap*40)Rd)as(D1&_&D3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
set(frame:={|cells:=fun a=>w2n a+8<=w2n heap/\outside_bytes a data(cap*40) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w;holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:YCJ s l data heap count cap 40 frame).
{ split;[exact V|split;[exact Count|split;[exact Cap|split;[lia|split;[exact DataLimit|]]]]].
intros a(A1&A2&A3);auto. }
destruct(Ye8Y s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before D3 Layout Run)as(stop&base&used&slots&Ht&Stop&Lb&Bs&Cases&Used&Layout2).
destruct(Ydzd s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Layout Run)as(ptr0&_&_&Keep).
destruct(Ye7o s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before ltac:(lia)Layout Run)as(ptr&base0&used0&slots0&Rv&_&Start&End&_&_&Layout0).
pose proof Layout2 as(V2&UsedLe&Slots&_&Span2&_).
pose proof(Layout0 heap(N.le_refl _))as(V0&_&Slots0&_&Span0&_).
assert(B1:w2n base0+slots0*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YeGz t l base used slots base0 used0 slots0 V2 V0 B1 B2)as(-> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
set(R':=YeH0 R heap base slots).
assert(Incl:forall b len,R b len ->R' b len)by(intros b len H;left;exact H).
assert(Frame:forall a,cells frame a ->memory t a=memory s a)by(intros a C;exact(proj2(Keep a C))).
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(M1&_&M3).
apply Frame;cbn[cells frame].
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply YeGx;hcw In).
assert(O16:off<=16)by(cbn in In;lia).
split;[rewrite Off;lia|split].
- destruct(Disj l' 24 data(cap*40)Rl' Rd)as[(_&Bad)|Ap];[lia|].
unfold outside_bytes,YU in*;rewrite Off;lia.
- intros off2 In2 Eq.
destruct(Disj l' 24 l 24 Rl' Rl)as[(E&_)|Ap];[exact(Other E)|].
apply(f_equal w2n)in Eq;rewrite Off,YeGx in Eq by hcw In2.
unfold YU in Ap;cbn in In,In2;lia. }
exists stop,base,used,slots,ptr;split;[exact Ht|split;[exact Stop|split;[exact Rv|split;[exact Start|split;[exact End|]]]]].
split;[exact Lb|split;[exact Slots|split;[exact V2|split;[exact UsedLe|split;[exact Bs|split;[|split;[exact Heads|]]]]]]].
{ destruct Cases as[(-> & -> & ->)|(-> & -> & ->)];[left;auto|right;split;[reflexivity|split;[reflexivity|f_equal;f_equal;lia]]]. }
split;[|split;[|split]].
- apply(YeKo s t heap stop rows R R' State ltac:(lia)Dom Endian Incl).
+intros b len[H|(-> &_&Hb)];[left;exact H|right;exact Hb].
+intros a Ba Out;apply Frame;split;[exact Ba|split;[exact(Out _ _ Rd)|]].
intros off In Eq;subst a;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite YeGx in O by hcw In;cbn in In;lia.
- intros b len[H|(-> & -> &Hb)];[destruct(Below b len H);lia|lia].
- intros l' data' used' slots'[Rl'|(-> &Bad&_)]Sl';[|lia].
destruct(classical_dec(l'=l))as[->|Other].
+pose proof Sl' as(V' &_&_&_&_&_& (_&Fit')).
assert(B3:w2n data'+slots'*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YeGz t l base used slots data' used' slots' V2 V' B3 B2)as(-> & ->).
destruct Cases as[(-> & -> &_)|(-> & -> &_)];[left;exact Rd|right;split;[reflexivity|split;[reflexivity|lia]]].
+left;destruct(Below l' 24 Rl')as(M1&_&M3).
apply(Data l' data' used' slots' Rl').
destruct Sl' as(V' &Rest);split;[|exact Rest].
assert(B4:w2n l'+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(YeGy s t l' data' used' slots' B4);[|exact V'].
exact(Heads l' Rl' Other).
- intros b len b' len'[H|(-> & -> &Hb)][H'|(-> & -> &Hb')].
+exact(Disj b len b' len' H H').
+right;left;destruct(Below b len H);lia.
+right;right;destruct(Below b' len' H');lia.
+left;split;reflexivity.
Qed.
Theorem YeKs(s t:state 64 F)rows heap R out rv:Yfi X s0 s heap rows R out ->mapped s ->88<=w2n heap ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data hp,rv=ValWord heap/\w2n heap<=w2n hp/\Yfi X s0 t hp rows(YeGt R heap data)out/\ YeGt R heap data heap 24/\(forall b len,R b len ->YeGt R heap data b len).
Proof.
intros(State&Below&Data&Disj&Formed&Ro&Hp&Al&Limit)M Floor Esz Cap Run.
destruct(YeKq s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)as(data&hp& -> &Ht&Bnd&State' &Below' &Data' &Rh&Head&Al').
destruct(Ye2M s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia)ltac:(lia)ltac:(change(80<18446744073709551616);lia)Run)as(data2&stop2&_&_&_&_&New).
destruct(Below out 96 Ro)as(_&_&O3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(YeH1 R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> &_)|(_&Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3).
apply(YeH5 s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(YdJ9 s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite YeGx by hcw In;cbn in In;lia|exact Run].
Qed.
Theorem YeKt(s t:state 64 F)rows heap R out l idx rv:Yfi X s0 s heap rows R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->exists stop base slots ptr,rv=ValWord ptr/\w2n heap<=w2n stop/\ Yfi X s0 t stop rows(YeH0 R heap base slots)out/\YeH0 R heap base slots base(slots*40) /\ w2n base<=w2n ptr/\w2n ptr+40<=w2n base+slots*40/\0<slots/\(forall b len,R b len ->YeH0 R heap base slots b len).
Proof.
intros(State&Below&Data&Disj&Formed&Ro&Hp&Al&Limit)Rl M L W Id Run.
destruct(Formed l Rl)as(data&count&cap&Sl).
pose proof Sl as(_&_&_&_&_&SepL&SepD).
destruct(YeKr s t rows heap R out l data count cap idx rv State Below Data Disj Rl Sl M Hp Limit L W Id Run)as(stop&base&used&slots&ptr&Ht&Stop&Rv&Start&End&Lb&Slots&V2&UsedLe&Bs&Cases&Heads&State' &Below' &Data' &Disj').
destruct(Below out 96 Ro)as(_&_&O3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(SlT:YRU t out l base used slots 40).
{ split;[exact V2|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact Lb|split;[exact SepL|]]]]]].
destruct Cases as[(-> & -> &_)|(-> & -> &_)];[exact SepD|split;[right;lia|lia]]. }
assert(Rl':YeH0 R heap base slots l 24)by(left;exact Rl).
exists stop,base,slots,ptr;split;[exact Rv|split;[lia|split]].
- split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact Disj'|split;[|split;[left;exact Ro|split;[exact Ht|split;[|lia]]]]]]]].
+intros l'[Rl''|(-> &Bad&_)];[|lia].
destruct(classical_dec(l'=l))as[->|Other];[exists base,used,slots;exact SlT|].
destruct(Formed l' Rl'')as(d&u&c&Sl');exists d,u,c.
destruct(Below l' 24 Rl'')as(_&_&L3).
apply(YeH5 s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl'' Other).
+destruct Cases as[(_&_& ->)|(_&_& ->)];[exact Al|unfold Yac;apply aligned_align].
- split;[exact(Data' l base used slots Rl' SlT)|split;[exact Start|split;[exact End|split;[exact Slots|intros b len H;left;exact H]]]].
Qed.
Theorem YeKu(s t:state 64 F)heap rows R out rec0 r0 ret:Yfi X s0 s heap rows R out ->rows rec0 r0 ->code s=Yi ->Ya s(strlit "t")(Yq r0) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Yfi X s0 t heap rows R out.
Proof.
intros(G&Reg)H0 C T Run.
pose proof G as((Rows&_) &_);destruct(Rows rec0 r0 H0)as(_&_& (B32&Row&Apart&Owned) &_).
pose proof Reg as(Below&_&_&_&_&Hp&Al&Limit).
rewrite<-B32 in Owned.
destruct(YeH9 s t heap r0 ret _ Row Owned C T Run)as(Row' &Owned').
pose proof(Ywu s t r0 heap ret(proj1 Row)C T Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Frame:forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->YoF base bytes(Yq r0)(array_keys(table_arrays_at r0))(array_nodes(table_arrays_at r0))(array_order(table_arrays_at r0)) (Yc9(table_arrays_at r0))(Qau.table_stride r0) ->YA base bytes x ->memory t x=memory s x).
{ intros base bytes x _ _ _ Out Cx;apply W;intros(c&k&Seg&Ck).
assert(Ap:Yau(fun b n=>b=base/\n=bytes)r0)by(apply YfH;intros b n(-> & ->);exact Out).
exact(YeHB base bytes c k x x(Ap base bytes c k(conj eq_refl eq_refl)Seg)Cx Ck eq_refl). }
assert(St1:YeHA t heap r0 R)by(split;[exact B32|split;[exact Row'|split;[exact Apart|rewrite<-B32;exact Owned']]]).
pose proof(YeKj X s0 s t heap heap rows R rec0 r0 r0 G H0(N.le_refl _)Dom Be Frame St1 eq_refl(fun c k S=>or_introl S))as G'.
assert(Keep:forall b len a,R b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Rb Ca;apply W;intros(c&k&Seg&Ck);exact(YeHB b len c k a a(Apart b len c k Rb Seg)Ca Ck eq_refl). }
assert(Ht:Yn t heap).
{ unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)C Run);exact Hp. }
split;[exact(YeKl X s0 s t heap heap rows R R rec0 r0(proj1 G)H0 G')|exact(regions_kept s t heap heap R out Reg Ht Al ltac:(lia)Keep)].
Qed.
Theorem YeKv(s t:state 64 F)heap rows R out l ret:Yfi X s0 s heap rows R out ->R l 24 ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->Yfi X s0 t heap rows R out.
Proof.
intros(State& (Below&Data&Disj&Formed&Ro&Hp&Al&Limit))Rl C L W Run.
destruct(Formed l Rl)as(data&used&slots&Sl).
pose proof Sl as((L0&L8&L16) &UsedLe&Slots&_&Before&SepL& (_&DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1&_&L3).
destruct(Below data(slots*40)Rd)as(D1&_&D3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Fit:w2n data+used*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
pose proof(YdzT s t l data used 40 ret C L W L0 L8 ltac:(lia)ltac:(change(72<18446744073709551616);lia)Fit Run)as Frame.
set(none:={|cells:=fun _:word 64=>False;holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:YCJ s l data heap used slots 40 none).
{ split;[exact(conj L0(conj L8 L16))|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact DLim|intros a[]]]]]]. }
destruct(Ye8f s t l data heap used slots 40 none ret C L W Before Layout Run)as(used' &Used' & (V' &Le' &_)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
pose proof(Yap(strlit "heap_ptr")YeH7(proj1 remove_keeps_heap)(Yh guestFn_bal_list_remove_idx,s)C(proj2 remove_keeps_heap)_ _ Run)as Glob.
assert(Keep:forall a,a<>(l+n2w 8)%w ->outside_bytes a data(slots*40) ->memory t a=memory s a).
{ intros a N O;apply Frame;[exact N|unfold outside_bytes in O;nia]. }
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(_&_&M3).
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply YeGx;hcw In).
apply Keep.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Off,YeGx in Eq by(cbn;auto;lia).
destruct(Disj l' 24 l 24 Rl' Rl)as[(E&_)|Ap];[exact(Other E)|unfold YU in Ap;cbn in In;lia].
- destruct(Disj l' 24 data(slots*40)Rl' Rd)as[(_&Bad)|Ap];[lia|unfold outside_bytes,YU in*;rewrite Off;cbn in In;lia]. }
assert(SlT:YRU t out l data used' slots 40).
{ split;[exact V'|split;[exact Le'|split;[exact Slots|split;[lia|split;[exact Before|split;[exact SepL|exact(conj(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Sl)))))))DLim)]]]]]]. }
split.
- apply(YeKi X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian);[|intros b len H;left;exact H|intros l0 H;exact H].
intros a Out _;apply Keep;[|exact(Out _ _ Rd)].
intros ->;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite YeGx in O by(cbn;auto;lia);lia.
- split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold Yn;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]].
+intros l' d u c Rl' Sl'.
destruct(classical_dec(l'=l))as[->|Other].
*pose proof Sl' as(V2&_&_&_&_&_& (_&Fit2)).
assert(B1:w2n d+c*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YeGz t l data used' slots d u c V' V2 B1 B2)as(-> & ->);exact Rd.
*apply(Data l' d u c Rl').
destruct(Below l' 24 Rl')as(_&_&M3).
apply(YeH5 t s out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
intros off In;symmetry;exact(Heads l' Rl' Other off In).
+intros l' Rl'.
destruct(classical_dec(l'=l))as[->|Other];[exists data,used',slots;exact SlT|].
destruct(Formed l' Rl')as(d&u&c&Sl');exists d,u,c.
destruct(Below l' 24 Rl')as(_&_&M3).
apply(YeH5 s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl' Other).
Qed.
Theorem YeKw(s z:state 64 F)rows rec0 r heap R out key idx ret:let tab:=Yq r in Yfi X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->evaluate(YeHb,s)=(Some(panSem.Return ret),z) ->Yfi X s0 z heap rows R out.
Proof.
intros tab Inv H0 M T K I Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfi X s0 en heap rows R out)by(apply(Ypp X s0 s);[reflexivity|exact Inv]).
pose proof(YwX en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
clearbody s1.
apply(Ypp X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yl u1=Yl s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeHd _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
apply(Ypp X s0 s1);[exact Fu|exact I1]. }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeHc _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(YaE YeHa _ _ _ _ eq_refl Tail)as(u2&Cl&Rest).
destruct(call_none _ _ _ _ Cl)as(b2&ls2&rt2&v2&z2&Entry&Body& ->).
pose proof Entry as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:Yp6 en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(Y7Q en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YOr en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ie2:Yfi X s0 en2 heap rows R out)by(apply(Ypp X s0 s1);[reflexivity|exact I1]).
pose proof(YeKv en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
destruct(evaluate_invariants _ _ _ _ Body)as(_&_&_&_&_&_&C2&_).
set(w2:=set_locals(locals s1)z2)in*.
assert(Iw:Yfi X s0 w2 heap rows R out)by(apply(Ypp X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=Yi)by(change(code z2=Yi);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
clearbody w2.
destruct(YaE YeHZ _ _ _ _ eq_refl Rest)as(u3&Dr&Rt).
rewrite(return_state _ _ _ _ Rt);apply(Ypp X s0 u3);[reflexivity|].
unfold YeHZ in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3&ls3&rt3&v3&z3&Entry3&Body3& ->).
pose proof Entry3 as(vs3&Args3&Look3&_).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as<-.
destruct del_decl as(ps&Dd& ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in*end.
assert(Ie3:Yfi X s0 en3 heap rows R out)by(apply(Ypp X s0 w2);[reflexivity|exact Iw]).
apply(Ypp X s0 z3);[reflexivity|].
exact(YeKu en3 z3 heap rows R out rec0 r v3 Ie3 H0 Cw eq_refl Body3).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as<-;exact Iw.
Qed.
Theorem YeKx(s z:state 64 F)rows heap R out acc addr key idx ret:Yfi X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->Yfi X s0 z heap rows R out.
Proof.
intros Inv M Acc Outer A K I Run.
rewrite remove_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")addr)by reflexivity.
pose proof(YwX en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
apply(Ypp X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yl u1=Yl s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeHd _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
apply(Ypp X s0 s1);[exact Fu|exact I1]. }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeHc _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv&last&Read&Rest& ->).
apply(Ypp X s0 last);[reflexivity|].
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(YOr en z1 acc addr rec _ Cen Te Ke Outer Get)as(r&Hr).
pose proof I1 as(((Rows&_) &_) &_);destruct(Rows rec r Hr)as(Gr&Mr&_).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as<-.
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1)in*.
assert(I2:Yfi X s0 s2 heap rows R out)by(apply(Ypp X s0 s1);[reflexivity|exact I1]).
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
exact(YeKw s2 _ rows rec r heap R out key idx ret I2 Hr M1 T2 K2 I2' Rest).
Qed.
Theorem YeKy(s t:state 64 F)heap rows R out rec0 r0 key w ret:let a0:=table_arrays_at r0 in Yfi X s0 s heap rows R out ->rows rec0 r0 ->YpJ(Yq r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(Yc9 a0)(Qau.table_stride r0)key 32 ->mapped s ->Ya s(strlit "t")(Yq r0) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r1,w2n heap<=w2n stop/\Yq r1=Yq r0/\Yfi X s0 t stop(Y59 rows rec0 r1)R out.
Proof.
intros a0(G&Reg)H0 Rel M T K V Rv Run.
pose proof G as((Rows&_) &_);destruct(Rows rec0 r0 H0)as(_&_& (B32&Row&Apart&Owned) &_).
pose proof Reg as(Below&_&_&_&_&Hp&Al&Limit).
rewrite<-B32 in Rel,Owned.
destruct(YeI6 s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' &Out).
pose proof(Yk7 s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->YA b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1&B2&B3).
exact(Frame b len x B1 B2 B3(proj1(YfH R r0)Apart b len Rb)Cx). }
destruct(YHv(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&H&Grows&Fits).
destruct(Y0r s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h&P&Ah).
rewrite H in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Reg':Y8K t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia)Keep).
destruct Rows' as[Same|(nodes&order&stop' &H' &_&Grown)].
- exists stop,r0;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeKj X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(YrJ t heap stop r0 Same Grows)|split;[exact Apart|rewrite<-B32;exact Out]]].
- unfold Yn in H';rewrite H in H';injection H' as<-.
set(r1:=QtC.relocated_row r0 heap nodes order).
pose proof Grown as((_&_&_& (_&_&_&_&_&pos' &nx&lv&sl&Lay' &_)) &_).
unfold r1,QtC.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yq]in Lay'.
pose proof Lay' as((_&NR&_) &_&KN&_).
assert(Segs:forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold YV,YIS,Yth,r1,QtC.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yq]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeKj X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite<-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_&_&B3);left;lia.
Qed.
Theorem YeKz(s u:state 64 F)rows rec0 r heap R out key:let tab:=Yq r in Yfi X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->YpJ tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc9(table_arrays_at r))(Qau.table_stride r)key 32 ->evaluate(YeHU,s)=(None,u) ->exists stop R1 r1,w2n heap<=w2n stop/\(forall b len,R b len ->R1 b len) /\Yq r1=tab/\Yfi X s0 u stop(Y59 rows rec0 r1)R1 out/\ R1 heap 24/\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\ forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold YeHU in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(Yqi _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yfi X s0 en1 heap rows R out)by(apply(Ypp X s0 s);[reflexivity|exact Inv]).
destruct(YeKs en1 u4 rows heap R out val Ie Me(YeKm X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)as(data&hp& -> &Grow&Inv1&Rh&Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in*.
assert(Iw:Yfi X s0 w hp rows(YeGt R heap data)out)by(apply(Ypp X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite YmM by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite YmM by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YsC).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite YmM by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&_&_&_&_&C4&_).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeHY in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yfi X s0 en2 hp rows(YeGt R heap data)out)by(apply(Ypp X s0 w);[reflexivity|exact Iw]).
destruct(YeKy en2 z hp rows(YeGt R heap data)out rec0 r key heap v Ie2 H0(YeKd _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Grow2&Addr&Inv2).
exists stop,(YeGt R heap data),r1;split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(Ypp X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.
End ProtectedSteps.
End QqH.
Module QCF.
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
Import QN QT QU Qbb QfC Qae Qad QaP Qar QZh.
Import alignment.
Import Qau Qa7.
Import QeU Qbc Qg9 Qjj Qf9 Qd0 Qn8 Qmp QgH Qax5.
Import QN QT QU Qad QQ Qae Qab Qf1 QiQ QJ QaP Qar Qct Qr1 Qc5 QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import Qf9.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qc5 QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YY0 {F}(s:state 64 F)heap acc(owns:word 64->N->Prop)(vals:word 64->Prop):=YAD s heap acc 20 24 owns \/ (YHX s heap acc 20 24(Ywa owns acc 24) /\YhL s acc(n2w 20*n2w 8)%w vals).
Theorem YeL0 {F}(s t:state 64 F)heap stop acc(owns owns':word 64->N->Prop)(vals vals':word 64->Prop):YY0 s heap acc owns vals ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b len,owns' b len ->owns b len \/w2n heap<=w2n b) ->(forall v,vals v ->vals' v) -> (forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->YY0 t stop acc owns' vals'.
Proof.
intros[Empty|(Pop&Rows)]Grows Dom Endian Widen Incl Same.
- left;apply(Ybmh s t heap stop acc 20 24 owns');try assumption.
destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(YeGs s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)]]]].
- right.
destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&H) &_).
pose proof Layout as((Floor&NR&OR) &_&_&_&_&_&_&_&Nodes&_).
assert(W:Ylf 20)by(left;left;reflexivity).
assert(Ready2:Yws t acc ks ns ord 20 24(2*half)pos next).
{ apply(Yblp s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia)Ak eq_refl W Dom Endian).
intros b len a Seg[_ In];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);apply Same;lia. }
split.
+exists ks,ns,ord,half,pos,next;split;[exact(YeGs s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)|split;[exact Ready2|]];repeat split;try assumption;lia.
+pose proof Ready2 as(((_&_&_&_&_&_&_&_&N2&_) &H2) &_).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Ybmc s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k<32 ->memory t(YbZ ns i(n2w k))=memory s(YbZ ns i(n2w k))).
{ intros k B;apply Same;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
rewrite(Yr4 ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold YfR in Tag,Val|-*;[rewrite<-(C 24 ltac:(lia));exact Tag|rewrite<-(C 8 ltac:(lia));exact Val].
Qed.
  Theorem YeL1 {F}(s t:state 64 F)heap acc owns vals key ad ret:YY0 s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->w2n key+20<=dimword 64 ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n acc ->mapped s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->Ya s(strlit "value")ad ->vals ad ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\YY0 t stop acc owns vals/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros State Bounds Query Fit Hp Al Limit Base M T K V Own Run.
assert(W:Ylf 20)by(left;left;reflexivity).
assert(Rows:YhL t acc(n2w 20*n2w 8)%w vals).
{ refine(Ybme s t acc heap 20 24 owns key ad ret vals _ Hp Limit Base M T K V W Own Run).
destruct State as[E|(O&R)];[left;exact E|right;exact(conj O R)]. }
destruct State as[Empty|(Owned&_)].
- destruct(Yblq s t acc heap 20 24 owns key ad ret Empty Bounds Hp Limit M T K V Run)as(Ht&Ot&Keep).
exists heap;split;[exact Ht|split;[exact Al|split;[lia|split;[right;exact(conj Ot Rows)|exact Keep]]]].
- destruct(Ybll s t acc heap key ad ret 20 24 3 owns Owned Bounds Query Fit Hp Al Limit Base W eq_refl M T K V Run)as((stop&Ht&At&Bound&Ot) &Keep).
exists stop;split;[exact Ht|split;[exact At|split;[exact Bound|split;[right;exact(conj Ot Rows)|exact Keep]]]].
Qed.
End QCF.
Module Qay8.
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
Import QN QT Qbb QfC Qae Qad QaP QZh.
Import alignment.
Import Qau Qa7.
Import QBD Qark.
Import QN QT Qad Qae Qab Qf1 QiQ QJ QaP QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8 Qbl.
Import Base.
Import QlW QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeL2 {F}(s:state 64 F):=forall hp,Yn s hp ->aligned 3 hp.
Lemma YeL3 {F}(s mid:state 64 F)width cap l:code s=Yi ->Yn s l ->w2n l<=w2n Yy ->evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye2b width cap),s)=(None,mid) ->YeL2 mid.
Proof.
intros C Hp Limit Make.
destruct(Ydi s mid(Some(strlit "l"))_ _ Make)as(b&ls&sh&rv&z& (vs&A&Look&Tick) &Run&Same&Loc).
cbn[Ye2b extra.OPT_MMAP eval]in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YdJA entry z l rv C Hp Limit Run)as(esz&cp&_&_&HZ&_).
intros hp H;unfold Yn in H,HZ.
assert(G:globals mid=globals z)by exact(f_equal(@globals 64 F)Same).
rewrite G,HZ in H;injection H as<-;apply aligned_align.
Qed.
End Qay8.
Module Qay9.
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
Import QN QT QU Qaa QaM QaD QaH Qbb QfC QaZ Qae Qad QaP QZh.
Import alignment.
Import Qau Qa7.
Import Qca Qark QG.
Import QN QT QU Qaa Qad QQ Qae Qab QaH QaM QaD Qf1 QiQ QJ QaP QZh Q26.
Import SourceSemantics.
Import extra.
Import QiQ QaD.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq QY Qj0 Qh8 Qbl.
Import Base.
Import QlW QV1 QdF Qfn Qarl QWm QZg QYM Q2a QaX Qay8 Q26 QYw Qca.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeL4 {A}(m:fmap mlstring A)k x v:k<>x ->FLOOKUP(m|+ (x,v))k=FLOOKUP m k.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YeL5 {F}(s t:state 64 F)off p ad tab ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye2X off p,s)=(Some(panSem.Return ret),t) ->exists u fin stop,reached(Ye2X off p)s p u/\Ye2V s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run;pose proof(Y0d _ _ _ _ _ s t ret Run)as Tick.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root(Ye2X off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "htab_new")Ye2T b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye2U s z tab b ls rt val M H Low High Al Entry Get)as(-> &stop&New&Prior).
destruct(YaE(Ye2R off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:Ya writer(strlit "t")tab)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[exact(Ye2W s writer u off ad tab stop(YI _ _ _ _ Get M)Aw T Small Old New Prior Put)|split;[exact Tail|split;[exact EndMem|rewrite(proj1(Ybl _ _ _ _ Put));unfold writer;rewrite YmM by discriminate;reflexivity]]]].
Qed.
Lemma YeL6 {F}(s t:state 64 F)off p ad tab ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye2Y off p,s)=(Some(panSem.Return ret),t) ->exists u stop,reached(Ye2Y off p)s p u/\Ye2V s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),t) /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run.
destruct(YaE(YbnN 32 4)_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaE(Ye2R off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(YbnO s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity)Call)as(T& (stop&New) &Prior).
destruct(Ydi s mid(Some(strlit "t"))_ _ Call)as(b&ls&sh&v&fin&Entry&E&Frame&Loc).
assert(Am:Ya mid(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(Ye2W s mid u off ad tab stop(YI _ _ _ _ Call M)Am T Small Old New Prior Put)|split;[exact Tail|rewrite(proj1(Ybl _ _ _ _ Put)),Loc;cbn[YEY];apply YeL4;discriminate]]].
Qed.
Lemma YeL7 {F}(s t:state 64 F)width cap off p l ad ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Ye2h width cap off p,s)=(Some(panSem.Return ret),t) ->exists u fin data stop,reached(Ye2h width cap off p)s p u/\Ye2f s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(Y0d _ _ _ _ _ s t ret Run)as Tick.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root(Ye2h width cap off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "lst_new")(Ye2b width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye2c s z width cap b ls rt l val M H High W K Fit Entry Get)as(data&stop& -> &End&Below&Span&Older&New).
destruct(YaE(Ye2d off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:Ya writer(strlit "l")l)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybl _ _ _ _ Put)as(Loc&G).
assert(Hp:Yn u stop)by(unfold Yn;rewrite G;exact End).
assert(Au:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|split;[exact EndMem|rewrite(proj1(Ybl _ _ _ _ Put));unfold writer;rewrite YmM by discriminate;reflexivity]]]].
split;[exact(YI _ writer _ _ Put(YI _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbS writer u _(Var Local(strlit "l"))_ l(Ybh writer _ _(n2w off)Aw)L Put)as(_&_&Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(Ye2P writer u out ad off l data 0 cap width Aw L Small Old(New out Order)Put).
Qed.
Lemma YeL8 {F}(s t:state 64 F)width cap off p l ad ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Ye2g width cap off p,s)=(Some(panSem.Return ret),t) ->exists u data stop,reached(Ye2g width cap off p)s p u/\Ye2f s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),t) /\YeL2 u/\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
destruct(YaE(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye2b width cap))_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaE(Ye2d off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
pose proof(YeL3 s mid width cap l(proj1 M)H High Call)as HA.
pose proof(proj2(Ybl _ _ _ _ Put))as GPut.
destruct(Ye2e s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data&stop&Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(YI _ mid _ _ Put(YI _ s _ _ Call M))|exact Post]|split;[exact Tail|split;[intros hp Hh;apply HA;unfold Yn in*;rewrite<-GPut;exact Hh|destruct(Ydi s mid(Some(strlit "l"))_ _ Call)as(b0&ls0&sh0&rv0&z0&_&_&_&LocM);rewrite(proj1(Ybl _ _ _ _ Put)),LocM;cbn[YEY];apply YeL4;discriminate]]]].
Qed.
Theorem YeL9 {F}(s t:state 64 F)ad l ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->evaluate(Ye2k,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)nonce code balance_data nonce_data code_data stop,YeL2 caller/\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\ reached Ye2k s YZp caller/\evaluate(YZp,caller)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\ w2n l+24<=w2n balance_data/\w2n balance_data+160<=w2n nonce/\ w2n nonce+24<=w2n nonce_data/\w2n nonce_data+64<=w2n code/\ w2n code+24<=w2n code_data/\w2n code_data+48<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->Ye2l caller out ad 16 l balance_data 4 40/\ Ye2l caller out ad 24 nonce nonce_data 4 16/\Ye2l caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(YeL7 s t 40 4 16 _ l ad ret M H High A Old ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&bd&nonce&P1&First&Rest&Mem&KA1).
pose proof First as(Mu&Hu&Au&Hd1&Span1&_);change(w2n bd+160<=w2n nonce<=w2n Yy)in Span1.
destruct(YeL8 u fin 16 4 24 _ nonce ad ret Mu Hu(proj2 Span1)Au ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Rest)as(v&nd&code&P2&Second&More&_&KA2).
pose proof Second as(Mv&Hv&Av&Hd2&Span2&_);change(w2n nd+64<=w2n code<=w2n Yy)in Span2.
destruct(YeL8 v fin 24 2 32 YZp code ad ret Mv Hv(proj2 Span2)Av ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)More)as(caller&cd&stop&P3&Third&Last&HA&KA3).
pose proof Third as(Mc&Hc&Ac&Hd3&Span3&_);change(w2n cd+48<=w2n stop<=w2n Yy)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_&_&_&_&_&F1&_);destruct Second as(_&_&_&_&_&F2&_);destruct Third as(_&_&_&_&_&F3&_).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_&_&_&_&_&_&B);pose proof Second as(_&_&_&_&_&_&Nn);pose proof Third as(_&_&_&_&_&_&C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:Ye2l v out ad 16 l bd 4 40)by(eapply Ye2m;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply Ye2m;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply Ye2m;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
Theorem YeLA {F}(s t:state 64 F)ad tab1 ret:mapped s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n tab1 ->evaluate(Y7n,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,YeL2 caller/\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached Y7n s YZp caller/\evaluate(YZp,caller)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n l1/\ w2n l1+24<=w2n d1/\w2n d1+160<=w2n l2/\w2n l2+24<=w2n d2/\w2n d2+64<=w2n l3/\w2n l3+24<=w2n d3/\w2n d3+48<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->Ye2t caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(YeL5 s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem&KA1).
destruct(YeL6 u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2&KA2).
destruct(YeL9 v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)as(caller&fin&l2&l3&d1&d2&d3&stop&HA&KA3&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YBE v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(Ye2s u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YBE v ad tab l1(Build_record_table off 32 32 4) ->YBE caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(Ye2s v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yo in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qay9.
Module QtO.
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
Import QN QT QU QaD Qt7 Qbb QfC QZ Qag Qae Qad QaP Qar Q0H QZh.
Import alignment.
Import Qau QOT Qfj Qa7.
Import Qbc Qca.
Import QjI.
Import QN QT QU QZ Qad QQ Qae Qab Qax QaD Qf1 QiQ QJ QaP Qar Qct QwM Q0j QHP Qr1 Qt7 QZh Q26.
Import SourceSemantics.
Import extra.
Import QjI QHP QiQ QaD Qt7 Q0j QwM.
Import QaxA.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8 Qay7 QTz.
Import QqH.
Import QCF.
Import Base.
Import QlW QWm QYM QaX QCF QqH Qay7.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qay9 QuH Qew QEf ProtectedGlobal.
Import QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yvi(rows:word 64->table_instance->Prop)(R X:word 64->N->Prop):word 64->N->Prop:=fun b n=>R b n \/X b n \/exists rec r,rows rec r/\(YV r b n \/(b=rec/\n=24)).
Definition YFN(rows:word 64->table_instance->Prop)(v:word 64):=exists r,rows v r.
Definition YjD {F}(s:state 64 F)heap acc rows R X:=FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc/\YY0 s heap acc(Yvi rows R X)(YFN rows).
Lemma YeLB {F} X(s0 s:state 64 F)heap stop rows R ad r:YeKh X s0 s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(Yq r) ->w2n ad+24<=w2n stop ->memory s ad=Word(Yq r) ->memaddrs s ad ->YeHA s stop r R ->outside_regions R ad -> (forall c k,YV r c k ->w2n(Yq r)<=w2n c) -> (forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->YeKh X s0 s stop(fun rec q=>rows rec q \/(rec=ad/\q=r))R.
Proof.
intros(G&XS&Fz)Le Floor Gap Room Cell Dom St Out Segs Below HS.
split;[exact(YeKf s heap stop rows R ad r G Le Floor Gap Room Cell Dom St Out Segs Below HS)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1&B2&B3&Ap&Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec q[H|(-> & ->)];[exact(Rw rec q H)|].
split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|left;lia].
Qed.
  Lemma YeLC {F} X(s0 s t:state 64 F)heap stop rows R:YeKh X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b n a,Yvi rows R X b n ->YA b n a ->memory t a=memory s a) ->YeKh X s0 t stop rows R.
Proof.
intros((Rows&Pairs) &XS&Fz)Le Dom Be Same.
split;[split;[|exact Pairs]|split].
- intros rec r H;destruct(Rows rec r H)as(G&Ma& (B32&Row&Ap&Ow) &Out&B1&B2).
assert(Seg:forall c k a,YV r c k ->YA c k a ->memory t a=memory s a)by(intros c k a S Ca;apply(Same c k a);[right;right;exists rec,r;split;[exact H|left;exact S]|exact Ca]).
split;[rewrite(Same rec 24 rec);[exact G|right;right;exists rec,r;split;[exact H|right;split;reflexivity]|unfold YA;lia]|].
split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]].
split;[exact B32|split;[exact(YrJ t heap stop r(YeM s t heap r Row Dom Be Seg)Le)|split;[exact Ap|]]].
exact(YYx s t heap r _ _ Row Dom Seg Ow).
- intros b n Xb;destruct(XS b n Xb)as(B1&B2&B3&Ap&Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|exact Rw]]]].
- intros b n a Xb Ca;rewrite(Same b n a);[exact(Fz b n a Xb Ca)|right;left;exact Xb|exact Ca].
Qed.
Lemma YeLD {F} X(s0 s:state 64 F)heap rows R out:Yfi X s0 s heap rows R out ->forall b n,Yvi rows R X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n heap.
Proof.
intros(((Rows&_) &XS&_) & (Below&_))b n[Rb|[Xb|(rec&r&H& [Seg|(-> & ->)])]].
- exact(Below b n Rb).
- destruct(XS b n Xb)as(B1&B2&B3&_);lia.
- destruct(Rows rec r H)as(_&_& (_&Row&_) &_);exact(YC5 s heap r b n Row Seg).
- destruct(Rows rec r H)as(_&_&_&_&B1&B2);lia.
Qed.
Lemma YeLE {F}(s:state 64 F)heap acc owns vals:YY0 s heap acc owns vals ->w2n acc+88<=w2n heap.
Proof.
intros[(ks&ns&ord&half&Lay&_&_&_&_&_&_&End&_)|((ks&ns&ord&half&pos&next&_& ((Lay&_) &_) &_&_&_&_&_&_&End) &_)];pose proof Lay as((TR&NR&OR) &_);lia.
Qed.
Lemma return_var {F}(st t:state 64 F)x v:evaluate(panLang.Return(Var Local x),st)=(Some(panSem.Return v),t) ->FLOOKUP(locals st)x=Some v.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(locals st)x)as[w|];[destruct(_<=?_)|];intro E;injection E as E _;congruence.
Qed.
Example setter_keeps_accounts:keeps_key(strlit "bal_accounts")YhK(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YeLF {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Yfi X s0 s heap rows R out ->YjD s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcJ key 20 a ->exists b n,X b n/\YA b n a) ->w2n key+20<=dimword 64 ->evaluate(YIk,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YFN rows' ptr/\ Yfi X s0 t heap' rows' R out/\YjD t heap' acc rows' R X.
Proof.
intros Inv(Acc&Base&AS)M K Q Fit Run.
pose proof Inv as(G&Reg);pose proof Reg as(Below&Data&Disj&Formed&Ro&Hp&Al&Limit).
pose proof(YeLE s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1&_&O3).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&CallA&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_=>destruct(YdU en z(n2w 40)val(proj1 M)eq_refl CallA)as(p&Ptr&Grow&Lim2& -> &Mem&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yn in Hp';rewrite Hp' in Ptr;injection Ptr as<-.
set(tab1:=Yac heap(n2w 40))in*.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ CallA M).
assert(He:Yn entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite YmM by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ&_&BeZ&_).
destruct(YeLA entry u heap tab1 _ Me He ltac:(unfold sourceBase in*;lia)Lim2 ltac:(apply aligned_align)(YaT _ _ _)Grow Tail)as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&HA&KA&At&Pub&FrU&Mc&AdC&Hc&Bd1&Bd2&Bd3&Bd4&Bd5&Bd6&Bd7& (Bd8&Bd9) &Before&Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries&Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yaj _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YeKi X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1&_).
destruct T1 as((Dom0&Cell0) &T88&Empty1).
destruct(YeKe caller stop tab1 R YA5 ltac:(unfold sourceBase in*;lia)Empty1 ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks&ns&ord&half&St&Segs).
set(rn:=fresh_row tab1 ks ns ord half)in*.
assert(Cell:memory caller heap=Word(Yq rn)).
{ unfold Yj in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(YeLB X s0 caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)Cell DomH St ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap/\q=rn))in*.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y8K caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YA in Ca;lia. }
assert(InvC:Yfi X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:YY0 caller stop acc(Yvi rows' R X)(YFN rows')).
{ apply(YeL0 s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r&H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec&r& [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold YZp in Pub.
destruct(YaE(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YeHY in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
destruct(YeL1 en2 z2 stop acc(Yvi rows' R X)(YFN rows')key heap v2 ASc(YeLD X s0 caller stop rows' R out InvC)ltac:(intros a0 Qa;destruct(Q a0 Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[right;left;exact Xb|exact Ca])Fit Hc AlC Bd9 ltac:(lia)Mc eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2&Ht2&At2&Bound2&AS2&Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2&_&Be2&_).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as<-.
pose proof(Yap(strlit "bal_accounts")YhK Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yl(set_locals(locals caller)z2)=Yl z2)by reflexivity.
exists stop2,rows';split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:Yl u=Yl z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(Ypp X s0 z2);[transitivity(Yl u);[reflexivity|exact Fin]|].
split;[exact(YeLC X s0 caller z2 stop stop2 rows' R G2 ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:YjD z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with|-YjD ?T _ _ _ _ _=>change(YjD(Yl T)stop2 acc rows' R X);replace(Yl T)with(Yl z2)by(rewrite<-Fin;reflexivity)end.
exact AI.
Qed.
Example ensure_body_exact:Yh guestFn_bal_ensure_account=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YIk).
Proof. vm_compute;reflexivity. Qed.
Lemma YeLG {F}(st t:state 64 F)e w:evaluate(panLang.Return e,st)=(Some(panSem.Return w),t) ->eval st e=Some w.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st e)as[x|];[destruct(_<=?_)|];intro E;injection E as E _;congruence. Qed.
Lemma YeLH {F}(s:state 64 F)heap acc rows R X:YY0 s heap acc(Yvi rows R X)(YFN rows) ->Yp6 s acc(YFN rows).
Proof.
intros[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Rows)];[left;exact Empty|].
exact(Ybmd s acc heap 20 24 _ _ Owned Rows).
Qed.
  Theorem YeLI {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Yfi X s0 s heap rows R out ->YjD s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcJ key 20 a ->exists b n,X b n/\YA b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YFN rows' ptr/\ Yfi X s0 t heap' rows' R out/\YjD t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc&Base&AS).
rewrite ensure_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YeLH s heap acc rows R X AS)as Outer.
pose proof(YwX en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfi X s0 s1 heap rows R out)by exact(Ypp X s0 s s1 heap rows R out F1 Inv).
assert(A1:YjD s1 heap acc rows R X)by(change(YjD(Yl s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YsC).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite YmM by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(YeLG _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YOr en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YeHd _ _ _ _ Gd)as Fu.
exists heap,rows;split;[lia|split;[intros rec r H;exact H|split;[exact Own|split]]].
+apply(Ypp X s0 s1);[exact Fu|exact I1].
+lazymatch goal with|-YjD ?T _ _ _ _ _=>change(YjD(Yl T)heap acc rows R X);replace(Yl T)with(Yl s1)by(rewrite<-Fu;reflexivity)end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeHc _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(YeLF X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q Fit Tail)as(heap' &rows' &Le&Incl&Own&I2&A2).
exists heap',rows';split;[exact Le|split;[exact Incl|split;[exact Own|split]]].
+apply(Ypp X s0 u);[reflexivity|exact I2].
+lazymatch goal with|-YjD ?T _ _ _ _ _=>change(YjD(Yl T)heap' acc rows' R X);replace(Yl T)with(Yl u)by reflexivity end.
exact A2.
Qed.
End QtO.
Module QrE.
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
Import QN QT QU Qaa Qbb QfC QZ Qag Qad QaP Qar QZh.
Import alignment.
Import Qau Qa7.
Import QeU Qbc Qjj Qf9 Qd0 Qn8 Qmp QdG QgH Qem.
Import QN QT QU QZ Qaa Qad QQ Qab Qf1 QiQ QJ QaP Qar Qdg Qr1 QZh Q26.
Import SourceSemantics.
Import extra.
Import QiQ.
Import Qf9.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Import QqH.
Import QCF.
Import Base.
Import QlW QaX QCF QqH.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qew QEf ProtectedGlobal.
Import QbJ QtO.
Import QaN QaI Qfp Qom QrT.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition accounts_at {F}(s:state 64 F)(heap acc:word 64)(owns:word 64->N->Prop)(vals:word 64->Prop)(ks ns ord:word 64)half:=let cap:=2*half in(YdT s acc ks ns ord(n2w 0)20 24 cap/\Ydt s acc(n2w 0)(n2w 1)cap 24/\Yej s acc/\1<=half/\ aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n heap/\Ywa owns acc 24 ks ns ord cap) \/ (exists pos next,Ywa owns acc 24 ks ns ord cap/\Yws s acc ks ns ord 20 24 cap pos next/\ 0<w2n next<=cap/\w2n next=2*w2n pos/\1<=half/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n heap/\ YhL s acc(n2w 20*n2w 8)%w vals).
Lemma YKo {F}(s:state 64 F)heap acc owns vals:YY0 s heap acc owns vals ->exists ks ns ord half,accounts_at s heap acc owns vals ks ns ord half.
Proof.
intros[(ks&ns&ord&half&A)|((ks&ns&ord&half&pos&next&A) &Rows)];exists ks,ns,ord,half;[left;exact A|right].
destruct A as(A1&A2&A3&A4&A5&A6&A7&A8&A9);exists pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 Rows))))))))).
Qed.
Lemma Y4L {F}(s:state 64 F)heap acc owns vals ks ns ord half:accounts_at s heap acc owns vals ks ns ord half ->YY0 s heap acc owns vals.
Proof.
intros[A|(pos&next&A1&A2&A3&A4&A5&A6&A7&A8&A9&Rows)];[left;exists ks,ns,ord,half;exact A|right].
split;[exists ks,ns,ord,half,pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8 A9))))))))|exact Rows].
Qed.
Lemma YeLJ {F}(s:state 64 F)heap acc owns vals ks ns ord half:sourceBase<=w2n acc ->accounts_at s heap acc owns vals ks ns ord half ->forall c k,Yth acc ks ns ord(2*half)24 c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n heap/\(forall b n,owns b n ->YU c k b n).
Proof.
intros Base A c k Seg.
assert(Pack:exists pos,YdT s acc ks ns ord pos 20 24(2*half) /\1<=half/\w2n ord+(2*half+1)*8<=w2n heap/\Ywa owns acc 24 ks ns ord(2*half)).
{ destruct A as[(L&_&_&Mn&_&_&_&E&Sp)|(pos&next&Sp& ((L&_) &_) &_&_&Mn&_&_&_&E&_)]; [exists(n2w 0);exact(conj L(conj Mn(conj E Sp)))|exists pos;exact(conj L(conj Mn(conj E Sp)))]. }
destruct Pack as(pos&L&Mn&E&Sp).
pose proof(table_segments_fit s acc ks ns ord pos 20 24(2*half)heap L E c k Seg)as Fit.
pose proof L as((TR&NR&OR) &KF&KN&_).
split;[unfold Yth in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|].
split;[unfold Yth in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|split;[exact Fit|]].
intros b n Ob;destruct(Sp b n Ob)as(H1&H2&H3&H4).
unfold Yth in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YU in*;lia.
Qed.
  Lemma Y85 {F}(s t:state 64 F)heap stop acc owns owns' vals vals' ks ns ord half:accounts_at s heap acc owns vals ks ns ord half ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall c k a,Yth acc ks ns ord(2*half)24 c k ->YA c k a ->memory t a=memory s a) ->Ywa owns' acc 24 ks ns ord(2*half) ->(forall v,vals v ->vals' v) ->accounts_at t stop acc owns' vals' ks ns ord half.
Proof.
intros A Le Dom Be Same Sep' Incl.
assert(Hdr:forall a,w2n acc<=w2n a ->w2n a+8<=w2n acc+88 ->memory t a=memory s a)by(intros a L H;apply(Same acc 88 a);[left;split;reflexivity|unfold YA;lia]).
destruct A as[(L&Hd&Em&Mn&Ak&An&Ao&E&Sp)|(pos&next&Sp&Ready&Nx&Tw&Mn&Ak&An&Ao&E&Rows)].
- left.
destruct(YeGw s t heap stop acc 20 24 owns ltac:(exists ks,ns,ord,half;exact(conj L(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj E Sp)))))))))Le Dom Hdr)as(ks' &ns' &ord' &h' &L' &Hd' &Em' &Mn' &Ak' &An' &Ao' &E' &Spx).
assert(Ek:ks'=ks/\ns'=ns/\ord'=ord/\h'=half).
{ pose proof L as(_&_&_&_&_&_&_&K32&N40&_&O48);pose proof L' as(_&_&_&_&_&_&_&K32' &N40' &_&O48').
destruct K32 as[_ A1];destruct K32' as[_ A2];destruct N40 as[_ B1];destruct N40' as[_ B2];destruct O48 as[_ C1];destruct O48' as[_ C2].
destruct(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D1];destruct(Hd' 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D2].
unfold Yj in*;rewrite Hdr in A2,B2,C2,D2 by(rewrite Yo by(pose proof(w2n_lt ns);destruct L as((TR&_) &_);lia);lia).
rewrite A1 in A2;rewrite B1 in B2;rewrite C1 in C2;rewrite D1 in D2.
injection A2 as ->;injection B2 as ->;injection C2 as ->.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in D2;cbn beta iota in D2.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite !w2n_n2w in D2;change(dimword 64)with 18446744073709551616 in D2.
destruct L as((TR&NR&OR) &_);change(w2n Yy)with 2952790016 in OR.
pose proof L' as((_&_&OR') &_);change(w2n Yy)with 2952790016 in OR'.
rewrite !N.mod_small in D2 by lia;lia. }
destruct Ek as(-> & -> & -> & ->);exact(conj L'(conj Hd'(conj Em'(conj Mn'(conj Ak'(conj An'(conj Ao'(conj E' Sep')))))))).
- right;exists pos,next;split;[exact Sep'|].
pose proof Ready as((Layout&H) &_).
pose proof Layout as((Floor&NR&OR) &_&_&_&_&_&_&_&Nodes&_).
assert(W:Ylf 20)by(left;left;reflexivity).
assert(Ready2:Yws t acc ks ns ord 20 24(2*half)pos next).
{ apply(Yblp s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia)Ak eq_refl W Dom Be).
intros b len a Seg Cw;exact(Same b len a Seg Cw). }
split;[exact Ready2|repeat split;try assumption;try lia].
pose proof Ready2 as(((_&_&_&_&_&_&_&_&N2&_) &H2) &_).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Ybmc s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k+8<=32 ->memory t(YbZ ns i(n2w k))=memory s(YbZ ns i(n2w k))).
{ intros k Bk;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Same ns((2*half+1)*32));[right;right;left;split;reflexivity|].
unfold YA;rewrite(Yr4 ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O.
split;lia. }
apply(Records i v I);unfold YfR in Tag,Val|-*;[rewrite<-(C 24 ltac:(lia));exact Tag|rewrite<-(C 8 ltac:(lia));exact Val].
Qed.
Definition YeLK(heap:word 64)(rows:word 64->table_instance->Prop)(R Y:word 64->N->Prop):=forall b n,Y b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n heap/\(forall b' n',R b' n' ->YU b n b' n') /\ forall rec r,rows rec r ->(forall c k,YV r c k ->YU b n c k) /\YU b n rec 24.
Lemma YeLL {F} X Y(s0 s:state 64 F)heap rows R out:Yfi X s0 s heap rows R out ->YeLK heap rows R Y ->Yfi(fun b n=>X b n \/Y b n)s s heap rows R out.
Proof.
intros((G&XS&_) &Reg)W;split;[split;[exact G|split]|exact Reg].
- intros b n[Xb|Yb];[exact(XS b n Xb)|exact(W b n Yb)].
- intros b n a _ _;reflexivity.
Qed.
Lemma YeLM {F} X Y(s0 s1 z:state 64 F)heap rows R out:Yfi(fun b n=>X b n \/Y b n)s1 z heap rows R out ->frozen X s0 s1 ->Yfi X s0 z heap rows R out.
Proof.
intros((G&XS&Fz) &Reg)F0;split;[split;[exact G|split]|exact Reg].
- intros b n Xb;exact(XS b n(or_introl Xb)).
- intros b n a Xb Ca;rewrite(Fz b n a(or_introl Xb)Ca);exact(F0 b n a Xb Ca).
Qed.
Lemma YeLN b n c k:YU b n c k ->YU c k b n.
Proof. unfold YU;lia. Qed.
Lemma YeLO(owns:word 64->N->Prop)acc ks ns ord cap: (forall b n,owns b n ->forall c k,Yth acc ks ns ord cap 24 c k ->YU c k b n) ->Ywa owns acc 24 ks ns ord cap.
Proof.
intros H b n O;unfold YoF.
split;[apply YeLN,(H b n O);left;split;reflexivity|split;[apply YeLN,(H b n O);right;left;split;reflexivity|split;[apply YeLN,(H b n O);right;right;left;split;reflexivity|apply YeLN,(H b n O);right;right;right;split;reflexivity]]].
Qed.
Example write_lookup_keeps_accounts:keeps_key(strlit "bal_accounts")YhK YWe=true.
Proof. vm_compute;reflexivity. Qed.
  Example remove_keeps_accounts:keeps_key(strlit "bal_accounts")YhK(Yh guestFn_remove_storage_write)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YeLP {F} X(s0 s z:state 64 F)heap rows R out acc key slot idx ret:Yfi X s0 s heap rows R out ->YjD s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->Yfi X s0 z heap rows R out/\YjD z heap acc rows R X.
Proof.
intros Inv(Acc&Base&AS)M K SL I Run.
destruct(YKo _ _ _ _ _ AS)as(ks&ns&ord&half&AT).
set(Y:=Yth acc ks ns ord(2*half)24).
assert(W:YeLK heap rows R Y).
{ intros c k Seg;destruct(YeLJ s heap acc _ _ ks ns ord half Base AT c k Seg)as(C1&C2&C3&Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YeLL X Y s0 s heap rows R out Inv W)as Inv'.
pose proof(YeKx _ s s z rows heap R out acc key slot idx ret Inv' M Acc(YeLH s heap acc rows R X AS)K SL I Run)as I4.
pose proof Inv as((_&_&Fz) &_).
pose proof I4 as((_&XS4&Fz4) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
split;[exact(YeLM X Y s0 s z heap rows R out I4 Fz)|].
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yap(strlit "bal_accounts")YhK Entries(Yh guestFn_remove_storage_write,s)(proj1 M)remove_keeps_accounts _ _ Run)as GA.
split;[rewrite GA;exact Acc|split;[exact Base|]].
apply(Y4L _ _ _ _ _ ks ns ord half).
apply(Y85 s z heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)Dom Be);[intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca)| |intros v H;exact H].
destruct AT as[(_&_&_&_&_&_&_&_&Sp)|(pos&next&Sp&_)];exact Sp.
Qed.
End QrE.
Module QayA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfA Qkb QrI Qeg Qab QeP Qaf QN QT QJ.
Definition YeLQ:= [strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write"].
Definition YeLR:= [strlit "htab_item";strlit "u256_eq"].
Definition YeLS f:= (YuC YeLR f||YuC YeLQ f)%bool.
Lemma YeLT {F} root(start:state 64 F)P:code start=Yi ->Yx5 root start P(YuC YeLQ) ->Yx5 root start P YeLS.
Proof.
intros Code Writes f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold YeLS in IsCall.
apply Bool.orb_true_iff in IsCall as[Read|Write].
2:{ exact(Writes f vs cmd ls rt Write Lookup on off result At Exec Kept). }
unfold YuC in Read.
apply existsb_exists in Read as(name&Listed&Name).
apply bool_decide_spec in Name;subst name.
change(List.In f[strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:Yl off=Yl on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item).
exact(YF5(Yh guestFn_htab_item)eq_refl on off _(YJ _ _ Code _ _ At)Exec).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq).
exact(YF5(Yh guestFn_u256_eq)eq_refl on off _(YJ _ _ Code _ _ At)Exec).
Qed.
End QayA.
Module QayB.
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
Import QN QT Qbb QfC QaP QZh.
Import alignment.
Import Qau Qa7.
Import QN QT Qab Qf1 QiQ QJ QaP QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Import Base.
Import QlW QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbJ.
Import QaN QaI Qfp Qom QrT QfA.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Example add_decl:exists ps sh,FLOOKUP Yi(strlit "add_storage_write")=Some(ps,(Yh guestFn_add_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Example remove_decl_full:exists ps sh,FLOOKUP Yi(strlit "remove_storage_write")=Some(ps,(Yh guestFn_remove_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
    End QayB.
Module QayC.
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
Import QN QT QU Qdc Qaa QaM Qa1 QaD Qt7 Qbb QfC QaZ Qae Qad QaP Qar QY1 QuD QZh.
Import alignment.
Import Qau Qa7.
Import QuD.
Import QjI.
Import QN QT QU Qaa Qad QQ Qae Qab QaM Qa1 Qax QaD Qf1 QiQ QJ QaP Qar QwM Q0j QHP Qt7 QZh QY1 Q26.
Import SourceSemantics.
Import extra.
Import QjI QHP QiQ QaD Qt7 Q0j QwM.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QCU QXi Qha QaBZ Qon QaT.
Import Qeg Qms Qhi Qgq Qj0 Qnm Qh8 QTz.
Import QqH.
Import Base.
Import QlW QaX QqH.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbJ.
Import QaN QaI Qfp Qom QrT QfA.
Import QdO.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section U256Steps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
  Theorem YeLU(s t:state 64 F)rows heap R out b len lo n:Yfi X s0 s heap rows R out ->R b len ->len<>24 ->w2n b<=lo ->lo+n<=w2n b+len ->memaddrs t=memaddrs s ->be t=be s ->globals t=globals s ->(forall x,Ymu lo n x ->memory t x=memory s x) ->Yfi X s0 t heap rows R out.
Proof.
intros(State&Below&Data&Disj&Formed&Ro&Hp&Al&Limit)Rb Len Lo Hi Dom Endian Glob Same.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Heads:forall l,R l 24 ->forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros l Rl off I;apply Same.
destruct(Below l 24 Rl)as(_&_&L3).
assert(Off:w2n(l+n2w off)%w=w2n l+off)by(apply YeGx;[cbn in I;lia|change(dimword 64)with 18446744073709551616;lia]).
destruct(Disj l 24 b len Rl Rb)as[(_&E)|Ap];[congruence|].
unfold Ymu,YU in*;rewrite Off;cbn in I;lia. }
split;[|split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold Yn;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]]].
- apply(YeKo X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian(fun _ _ H=>H)(fun _ _ H=>or_introl H)).
intros x Bx Out;apply Same;pose proof(Out b len Rb)as O;unfold outside_bytes,Ymu in*;lia.
- intros l d u c Rl Sl;apply(Data l d u c Rl).
destruct(Below l 24 Rl)as(_&_&L3).
apply(YeH5 t s out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off I;symmetry;exact(Heads l Rl off I).
- intros l Rl;destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3).
apply(YeH5 s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
exact(Heads l Rl).
Qed.
Theorem YeLV(s u:state 64 F)rows heap R out l idx nv ret:Yfi X s0 s heap rows R out ->mapped s ->R l 24 ->FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->evaluate(YeHX,s)=(Some(panSem.Return ret),u) ->exists stop R',w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Yfi X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z2&u6&Args&Look&Body&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact M.
assert(Ie:Yfi X s0 en heap rows R out)by(apply(Ypp X s0 s);[reflexivity|exact Inv]).
destruct(YeKt X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)as(stop&base&slots&ptr& -> &Grow&Inv2&Rb&Start&End&Slots&Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in*.
assert(I6:Yfi X s0 s6 stop rows(YeH0 R heap base slots)out)by(apply(Ypp X s0 z2);[reflexivity|exact Inv2]).
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply YsC).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite YmM by discriminate;exact V).
clearbody s6.
destruct(YaE(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7&Store&Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybh s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_&Below6&_).
destruct(Below6 base(slots*40)Rb)as(_&_&B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(YM8 _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite Yo by lia;lia)Width Store)as(GlobS&Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom&_&Endian&_).
pose proof(proj2(Ybl _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite Yo by lia;reflexivity).
pose proof(YeLU s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia)ltac:(lia)ltac:(lia)Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(YeH0 R heap base slots);split;[exact Grow|split;[exact Incl|]].
apply(Ypp X s0 u7);[reflexivity|exact I7].
Qed.
Theorem YeLW(s z:state 64 F)rows rec0 r heap R out key idx nv ret:let tab:=Yq r in Yfi X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->YpJ tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc9(table_arrays_at r))(Qau.table_stride r)key 32 ->evaluate(YWe,s)=(Some(panSem.Return ret),z) ->exists stop R' r',w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Yq r'=tab/\Yfi X s0 z stop(Y59 rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfi X s0 en heap rows R out)by(apply(Ypp X s0 s);[reflexivity|exact Inv]).
pose proof(YwX en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yfi X s0 s2 heap rows R out)by(apply(Ypp X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite YmM by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YsC).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nm Nl;unfold s2;rewrite YmM by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaE YeHW YeHX _ _ _ eq_refl Run2)as(u3&Choice&Up).
unfold YeHW in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.Q26.loc]in Choice.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
-   assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3&_&_&_&_&_&C3&_).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(YeKz X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)as(stop1&R1&r1&Grow1&Incl1&Addr1&I3&Rh&Lu3&Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(YeLV u3 u2(Y59 rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop&R' &Grow&Incl&I4).
exists stop,R',r1;split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(Ypp X s0 u2);[reflexivity|exact I4].
-   assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Yp6 en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(Y7Q en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YOr en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Yfi X s0 s3 heap rows R out)by(apply(Ypp X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YsC).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite YmM,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite YmM,Os2 by discriminate;exact V).
clearbody s3.
destruct(YeLV s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop&R' &Grow&Incl&I4).
exists stop,R',r;split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(Ypp X s0 u2);[reflexivity|exact(YeKn X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End U256Steps.
End QayC.
Module QayD.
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
Import QN QT QU Qdc Qa1 Qbb QfC Qag Qad QaP Qar QZh.
Import alignment.
Import Qau Qa7.
Import Qjj QFU.
Import QN QT QU Qad QQ Qab Qa1 Qax Qf1 QiQ QJ QaP Qar Qct QZh Q26.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QhS Qa6 Qao Qgv QdP Q7O QqB Q6y Q8m QCU QXi Qha QaBZ Qon QaT.
Import Qeg Qms Qhi Qgq Qj0 Qnm Qh8 QTz.
Import QqH.
Import Base.
Import QlW QaX QqH.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qew QEf ProtectedGlobal.
Import QcW QbJ QtO.
Import QaN QaI Qfp Qom QrT QrE QfA.
Import list.
Import QayC.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YeLX {F} X(s0 s:state 64 F)heap rows R out rec r key:Yfi X s0 s heap rows R out ->rows rec r -> (forall a,YcJ key 32 a ->exists b n,X b n/\YA b n a) ->YpJ(Yq r)heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc9(table_arrays_at r))(Qau.table_stride r)key 32.
Proof.
intros(((Rows&_) &XS&_) & (_&_&_&_&_&_&_&Limit))H Q.
destruct(Rows rec r H)as(_&_& (B32&Row&_&_) &_).
pose proof Row as((_&_&Wide& (_&Aks&_&_&End&pos&next&live&slots&Lay&_)) &_).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR,Limit.
assert(Cell:forall a,YcJ key 32 a ->w2n a+8<=w2n heap/\forall c k,YV r c k ->Ywp a c k).
{ intros a Qa;destruct(Q a Qa)as(b&n&Xb&Ca);destruct(XS b n Xb)as(B1&B2&B3&_&Rw);destruct(Rw rec r H)as(Sg&_).
split;[unfold YA in Ca;lia|intros c k Seg;pose proof(Sg c k Seg)as Ap;unfold YU,YA,Ywp in*;lia]. }
apply aligned_iff in Aks.
assert(Q0:YcJ key 32(byte_align(byte_offset key 0)))by(exists 0;split;[lia|reflexivity]).
assert(W0:w2n(byte_align(byte_offset key 0))=w2n key/8*8).
{ unfold byte_align;rewrite w2n_align,YzU by(pose proof(w2n_lt key);lia);rewrite N.add_0_r;reflexivity. }
destruct(Cell _ Q0)as(K8&_);rewrite W0 in K8.
assert(Kd:w2n key<w2n key/8*8+8)by(pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia));lia).
assert(Fit:w2n key+32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Wj:forall j,j<32 ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8)by(intros j J;exact(Yov key 32 j Fit J)).
assert(Top:w2n key+32<=w2n heap).
{ assert(Q31:YcJ key 32(byte_align(byte_offset key 31)))by(exists 31;split;[lia|reflexivity]).
destruct(Cell _ Q31)as(T8&_);rewrite Wj in T8 by lia.
pose proof(N.div_mod(w2n key+31)8 ltac:(lia));pose proof(N.mod_lt(w2n key+31)8 ltac:(lia));lia. }
split;[intros a Qa;destruct(Cell a Qa)as(A8&Out);split;[exact A8|exact(Out _ 88(or_introl(conj eq_refl eq_refl)))]|split;[exact Top|split]].
- set(len:=(Yc9(table_arrays_at r)+1)*Qau.table_stride r)in*.
set(ks:=array_keys(table_arrays_at r))in*.
change(w2n ks mod 2^3=0)in Aks;change(2^3)with 8 in Aks.
assert(Lm:len mod 8=0).
{ unfold len,Qau.table_stride;rewrite N.mul_comm,<-N.mul_assoc,N.mul_comm,N.Div0.mod_mul;reflexivity. }
assert(Lp:0<len)by(unfold len;unfold Qau.table_stride in*;nia).
destruct(classical_dec(w2n key+32<=w2n ks \/w2n ks+len<=w2n key))as[Ok|Bad];[exact Ok|exfalso].
destruct(N.le_gt_cases(w2n ks)(w2n key))as[Lo|Hi].
+destruct(Cell _ Q0)as(_&Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Ywp in O.
rewrite W0 in O.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia)).
pose proof(N.div_mod(w2n ks)8 ltac:(lia));pose proof(N.div_mod len 8 ltac:(lia)).
assert(D1:w2n ks/8<=w2n key/8)by(apply N.Div0.div_le_mono;lia).
assert(D3:(w2n ks+len)/8=w2n ks/8+len/8).
{ replace(w2n ks+len)with((w2n ks/8+len/8)*8)by lia;rewrite N.div_mul by lia;reflexivity. }
lia.
+set(j:=w2n ks-w2n key).
assert(J:j<32)by(unfold j;lia).
assert(Wq:YcJ key 32(byte_align(byte_offset key j)))by(exists j;split;[exact J|reflexivity]).
destruct(Cell _ Wq)as(_&Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Ywp in O.
rewrite Wj in O by exact J;unfold j in O.
replace(w2n key+(w2n ks-w2n key))with(w2n ks)in O by lia.
pose proof(N.div_mod(w2n ks)8 ltac:(lia));lia.
- intros a Qa;destruct(Cell a Qa)as(_&Out).
split;[exact(Out _ 88(or_introl(conj eq_refl eq_refl)))|split;[exact(Out _ _(or_intror(or_introl(conj eq_refl eq_refl))))|split;[exact(Out _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|exact(Out _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))]]].
Qed.
Theorem YeLY {F} X(s0 s z:state 64 F)heap rows R out acc key slot idx nv ret:Yfi X s0 s heap rows R out ->YjD s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] -> (forall a,YcJ key 20 a ->exists b n,X b n/\YA b n a) ->w2n key+20<=dimword 64 -> (forall a,YcJ slot 32 a ->exists b n,X b n/\YA b n a) ->evaluate(Yh guestFn_add_storage_write,s)=(Some(panSem.Return ret),z) ->exists heap' rows' R',w2n heap<=w2n heap' /\(forall b n,R b n ->R' b n) /\(forall rec,(exists r,rows rec r) ->exists r,rows' rec r) /\ Yfi X s0 z heap' rows' R' out/\YjD z heap' acc rows' R' X.
Proof.
intros Inv AI M K SL I V Shp QK FitK QS Run.
rewrite write_body_shape in Run;cbv[ProofBatch0071.Q26.loc]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Call1&Tail& ->).
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ien:Yfi X s0 en heap rows R out)by exact(Ypp X s0 s en heap rows R out eq_refl Inv).
assert(Aen:YjD en heap acc rows R X)by(change(YjD(Yl en)heap acc rows R X);exact AI).
destruct(YeLI X s0 en z1 heap rows R out acc key w Ien Aen M eq_refl QK FitK Call1)as(heap1&rows1&Le1&Inc1& (r&Hr) &I1&A1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in*end.
assert(I2:Yfi X s0 s2 heap1 rows1 R out)by exact(Ypp X s0 z1 s2 heap1 rows1 R out eq_refl I1).
assert(A2:YjD s2 heap1 acc rows1 R X)by(change(YjD(Yl s2)heap1 acc rows1 R X);exact A1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YsC).
assert(Os2:forall k,k<>strlit "ad" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s2;rewrite YmM by exact Nk;reflexivity).
assert(M2:mapped s2)by(split;[change(code z1=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ Call1))))))));exact(proj1 M)|change(memaddrs z1=ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Call1));exact(proj2 M)]).
clearbody s2.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv&last&Read&Rest& ->).
pose proof I2 as(((Rows2&_) &_&_) &_);destruct(Rows2 w r Hr)as(Gr&Mr&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ad2 in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read.
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as<-.
set(s3:=set_var(strlit "t")(Val(Word(Yq r)))s2)in*.
assert(I3:Yfi X s0 s3 heap1 rows1 R out)by exact(Ypp X s0 s2 s3 heap1 rows1 R out eq_refl I2).
assert(A3:YjD s3 heap1 acc rows1 R X)by(change(YjD(Yl s3)heap1 acc rows1 R X);exact A2).
assert(M3:mapped s3)by exact M2.
assert(T3:Ya s3(strlit "t")(Yq r))by(unfold Ya,s3;apply YsC).
assert(K3:Ya s3(strlit "slot")slot)by(unfold Ya,s3;rewrite YmM,Os2 by discriminate;exact SL).
assert(Id3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite YmM,Os2 by discriminate;exact I).
assert(V3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite YmM,Os2 by discriminate;exact V).
clearbody s3.
destruct A3 as(Acc3&Base3&AS3);destruct(YKo _ _ _ _ _ AS3)as(ks&ns&ord&half&AT).
set(Y:=Yth acc ks ns ord(2*half)24).
assert(W:YeLK heap1 rows1 R Y).
{ intros c k Seg;destruct(YeLJ s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1&C2&C3&Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YeLL X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(YeLX _ s3 s3 heap1 rows1 R out w r slot I3' Hr ltac:(intros a Qa;destruct(QS a Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(YeLW _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)as(stop&R' &r' &Le&InclR&Addr&I4).
pose proof I3 as((_&_&Fz3) &_).
pose proof I4 as((_&XS4&Fz4) &_).
pose proof(YeLM X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4&_&Be4&_).
set(rows2:=Y59 rows1 w r')in*.
assert(AT4:accounts_at last stop acc(Yvi rows2 R' X)(YFN rows2)ks ns ord half).
{ apply(Y85 s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply YeLO;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_&_&_&ApR&ApRows).
destruct O as[Rb|[Xb|(rec&q&H& [S'|(-> & ->)])]].
+exact(ApR b0 n0 Rb).
+destruct(YeLJ s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_&_&_&Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+exact(proj1(ApRows rec q H)b0 n0 S').
+exact(proj2(ApRows rec q H)).
- intros v(q&Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yap(strlit "bal_accounts")YhK Entries(YWe,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,rows2,R';split;[lia|split;[exact InclR|split]].
- intros rec(q&Hq);destruct(classical_dec(rec=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact(Inc1 rec q Hq)]].
- split.
+apply(Ypp X s0 last);[reflexivity|exact I5].
+assert(AI4:YjD last stop acc rows2 R' X)by(split;[rewrite GA;exact Acc3|split;[exact Base3|exact(Y4L _ _ _ _ _ _ _ _ _ AT4)]]).
lazymatch goal with|-YjD ?T _ _ _ _ _=>change(YjD(Yl T)stop acc rows2 R' X);replace(Yl T)with(Yl last)by reflexivity end.
exact AI4.
Qed.
End QayD.
Module Qlr.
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
Import alignment.
Import Ast.
Import Parameters.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import QN QT QU QQ QaP Qad QhS Qeg Qae QJ Qaf Qba Qdl Qms QG Qhi Qgq QY QmZ Qjs Qj0 Qab Qh8 QlP Qnk QnZ Qn0 Qnl Qar QdZ QoE Qjj Q0a QZO Q5o Qmp Qc5 QaYA QaT QeE Qa0 Qca Qbk QaYC Qag Qfq QeV QOS Qau Qa7 QbW Qoq Qaub Qbb QfC Qfn Qac Qzv Qav Qaq QauZ Qaua QatJ QKI QwM QaN QasP.
Import Qfj ProtectedGlobal.
Import Qao Qa6 Qf1 Qva Qke QaJ Qci QgF QPU Qof Qc4 QbX QlW QqB QuH QhC Q8U QtE Qa0a Q0y Qa0y QT7 QaX Qyw QaBZ QbJ Qez Qhl QjD QcQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
  Definition YBc {F}(s:state 64 F)hp buf(owns:word 64->N->Prop):=exists r,FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq r)) /\Yav r=60/\ YaC s hp r/\Yau(Yu5 owns buf)r.
Definition YeLZ {F}(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=exists hp,Yn s hp/\aligned 3 hp/\w2n h0<=w2n hp<=w2n Yy/\YBc s hp buf owns.
Definition Ycd {F}(owns:word 64->N->Prop)(s t:state 64 F):=forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Lemma YeLa {F} h0 buf owns(s t:state 64 F):Yl t=Yl s ->YeLZ h0 buf owns s ->YeLZ h0 buf owns t.
Proof.
intros Fr(hp&H&A&Rg&r&G&W& (L&Wd&Wide&C) &Ap).
exists hp;split;[change(Yn(Yl t)hp);rewrite Fr;exact H|split;[exact A|split;[exact Rg|]]].
exists r;split;[change(FLOOKUP(globals(Yl t))(Yaf true)=Some(ValWord(Yq r)));rewrite Fr;exact G|].
split;[exact W|split;[|exact Ap]].
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes r)_ C(N.le_refl _)Wd eq_refl).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Fr;reflexivity.
- change(be(Yl t)=be(Yl s));rewrite Fr;reflexivity.
- intros b n cell _ _;change(memory(Yl t)cell=memory(Yl s)cell);rewrite Fr;reflexivity.
Qed.
  Example storage_allocation_keeps_index:forallb(Qag.entry_ok(Yaf true)YO4)(functions guestAst)=true/\ keeps_key(Yaf true)YO4(YhT true)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example storage_set_heap_observer:forallb(YaG YGd Qke.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeLb {F}(initial s en:state 64 F):mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT true)s ->YgD s ->reached(YhT true)s setter en ->YgD en.
Proof.
intros M Base Root Range At.
assert(Rel:YVO(YhT true)s 0).
{ intros p u args body ls sh w R;exact(Ywd initial M Base p u args body ls sh w(reached_trans _ _ _ _ _ _ Root R)). }
refine(Ybcy(YhT true)s 0(YJ _ _(proj1 M)_ _ Root) (eq_trans(YQC _ _ _ _ Root)Base)Rel YGd storage_set_heap_observer Range ltac:(reflexivity)setter en At eq_refl(N.le_0_l _)).
Qed.
Section Live.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Reader:forall(vs:list(panSem.v 64))b ls rt(u v:state 64 F)val,lookup_code Yi(strlit "get_pre_tx_storage")vs=Some(b,(ls,rt)) ->reached root start b u ->evaluate(b,u)=(Some(panSem.Return val),v) ->YeLZ h0 buf owns u ->YeLZ h0 buf owns v/\Ycd owns u v.
Definition YeLc p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->YeLZ h0 buf owns s ->evaluate(p,s)=(Some(panSem.Return rv),t) ->YeLZ h0 buf owns t/\Ycd owns s t.
Lemma YeLd:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.
Lemma YeLe:YeLc(YhT true).
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp&H&A& (Lo&Max) &r&Name&Width&Ready&Apart).
destruct(YeB6 true s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye03 true s en C Site)as(tab&key&val&Table&T&Kk&V).
rewrite(proj2(Yaj _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as<-.
pose proof(YeBA true s en buf C K Site)as Arg.
destruct(YpF YbjL(YhT true)s en setter(w2n hp)setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YeLb initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaC en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbJ _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YhH s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(Ye7T true s en hp buf Ms H Max K YeLd Site a);unfold YA in Cell;unfold YU in Ap2;lia. }
assert(Bounds:forall b len,Yu5 owns buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YeBB en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart Bounds BufAl YeLd T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away2&_&Words).
assert(Glob:FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true)).
{ exact(Yap _ _(proj1 storage_allocation_keeps_index)(YhT true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top;split;[change(Yn(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
exists(YdN r arrays);split;[rewrite Glob;exact Name|split;[exact Width|split;[|exact Away2]]].
change(YaC(Yl t)top(YdN r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(Ye7T true s en hp buf Ms H Max K YeLd Site x);unfold YA in Cell;unfold YU in Ap2;lia.
Qed.
Lemma YeLf:YeLc(Yrd true).
Proof.
intros s t rv At K Live Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
rewrite(proj1 Ms)in Look.
assert(EnLive:YeLZ h0 buf owns(set_locals ls(dec_clock s)))by exact(YeLa h0 buf owns s _ eq_refl Live).
destruct(Reader vs b ls rt _ mid val Look Enter Get EnLive)as(MidLive&K1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(PreLive:YeLZ h0 buf owns pre)by exact(YeLa h0 buf owns mid pre eq_refl MidLive).
assert(KB:Ya pre(strlit "kb")buf).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact K]. }
destruct(YeLe pre last rv Post KB PreLive Tail)as(Fin&K2).
split;[exact(YeLa h0 buf owns last t Exit Fin)|].
intros b' len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a).
rewrite(K2 b' len a O Cell);change(memory mid a=memory s a);rewrite(K1 b' len a O Cell);reflexivity.
Qed.
Lemma live_lookup retshape args g e:YeLc(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrd true))).
Proof.
intros s t rv At K Live Run.
pose proof(path_mapped _ _ _ _ M Root)as Mst.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YJ _ _(proj1 Mst)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YwX _ mid val(YJ _ _(proj1 Mst)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
pose proof(YeLa h0 buf owns s pre Fr Live)as New.
destruct(Ye4r _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- split;[exact(YeLa h0 buf owns pre t(eq_trans Exit Hit)New)|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- assert(KB:Ya pre(strlit "kb")buf).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact K]. }
destruct(YeLf pre last rv Visit KB New Body)as(Fin&Kept).
split;[exact(YeLa h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.
End Live.
  End Qlr.
Module QayE.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import QN QT QJ QaN Qag Qc4.
Import ProtectedGlobal.
Import QaX QaT QgU QbX Qab Qau Qfq QeV Qa7 Qgq Qeg Qe3 QbJ QaP QhS Qms Qhi Qj0 Qh8 QaYA QbW Qbb QfC Qew QwM QasP Qao Qa6 Qf1 Qva Qke Qof QlW QqB QhC Q8U QtE Qa0a Q0y Qa0y Q0j QHP QaBZ QaEI Q0U QaEJ Qhl Qgv QXi Qha QdP QaR Qqm Q8m QaZt QiY QaY7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
  Definition YeLg(owns:word 64->N->Prop)buf ix(b:word 64)n:=Yu5 owns buf b n \/YV ix b n.
Example storage_index_global_closed:forallb(Qag.entry_ok(Yaf true)YhK)(functions guestAst)=true/\ keeps_key(Yaf true)YhK Yp1=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QayE.
Module QayF.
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
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import QN QT Qbb QfC QaP Qar QZh Qau Qa7 QJ Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8 QlW QaX.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qfq QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU Qe3 QaR Qqm QaZt QiY QaY7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YeLh {F}(s z:state 64 F)heap heap' ix:YaC s heap ix ->w2n heap<=w2n heap' ->memaddrs z=memaddrs s ->be z=be s -> (forall b n a,YV ix b n ->YA b n a ->memory z a=memory s a) ->YaC z heap' ix.
Proof.
intros(L&Wd&Wide&C)Grow Dom Be Same;split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(Yf3 s z heap heap' _ _ _(table_lanes ix)_ C Grow Wd eq_refl Dom Be Same).
Qed.
    End QayF.
Module QayG.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import Qar QN QT QJ QaN Qc4.
Import QU ProtectedGlobal.
Import QG QQ QaX Qad QaT QgU QbX Qab Qau Qfq QeV Qa7 QasH Qgq Qeg Qe3 QbJ QaP QhS Qms Qhi QdG Qj0 Qnm Qh8 Qjj QaYA QbW Qbb QfC QwM QasP Qao Qa6 Qf1 Qva Qke Qof QlW QqB QhC Q8U QtE Qa0a Q0y Qa0y Q0j QHP QaBZ QaEI Q0U QaEJ Qhl Qlr Qgv QCU QXi Qha QdP QaR Qqm Q8m QaZt QiY QaY7 QayE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Lemma ready_frame {F}(s t:state 64 F)hp ix:Yl t=Yl s ->YaC s hp ix ->YaC t hp ix.
Proof.
intros Fr(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Fr;reflexivity.
- change(be(Yl t)=be(Yl s));rewrite Fr;reflexivity.
- intros b n cell _ _;change(memory(Yl t)cell=memory(Yl s)cell);rewrite Fr;reflexivity.
Qed.
  Lemma YQK {F}(s:state 64 F)hp ix:YaC s hp ix ->forall b n,YV ix b n ->w2n(Yq ix)<=w2n b.
Proof.
intros(_&_&_&_&_&_&_&_&Shape)b n Seg.
assert(L:exists pos,YdT s(Yq ix)(array_keys(table_arrays_at ix))(array_nodes(table_arrays_at ix)) (array_order(table_arrays_at ix))pos(Yav ix)(Qau.table_stride ix)(Yc9(table_arrays_at ix))).
{ destruct Shape as[(L&_&_)|(pos&next& ((L&_) &_) &_)];[exists(n2w 0)|exists pos];exact L. }
destruct L as(pos& (TR&NR&OR) &K&KR&_).
unfold YV,YIS,Yth in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Section Fixed.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out:word 64)(r ix:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,YF8 bs r b n ->YU b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n Yy.
Hypothesis Width:Yav ix=60.
Hypothesis Sep:Yau(Yu5 owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en Yp1 getter ->Ye4s hp bs bo out r getter ->Ya getter(strlit "addr")addr ->FLOOKUP(globals getter)(Yaf true)=Some(ValWord(Yq ix)) ->YaC getter hp ix ->evaluate(Yp1,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->YeLZ h0 buf owns mid/\Ycd owns getter mid.
End Fixed.
  End QayG.
Module QayH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcx QasF QaNP QaNQ QnX Qas Qad Qae Qau Qa7 Qar QZ Qag QQ QN QT QbM Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeLi {F}(s:state 64 F)hp ws item:YbY s hp ws item ->eval s Ye4h=Some(ValWord(Yq item)).
Proof.
intros(Name& (Domain&WordAt) &_).
unfold Ye4h;cbn[eval extra.OPT_MMAP];rewrite Name.
change(mem_load One(ws+n2w 32)%w(memaddrs s)(memory s)(structs s)=Some(ValWord(Yq item))).
cbn[mem_load mem_load_f];destruct(classical_dec _)as[Read|Not];[exact(f_equal(fun x=>Some(Val x))WordAt)|contradiction].
Qed.
Theorem YeLj {F}(s t:state 64 F)hp fp sp ws item ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->sourceBase<=w2n ws ->YbY s hp ws item ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws item.
Proof.
intros M A O WsLow(Binding& (Domain&WordAt) &Size&Older&Ready)Run.
destruct(YcQj s t hp fp sp ret M A O Run)as(stop&Ptr&Grow&Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
assert(Frame:forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;apply(YcQi s t hp fp sp ret a M A O Run Fit).
intro Bad;rewrite Bad in Low;change(88<=24)in Low;lia. }
destruct decoder_keeps_ws as(C&Safe).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(Yap _ _ C(Yh guestFn_decode_witness_to_mpt,s)(proj1 M)Safe _ _ Run);exact Binding|].
split.
- split;[now rewrite Dom|unfold Yj in*;rewrite Frame;[exact WordAt| |]].
+rewrite Yo by(pose proof(w2n_lt(Yq item));lia).
unfold sourceBase in WsLow;lia.
+assert(Header:YV item(Yq item)88)by(left;auto).
pose proof(proj2(Ydn s hp item _ _ Ready Header))as Room.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf3 s t hp stop _ _ _(table_lanes item)_ Contents Grow Width eq_refl Dom Endian _).
intros b len a Region Cell.
pose proof(YhH s hp _ _ _ _ Contents Base Wide b len Region)as(Low&_&Fit).
unfold YA in Cell;apply Frame;lia.
Qed.
End QayH.
Module QayI.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcx QayH Qar6 QasF QasI Q6B Qaf Qab QN QT QJ QU Qau Qae Qcy.
Definition YeLk {F}(s:state 64 F)ws tab regions:=exists hp item,Yn s hp/\Yq item=tab/\ YbY s hp ws item/\Yau regions item.
Theorem YeLl {F}(suffix:state 64 F)regions:code suffix=Yi -> (forall cache,reached Ycs suffix YwA cache ->exists ws tab,YeLk cache ws tab regions/\ forall en,reached YwA cache(Yh guestFn_htab_set)en ->YeLk en ws tab regions) ->YFF suffix regions.
Proof.
intros Code Owned cache en tab Origin Read At T.
destruct(YdzF suffix en Code At)as(entry&Entry&Path).
pose proof(YJ _ _ Code _ _ Entry)as CodeEntry.
destruct(Owned entry Entry)as(ws&target&Current&AtSetter).
destruct(Ye4i entry en CodeEntry Path)as(ptr&key&value&Pointer&Arg&_).
destruct(Current)as(h&q&H&Address&Cache&Split).
pose proof(YeLi entry h ws q Cache)as ByRecord.
rewrite Address,Pointer in ByRecord;injection ByRecord as<-.
unfold Ya in T,Arg;rewrite T in Arg;injection Arg as<-.
destruct(AtSetter en Path)as(hp&item&Ptr&Name&Prev&Apart).
exists hp,item;split;[exact Ptr|split;[exact Name|split;[|exact Apart]]].
apply(YaQ en hp item).
exact(proj2(proj2(proj2(proj2 Prev)))).
Qed.
End QayI.
Module QayJ.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN Qbp QN QJ Qaf Qav Qbo Qab QeP.
Section Prefix.
Context(mark:prog 64->bool) (closed:funname->bool).
Definition YeLm(p:prog 64) :=match p with|Call None f _|Call(Some(_,None))f _=>closed f|Seq head tail=>excludes_site mark closed head&&excludes_site mark closed tail|_=>false end.
Fixpoint checked_marked_prefix p:=if mark p then YeLm p else match p with|Dec _ _ _ q=>checked_marked_prefix q|Seq head tail=>excludes_site mark closed head&&checked_marked_prefix tail|DecCall _ _ f _ q=>closed f&&checked_marked_prefix q|_=>false end.
Hypothesis Table:forallb(YaG mark closed)(functions guestAst)=true.
Local Lemma YeLn {F} p(s:state 64 F)q u:code s=Yi ->excludes_site mark closed p=true ->reached p s q u ->mark q=true ->False.
Proof. intros C E At Mark;pose proof(YaS _ _ Table _ _ _ _ C E At);congruence. Qed.
Local Lemma YeLo {F} p(s:state 64 F)q u:code s=Yi ->YeLm p=true ->reached p s q u ->mark q=true ->caller_path mark q u p s.
Proof.
intros C E At Mark;destruct(Ya4 _ _ _ _ At)as[(-> & ->)|(v&st&Step&Rest)];[now constructor|].
exfalso;destruct Step;cbn[YeLm]in E;try discriminate E.
- apply Bool.andb_true_iff in E as[Head _].
exact(YeLn _ _ _ _ C Head Rest Mark).
- apply Bool.andb_true_iff in E as[_ Tail].
eapply YeLn;[|exact Tail|exact Rest|exact Mark].
rewrite(evaluate_code_invariant _ _ _ _ H);exact C.
- assert(Allowed:closed f=true).
{ destruct kind as[[dst hh]|];[destruct hh|];try discriminate E;exact E. }
exact(YeLn body(set_locals ls(dec_clock s))_ _ C(YeL _ _ Table _ _ _ _ _ _ C H Allowed)Rest Mark).
Qed.
Theorem YeLp {F} p(s:state 64 F)q u:checked_marked_prefix p=true ->code s=Yi ->reached p s q u ->mark q=true ->caller_path mark q u p s.
Proof.
revert s;induction p;intros start Check Code At Mark;cbn[checked_marked_prefix]in Check;destruct(mark _)eqn:Here in Check;try solve[exact(YeLo _ _ _ _ Code Check At Mark)];try discriminate Check.
all:destruct(Ya4 _ _ _ _ At)as[(Eq&Id)|(v&st&Edge&Rest)]; [rewrite<-Eq in Mark;congruence|].
- inversion Edge;subst.
eapply after_dec;[exact Here|eassumption|reflexivity|exact(IHp(set_var m val start)Check Code Rest Mark)].
- apply Bool.andb_true_iff in Check as[Head Tail].
inversion Edge;subst.
+exfalso;eapply YeLn;eassumption.
+eapply after_seq;try eassumption.
apply IHp2;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)= (None,_)|-_=>rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code end.
- apply Bool.andb_true_iff in Check as[Allowed Tail].
inversion Edge;subst.
+exfalso;eapply YeLn;[| |exact Rest|exact Mark];[exact Code|].
eapply YeL;[exact Table|exact Code|eassumption|exact Allowed].
+eapply after_bind;try eassumption;try reflexivity.
apply IHp;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)=(Some(panSem.Return _),?fin)|-_=>change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code end.
Qed.
End Prefix.
Section Frame.
Context {F:Type}(mark:prog 64->bool)(allow:funname->bool) (root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Calls:Yx5 root start P allow.
Theorem YeLq target u p s:caller_path mark target u p s ->checked_frame_control(fun _=>false)allow(before_mark mark p)=true ->reached root start p s ->P(Yl s) ->P(Yl u).
Proof.
intros Path;induction Path as[On|k sh e q st v Off E Val Path IH|a q st mid Off Run Path IH|k sh f args q st body ls rt v mid Off Entry Run Val Ret Path IH].
- intros _ _ Initial;exact Initial.
- cbn[before_mark];rewrite Off;intros Check At Initial.
apply IH;[exact Check|eapply reached_child;[exact At|apply dec_run;assumption]|exact Initial].
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Head Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|apply seq_right_run;exact Run]|].
exact(YNe root start P Code(fun _=>false)allow Calls ltac:(intros;discriminate)a Head st mid None(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Run Logic.I Initial).
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Allowed Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|eapply continuation_run;eassumption]|].
assert(Entered:reached root start body(set_locals ls(dec_clock st))).
{ eapply reached_child;[exact At|eapply bound_run;exact Entry]. }
destruct Entry as(vs&_&Lookup&_);rewrite(YJ _ _ Code _ _ At)in Lookup.
exact(Calls f vs body ls rt Allowed Lookup _ _ v Entered Run Initial).
Qed.
End Frame.
End QayJ.
Module QayK.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qar6 QasF QayJ Qbp QaN QavF Qav QcB Qjs Qaq Qab QeP Qaf Qbo QJ QN QT QaV.
Definition YeLr f:= (bool_decide(f=strlit "htab_get") ||bool_decide(f=strlit "decode_witness_to_mpt"))%bool.
Local Definition YeLs:=match Ye4g with DecCall _ _ _ _(Seq _(DecCall _ _ _ _ tail))=>tail|_=>Skip end.
Local Definition YeLt:=match YeLs with Seq head _=>head|_=>Skip end.
Local Definition YeLu:=match YeLs with Seq _ tail=>tail|_=>Skip end.
Local Definition YeLv(p:prog 64):=match p with|Seq(Call _ f[Var Local tab;Var Local key;_])(panLang.Return(Var Local arg))=>bool_decide(f=strlit "htab_set" /\tab=strlit "t" /\key=strlit "root" /\arg=strlit "node") |_=>false end.
Local Example cache_publication_sites:YeI YeLv YwA=[YeLs;YeLs].
Proof. vm_compute;reflexivity. Qed.
Local Example cache_publication_prefix_checked:forallb(YaG YeLv Ye4d)(functions guestAst)=true/\ checked_marked_prefix YeLv Ye4d YwA=true/\ excludes_before_gate YeLv Ye4e Ye4d YwA=true/\ checked_frame_control(fun _=>false)YeLr(before_mark YeLv YwA)=true/\ checked_marked_prefix Ye4e Ye4d YeLt=true/\ excludes_site Ye4e Ye4d YeLu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeLw {F}(cache en:state 64 F)P:code cache=Yi ->Yx5 YwA cache P YeLr ->P(Yl cache) ->reached YwA cache(Yh guestFn_htab_set)en ->P(Yl en).
Proof.
intros Code Calls Initial At.
destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygd YGd(fun _=>false)YJj Decl Parents YwA cache en(Yh guestFn_htab_set)Code eq_refl eq_refl At eq_refl)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate|].
assert(Write:Ye4e site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];exact Name. }
destruct cache_publication_prefix_checked as(Closed&PathCheck&Gate&CutCheck&CallCheck&RetCheck).
destruct(YeCn YeLv Ye4e Ye4d(proj1 cache_operands_checked)YwA cache site caller Code Gate Site Write)as(p&gate&Marker&Visit&Local).
pose proof(YeLp YeLv Ye4d Closed YwA cache p gate PathCheck Code Visit Marker)as Path.
pose proof(YeLq YeLv YeLr YwA cache P Code Calls _ _ _ _ Path CutCheck(reached_root _ _)Initial)as Kept.
pose proof(Yc3 YeLv YwA cache gate p Code Visit Marker)as Known.
rewrite cache_publication_sites in Known.
assert(Target:p=YeLs)by(destruct Known as[<-|[<-|[]]];reflexivity).
subst p.
change(reached(Seq YeLt YeLu)gate site caller)in Local.
destruct(Ya4 _ _ _ _ Local)as[(Eq&Id)|(q&st&Step&Rest)];[rewrite<-Eq in Write;discriminate Write|].
pose proof(YJ _ _ Code _ _ Visit)as GateCode.
inversion Step;subst.
- lazymatch type of Rest with reached _ ?st _ _=>pose proof(YeLp Ye4e Ye4d(proj1 cache_operands_checked)YeLt st site caller CallCheck GateCode Rest Write)as Stop end.
unfold YeLt,YeLs,Ye4g,YwA in Stop.
cbn[Yh guestFn_ws_storage_trie body]in Stop.
inversion Stop;subst;exact Kept.
- lazymatch goal with Run:evaluate(YeLt,_)=(None,?st)|-_=>pose proof(YaS _ _(proj1 cache_operands_checked)_ st _ _(eq_trans(evaluate_code_invariant _ _ _ _ Run)GateCode)RetCheck Rest)as No end.
congruence.
Qed.
End QayK.
Module QayL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcx Qau QbM QdZ Qar Qct Qag QasF Qae Qad QU Qaa QZ QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeLx ws(owns:word 64->N->Prop)b len:= (b=ws/\len=40) \/owns b len.
Example cache_setter_retains_ws:forallb(Qag.entry_ok(strlit "ws")Ye4d)(functions guestAst)=true/\ keeps_key(strlit "ws")Ye4d(Yh guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeLy {F}(s t:state 64 F)hp ws item owns key value ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->YbY s hp ws item ->Yau owns item -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yca 32(YeLx ws owns)key ->Ya s(strlit "t")(Yq item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop arrays,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws(YdN item arrays) /\Yau owns(YdN item arrays) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low(Ws& (Domain&Pointer) &Width&Older&Ready)Away Bounds(Fit&Cover)T K V Run.
set(regions:=YeLx ws owns).
assert(Header:YV item(Yq item)88)by(left;auto).
pose proof(proj2(Ydn s hp item _ _ Ready Header))as Room.
assert(Apart:Yau regions item).
{ intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Ydn s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
assert(Group:Yd1 s hp regions[item]).
{ split;[intros r[<-|[]];exact(conj Ready Apart)|intros p q[<-|[]] [<-|[]];congruence]. }
assert(Query:forall a,YcJ key(Yav item)a ->exists b len,YnK regions[]b len/\YA b len a).
{ intros a Kind;rewrite Width in Kind;destruct(Cover a Kind)as(b&len&R&Cell).
exists b,len;exact(conj(or_introl R)Cell). }
destruct(YcTm s t hp regions item[]key value ret Group(fun _ In=>ltac:(contradiction))RegionBounds Query ltac:(now rewrite Width)H A Limit M T K V Run)as(stop&arrays&Ptr&Align&Span&Final&Keep).
destruct(proj1 Final(YdN item arrays)(or_introl eq_refl))as(New&SeparatedRanges).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&_).
exists stop,arrays;split;[exact Ptr|split;[exact Align|split;[exact Span|]]].
split.
- split.
+rewrite(Yap _ _(proj1 cache_setter_retains_ws) (Yh guestFn_htab_set,s) (proj1 M)(proj2 cache_setter_retains_ws)_ _ Run);exact Ws.
+split;[split;[now rewrite Dom|]|exact(conj Width(conj Older New))].
unfold Yj in*;rewrite(Keep ws 40 _(or_introl(or_introl(conj eq_refl eq_refl)))).
*exact Pointer.
*unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b len c n O St;exact(SeparatedRanges b len c n(or_intror O)St)|].
intros b len a O Cell;exact(Keep b len a(or_introl(or_intror O))Cell).
Qed.
End QayL.
Module QayM.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QayI QayK QayH Qar6 Qau Qeg Q6B QeP QQ QN QJ Qac Qae Qas Qab QT QwM Qaf QY QasI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcj Qai QaW QG.
Theorem YeLz {F}(cache:state 64 F)ws tab regions:mapped cache ->sourceBase<=w2n ws -> (forall en,reached YwA cache(Yh guestFn_decode_witness_to_mpt)en ->Y7 en) ->Yx5 YwA cache(fun s=>YeLk s ws tab regions)YeLr.
Proof.
intros M Low Arenas f vs p ls rt Call Lookup en fin rv At Run Keep.
unfold YeLr in Call;apply Bool.orb_true_iff in Call as[Eq|Eq];apply bool_decide_spec in Eq;subst f.
- lookup_merge_table_body Lookup(Yh guestFn_htab_get).
rewrite(YwX en fin rv(YJ _ _(proj1 M)_ _ At)Run);exact Keep.
- lookup_merge_table_body Lookup(Yh guestFn_decode_witness_to_mpt).
destruct Keep as(hp&item&H&Address&Own&Apart).
destruct(Arenas _ At)as(h&fp&sp&P&O).
change(Yn en hp)in H;unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(YeLj en fin h fp sp ws item rv(path_mapped _ _ _ _ M At)P O Low Own Run)as(stop&Ptr&Grow&Cache).
exists stop,item;exact(conj Ptr(conj Address(conj Cache Apart))).
Qed.
Theorem YeM0 {F}(start suffix:state 64 F)regions lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ycs suffix ->lower<=clock(snd(evaluate(Ycs,suffix))) ->mapped suffix -> (forall cache,reached Ycs suffix YwA cache ->exists ws tab,sourceBase<=w2n ws/\YeLk cache ws tab regions) ->YFF suffix regions.
Proof.
intros Map Base U P Seen Time M Layout;apply(YeLl suffix regions(proj1 M)).
intros cache At;destruct(Layout cache At)as(ws&tab&Low&Ready).
pose proof(path_mapped _ _ _ _ M At)as Mc.
exists ws,tab;split;[exact Ready|].
intros en Path;apply(YeLw cache en(fun s=>YeLk s ws tab regions)(proj1 Mc));[|exact Ready|exact Path].
apply(YeLz cache ws tab regions Mc Low).
intros u Site;pose proof(reached_trans _ _ _ _ _ _ At Site)as Inner.
apply(Yma start u(Yh guestFn_decode_witness_to_mpt)lower Map Base U P eq_refl(reached_trans _ _ _ _ _ _ Seen Inner)).
pose proof(YaP _ _ _ _ Inner)as Bound;pose proof(evaluate_clock(Yh guestFn_decode_witness_to_mpt)u)as ClockBound.
destruct(evaluate(Yh guestFn_decode_witness_to_mpt,u))as[res fin]eqn:R;specialize(ClockBound res fin eq_refl);exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ Bound ClockBound)).
Qed.
End QayM.
Module QayN.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qar Qaa QN QT QJ QaN Qc4.
Import QU ProtectedGlobal.
Import QG QQ QaX Qad QaT QZ QgU QbX Qab Qau Qfq QeV Qa7 QasH Qgq Qeg Qe3 QbJ QaP QhS Qms Qhi Qj0 Qh8 QaYA QbW Qbb QfC QwM QasP Qao Qa6 Qf1 Qva Qke Qof QlW QqB QhC Q8U QtE Qa0a Q0y Qa0y Q0j QHP QaBZ QaEI Q0U QaEJ Qhl Qlr Qgv QXi Qha QdP QaR Qqm Q8m QaZt QiY QaY7 QayE QayG Qcx Qsu QO2 QPC Q8C Qcw QaoF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Lemma cache_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFb;eassumption]]. Qed.
  Definition YY9(ws:word 64)item(b:word 64)n:=(b=ws/\n=40) \/YV item b n.
Lemma YeM1 {F}(s t:state 64 F)hp stop ws item:YbY s hp ws item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall b n a,YY9 ws item b n ->YA b n a ->memory t a=memory s a) ->YbY t stop ws item.
Proof.
intros(Ws& (D&W) &Size&Older& (L&Wd&Wide&C))Grow Dom Be G Keep.
split;[rewrite G;exact Ws|split;[split|split;[exact Size|split;[exact Older|]]]].
- rewrite Dom;exact D.
- unfold Yj in*;rewrite(Keep ws 40);[exact W|left;split;reflexivity|].
unfold YA;rewrite Yo by(pose proof(w2n_lt(Yq item));lia);lia.
- split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(Yf3 s t hp stop _ _ _(table_lanes item)_ C Grow Wd eq_refl Dom Be(fun b n a Seg Cell=>Keep b n a(or_intror Seg)Cell)).
Qed.
Lemma Yxv {F}(s t:state 64 F)hp ws item:Yl t=Yl s ->YbY s hp ws item ->YbY t hp ws item.
Proof.
intros Fr Cache;apply(YeM1 s t hp hp ws item Cache(N.le_refl _)).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Fr;reflexivity.
- change(be(Yl t)=be(Yl s));rewrite Fr;reflexivity.
- change(FLOOKUP(globals(Yl t))(strlit "ws")=FLOOKUP(globals(Yl s))(strlit "ws"));rewrite Fr;reflexivity.
- intros b n a _ _;change(memory(Yl t)a=memory(Yl s)a);rewrite Fr;reflexivity.
Qed.
  Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,YF8 bs r b n ->YU b n buf 64.
Hypothesis CacheBuf:forall b n,YY9 ws item b n ->YU b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n Yy.
Hypothesis Width:Yav ix=60.
Hypothesis Sep:Yau(Yu5 owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en Yp1 getter ->Ye4s hp bs bo out r getter ->Ya getter(strlit "addr")addr ->FLOOKUP(globals getter)(Yaf true)=Some(ValWord(Yq ix)) ->YaC getter hp ix ->YbY getter hp ws item ->evaluate(Yp1,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->YeLZ h0 buf owns mid/\Ycd owns getter mid.
End Cached.
  End QayN.
Module QayO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QiW QfA QcA QaDr QaX QaDs QanN QaDt QrI Qab QN QT Qaf QJ QG.
Definition YeM2:=match Yh0 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YeM3:=match YeM2 with Seq p _=>p|_=>Skip end.
Definition YeM4:=match YeM3 with If _ p _=>p|_=>Skip end.
Definition YeM5:=match YeM2 with Seq _ q=>q|_=>Skip end.
Definition YeM6:exp 64:=Cmp NotEqual(RField 0(Var Local(strlit "e"))) (Const(n2w 0)).
Definition YeM7:list(exp 64) := [Var Local(strlit "inner");Var Local(strlit "j")].
Definition YeM8(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_storage")|_=>false end.
Definition YeM9:= [binding_tail;seq_first;conditional_yes].
Example storage_item_index_checked:unique_route YeM9 YeM8 Yh0 YeM4/\ scope_route YeM9 YeM8 Ybp.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeMA:Yh0=DecCall(strlit "e")(Comb[One;One;One])(strlit "htab_item")YeM7 YeM2.
Proof. reflexivity. Qed.
Lemma YeMB:YeM2=Seq YeM3 YeM5.
Proof. reflexivity. Qed.
Lemma YeMC:YeM3=If YeM6 YeM4 Skip.
Proof. reflexivity. Qed.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Local Opaque Yi guestAst.
Theorem YeMD {F} scope(initial b caller:state 64 F):scope_route YeM9 YeM8 scope ->code initial=Yi ->reached QG.entry_call initial scope b ->reached scope b YeM4 caller ->exists x en finish slot value,reached scope b Yh0 x/\ (exists ls rt,QJ.entry_call x(strlit "htab_item")YeM7 item_body ls rt/\ en=set_locals ls(dec_clock x)) /\ evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);slot;value])),finish) /\ eval caller(RField 1(Var Local(strlit "e")))=Some slot/\ eval caller(RField 2(Var Local(strlit "e")))=Some value/\ Yl caller=Yl x/\ (forall k,k<>strlit "e" ->FLOOKUP(locals caller)k=FLOOKUP(locals x)k).
Proof.
intros Scope Code Root Site.
pose proof(YJ _ _ Code _ _ Root)as C.
pose proof(proj1 storage_item_index_checked)as Route.
destruct(YbkX _ _ _ _ _ _ _ _ Route Scope Code Root Site)as(x&At&p1&y1&A1&B1&p2&y2&A2&B2&p3&y3&A3&B3&Id&End).
change(Some YeM2=Some p1)in A1;injection A1 as<-.
change(Some YeM3=Some p2)in A2;injection A2 as<-.
change(Some YeM4=Some p3)in A3;injection A3 as<-;subst y3.
rewrite YeMC in B3;inversion B3;subst.
rewrite YeMB in B2;inversion B2;subst.
rewrite YeMA in B1;inversion B1;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ At),item_decl in Look;destruct(_&&_)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Call;destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ At),item_decl in Look;destruct(_&&_)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look]end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>pose proof Exec as Evaluated end.
assert(Cx:code(set_locals ls(dec_clock x))=Yi)by exact(YJ _ _ C _ _ At).
pose proof(YF5 item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(Ydpd _ _ _ Evaluated)as[Empty|(slot&value&Nonempty)].
+lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ YeM6=Some(ValWord ?w) |- _=>cbn[YeM6 eval set_var set_locals locals empty_item]in Test;rewrite FLOOKUP_UPDATE in Test;change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as<- end.
lazymatch goal with Branch:(if _ then YeM4 else Skip)=YeM4|- _=>change(Skip=YeM4)in Branch;vm_compute in Branch;discriminate Branch end.
+lazymatch type of Nonempty with ?result=_=>subst result end.
exists x,(set_locals ls(dec_clock x)),u,slot,value.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
*cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*split;[exact Frame|].
intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
Qed.
End QayO.
Module QayP.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QayO QfA Qc7 QdR QaV QcB Qav Qaq Qab QbJ QU QG QN QT Qaf QJ QY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Definition YeME(p:prog 64):=match p with|Dec k _ _(Seq _(Seq _(Seq _(DecCall _ _ f(Var Global tab::_)_))))=>bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_stor") |_=>false end.
Example storage_index_caller_checked:YAK YeME Ymm(YbRn(strlit "idx_start_storage")) /\ excludes_site(Yij YeME Ymm)(fun _=>true)YbH=true/\ YeME YbH=false/\YeME index_body=true/\ YUw(strlit "idx_start_storage")=[YeM4] /\ FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(index_body,Comb[One;One;One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YeMF {F}(initial s en:state 64 F):code initial=Yi ->reached QG.entry_call initial YbH s ->reached YbH s index_body en ->exists caller addr key,reached YbH s YeM4 caller/\ eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\ eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord key) /\ Ya en(strlit "addr")addr/\Ya en(strlit "key")key/\Yl en=Yl caller.
Proof.
intros Code Root At.
destruct storage_index_caller_checked as((Decl&Parents) &Allowed&Off&Mark&Only&Fn).
pose proof(YJ _ _ Code _ _ Root)as C.
destruct(Ygd _ _ _ Decl Parents YbH s en index_body C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ Code(reached_trans _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YUw(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfC a(eq_sym H))as[addr ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfC k(eq_sym H))as[key ->]end.
exists caller,addr,key;exact(conj Site(conj Addr(conj Key(conj eq_refl(conj eq_refl eq_refl))))).
Qed.
End QayP.
Module Q56.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QfA QiW QcA QaDr QaX QaDs QanN QaDt QrI Qab QN QT Qaf QJ QG.
Definition YeMG:=match YC8 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YeMH:=match YeMG with Seq p _=>p|_=>Skip end.
Definition YeMI:=match YeMH with If _ p _=>p|_=>Skip end.
Definition YeMJ:=match YeMG with Seq _ q=>q|_=>Skip end.
Definition YeMK:exp 64:=Cmp NotEqual(RField 0(Var Local(strlit "s2"))) (Const(n2w 0)).
Definition YeML:list(exp 64) := [Var Local(strlit "outer");Var Local(strlit "i")].
Definition YeMM(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "icap")|_=>false end.
Definition YeMN:= [binding_tail;seq_first;conditional_yes;declaration_tail].
Example storage_outer_inner_checked:unique_route YeMN YeMM YC8 Ygz/\ scope_route YeMN YeMM Ybp.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_outer_scan_scope:scope_route YeMN YeMM YbH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeMO:YC8=DecCall(strlit "s2")(Comb[One;One;One])(strlit "htab_item")YeML YeMG.
Proof. reflexivity. Qed.
Lemma YeMP:YeMG=Seq YeMH YeMJ.
Proof. reflexivity. Qed.
Lemma YeMQ:YeMH=If YeMK YeMI Skip.
Proof. reflexivity. Qed.
Lemma YeMR:YeMI=Dec(strlit "inner")One(RField 2(Var Local(strlit "s2")))Ygz.
Proof. reflexivity. Qed.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Local Opaque Yi guestAst.
Theorem YeMS {F} scope(initial b scan:state 64 F):scope_route YeMN YeMM scope ->code initial=Yi ->reached QG.entry_call initial scope b ->reached scope b Ygz scan ->exists x en finish addr inner,reached scope b YC8 x/\ (exists ls rt,QJ.entry_call x(strlit "htab_item")YeML item_body ls rt/\ en=set_locals ls(dec_clock x)) /\ evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;inner])),finish) /\ eval scan(RField 1(Var Local(strlit "s2")))=Some addr/\ FLOOKUP(locals scan)(strlit "inner")=Some inner/\ Yl scan=Yl x.
Proof.
intros Scope Code Root Site.
pose proof(YJ _ _ Code _ _ Root)as C.
pose proof(proj1 storage_outer_inner_checked)as Route.
destruct(YbkX _ _ _ _ _ _ _ _ Route Scope Code Root Site)as(x&At&p1&y1&A1&B1&p2&y2&A2&B2&p3&y3&A3&B3&p4&y4&A4&B4&Id&End).
change(Some YeMG=Some p1)in A1;injection A1 as<-.
change(Some YeMH=Some p2)in A2;injection A2 as<-.
change(Some YeMI=Some p3)in A3;injection A3 as<-.
change(Some Ygz=Some p4)in A4;injection A4 as<-;subst y4.
rewrite YeMR in B4;inversion B4;subst.
rewrite YeMQ in B3;inversion B3;subst.
rewrite YeMP in B2;inversion B2;subst.
rewrite YeMO in B1;inversion B1;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ At),item_decl in Look;destruct(_&&_)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Call;destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ At),item_decl in Look;destruct(_&&_)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look]end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>pose proof Exec as Evaluated end.
assert(Cx:code(set_locals ls(dec_clock x))=Yi)by exact(YJ _ _ C _ _ At).
pose proof(YF5 item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(Ydpd _ _ _ Evaluated)as[Empty|(addr&inner&Nonempty)].
+lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ YeMK=Some(ValWord ?w) |- _=>cbn[YeMK eval set_var set_locals locals empty_item]in Test;rewrite FLOOKUP_UPDATE in Test;change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as<- end.
lazymatch goal with Branch:(if _ then YeMI else Skip)=YeMI|- _=>change(Skip=YeMI)in Branch;rewrite YeMR in Branch;discriminate Branch end.
+lazymatch type of Nonempty with ?result=_=>subst result end.
match goal with Field:eval _(RField 2(Var Local(strlit "s2")))=Some ?v|- _=>cbn[eval set_var set_locals locals]in Field;rewrite FLOOKUP_UPDATE in Field;injection Field as<- end.
exists x,(set_locals ls(dec_clock x)),u,addr,inner.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
*cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
*cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*exact Frame.
Qed.
End Q56.
Module QayQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QayO Q56 QfA QiW QUH QHO QavF QaV Qav QG QN QT QJ.
Definition YeMT(p:prog 64):=match p with|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_item" /\k=strlit "inner") |_=>false end.
Example storage_inner_bindings_checked:forallb(YaG YeMT YSd)(functions guestAst)=true/\ forallb(YaG YeM8 YSd)(functions guestAst)=true/\ excludes_before_gate YeMM YeMT YSd YbH=true/\ excludes_before_gate YeMM YeM8 YSd YbH=true/\ local_path_check(strlit "inner")YSd Ygz=true/\ local_path_check(strlit "s2")YSd Ygz=true/\ YeI YeMM QG.entry_call=[Ygz] /\ YeMT Yh0=true/\YeM8 YeM4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeMU {F}(initial s:state 64 F)p:code initial=Yi ->reached QG.entry_call initial p s ->YeMM p=true ->p=Ygz.
Proof.
intros Code At Mark.
pose proof(Yc3 YeMM QG.entry_call initial s p Code At Mark)as Member.
destruct storage_inner_bindings_checked as(_&_&_&_&_&_&Sites&_).
rewrite Sites in Member;destruct Member as[<-|[]];reflexivity.
Qed.
End QayQ.
Module QayR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q56 QfA QZ4 QL7 QaK QUH QHO Qav Qbo QU QN QT QJ.
Definition YeMV(p:prog 64):=match p with|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_item" /\k=strlit "outer") |_=>false end.
Example storage_outer_binding_checked:forallb(YaG YeMV YSd)(functions guestAst)=true/\ local_path_check(strlit "outer")YSd Yte=true/\ YeMV YC8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeMW {F}(s x:state 64 F)tx tab:code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yao s tx 32 tab ->reached YbH s YC8 x ->Ya x(strlit "outer")tab.
Proof.
intros Code Ts Slot At.
rewrite storage_tail_shape in At.
destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(p&u&Edge&Rest)].
- assert(Ne:Dec(strlit "outer")One Ye5e Yte<>YC8)by(rewrite YeMO;discriminate).
congruence.
- inversion Edge;subst.
match goal with Read:eval s Ye5e=Some ?v|- _=>change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(Ye3r s "ts" tx 32 tab Ts Slot)in Read;injection Read as<- end.
destruct storage_outer_binding_checked as(Closed&Path&Mark).
unfold Ya.
rewrite(YbkJ _ _ _ _(set_var(strlit "outer")(ValWord tab)s)Closed Code Path _ _ Rest Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QayR.
Module QayS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QaDt QaK QeL Qib Qr7 QeU Qbc QU Qa1 QT Qau Qa7.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeMX:exp 64:=Op Add[YeX 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)].
Lemma YeMY {F}(s t:state 64 F)tab ord index leaf nodes ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yao s tab 48 ord ->memory s(YfO ord index)=Word leaf ->Yao s tab 40 nodes ->evaluate(Ybke,s)=(Some(panSem.Return ret),t) ->exists key,ret=panSem.RStruct[ValWord(n2w 1);key;Val(memory s(YbZ nodes leaf(n2w 8)))].
Proof.
intros T I O Cell(Domain&Ptr)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl&u&Read&First& ->).
change(eval s(panLang.Load One Ybkf)=Some vl)in Read.
pose proof(Ybkg _ _ _ _ _ T I O Cell vl Read)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ First)as(stride&u2&_&Second& ->).
set(b:=set_var(strlit "stride")stride a)in*.
destruct(returned_decl _ _ _ _ _ _ _ Second)as(key&u3&_&Third& ->).
set(c:=set_var(strlit "keyp")key b)in*.
destruct(returned_decl _ _ _ _ _ _ _ Third)as(v&u4&ReadValue&Return& ->).
assert(Tc:Ya c(strlit "t")tab)by(apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact T]]]).
assert(Lc:Ya c(strlit "leaf")leaf)by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(Address:eval c YeMX=Some(ValWord(YbZ nodes leaf(n2w 8)))).
{ unfold YeMX;cbn[eval extra.OPT_MMAP].
rewrite(Ydv c tab 40 nodes Tc Domain Ptr),Lc.
unfold YbZ.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=Some(ValWord(nodes+(leaf*n2w 32+n2w 8))%w)).
now rewrite(proj1 WORD_ADD_0). }
change(eval c(panLang.Load One YeMX)=Some v)in ReadValue.
cbn[eval]in ReadValue;rewrite Address in ReadValue.
change(mem_load One(YbZ nodes leaf(n2w 8))(memaddrs s)(memory s)(structs s)=Some v)in ReadValue.
cbn[mem_load mem_load_f]in ReadValue.
destruct(classical_dec _)in ReadValue;[injection ReadValue as<-|discriminate ReadValue].
rewrite evaluate_eqn in Return;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Return.
unfold c in Return;cbn[set_var set_locals locals]in Return;rewrite !FLOOKUP_UPDATE in Return.
cbn in Return;destruct(_<=?_)in Return;[injection Return as<- _|discriminate Return].
exists key;reflexivity.
Qed.
Theorem YeMZ {F}(s t:state 64 F)tab count keys stride ord index leaf nodes ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yao s tab 24 count ->Yao s tab 32 keys ->Yao s tab 8 stride ->Yao s tab 48 ord ->memory s(YfO ord index)=Word leaf ->Yao s tab 40 nodes ->evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/ (w2n index<w2n count/\ret=panSem.RStruct[ValWord(n2w 1);ValWord(keys+leaf*stride)%w;Val(memory s(YbZ nodes leaf(n2w 8)))]).
Proof.
intros T I Count Keys Stride Order Cell Nodes Run.
destruct(Ybkk _ _ _ _ _ _ T I Count Run)as[Empty|(Index&Tail)];[now left|right].
destruct(Ybkh _ _ _ _ _ _ _ _ _ T I Keys Stride Order Cell Tail)as(value&Key).
destruct(YeMY _ _ _ _ _ _ _ _ T I Order Cell Nodes Tail)as(key&Value).
split;[exact Index|rewrite Key in Value;injection Value as<- ->;exact Key].
Qed.
End QayS.
Module QayT.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfA Qa7 Qau QaDs Qab QbJ QU QG QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YeMa {F}(x:state 64 F)table_name index_name ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_item") [Var Local table_name;Var Local index_name](Yh guestFn_htab_item)ls rt ->exists tab i,Ya x table_name tab/\ FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code(vals&Args&Look&Clock);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)table_name)as[a|]eqn:Base in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)index_name)as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite Code,item_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as<- <-;apply Bool.andb_true_iff in Shape as(_&Scan);apply bool_decide_spec in Scan.
inversion Scan;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfC a(eq_sym H))as[tab ->]end.
match goal with H:snd(_,One)=shape_of v|- _=>destruct(YfC v(eq_sym H))as(i& ->)end.
exists tab,i;split;[exact Base|split;reflexivity].
Qed.
Lemma YeMb {F}(x:state 64 F)table_name index_name ls rt tab:code x=Yi ->Ya x table_name tab ->QJ.entry_call x(strlit "htab_item") [Var Local table_name;Var Local index_name](Yh guestFn_htab_item)ls rt ->exists i,FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code Tab Call.
destruct(YeMa x table_name index_name ls rt Code Call)as(ptr&i&Ptr&Arg&Ord).
unfold Ya in Tab,Ptr;rewrite Tab in Ptr;injection Ptr as<-.
exists i;exact(conj Arg Ord).
Qed.
End QayT.
Module QayU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfA Qau Qa7 QaK QeL QeU Qab QT QJ.
Open Scope N_scope.
Definition YeMc {F}(s:state 64 F)outer ptr:Prop:=let r:=table_arrays_at outer in exists count index leaf,Yao s(Yq outer)24 count/\w2n index<w2n count/\ memory s(YfO(array_order r)index)=Word leaf/\ memory s(YbZ(array_nodes r)leaf(n2w 8))=Word ptr.
End QayU.
Module QayV.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QayO QfA Qc7 QdR QaV QcB Qav Qaq Qab QbJ QU QG QN QT Qaf QJ QY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import QayP QayO QasX QaDr QaX QiW.
Definition add_site:prog 64:=match YeM4 with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ a _)))=>a|_=>Skip end.
Definition YxU:=Yh guestFn_add_storage_write.
Example add_site_checked:YAK Ye5A Ymm(YbRn(strlit "add_storage_write")) /\ excludes_site(Yij Ye5A Ymm)(fun _=>true)YbH=true/\ Ye5A YbH=false/\Ye5A YxU=true/\ YUw(strlit "add_storage_write")=[add_site] /\ FLOOKUP Yi(strlit "add_storage_write")=Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One);(strlit "new_value",Comb[One;One;One;One])],(YxU,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YeMd {F} scope(initial s en:state 64 F):excludes_site(Yij Ye5A Ymm)(fun _=>true)scope=true ->Ye5A scope=false ->code initial=Yi ->reached QG.entry_call initial scope s ->reached scope s YxU en ->exists caller addr slot idx nv,reached scope s add_site caller/\ eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\ eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\ Ya en(strlit "addr")addr/\Ya en(strlit "slot")slot/\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\ FLOOKUP(locals en)(strlit "new_value")=Some nv/\shape_of nv=Comb[One;One;One;One] /\Yl en=Yl caller.
Proof.
intros Allowed Off Code Root At.
destruct add_site_checked as((Decl&Parents) &_&_&Mark&Only&Fn).
pose proof(YJ _ _ Code _ _ Root)as C.
destruct(Ygd _ _ _ Decl Parents scope s en YxU C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ Code(reached_trans _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YUw(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd(strlit "addr",One)=shape_of a|- _=>destruct(YfC a(eq_sym H))as[addr ->]end.
match goal with H:snd(strlit "slot",One)=shape_of k|- _=>destruct(YfC k(eq_sym H))as[slot ->]end.
match goal with H:snd(strlit "idx",One)=shape_of ix|- _=>destruct(YfC ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx,pv;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|reflexivity]]]]].
match goal with H:snd(strlit "new_value",_)=shape_of pv|- _=>exact(eq_sym H)end.
Qed.
Theorem YeMe {F}(initial s en:state 64 F):code initial=Yi ->reached QG.entry_call initial YbH s ->reached YbH s YxU en ->exists caller addr slot idx nv,reached YbH s add_site caller/\ eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\ eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\ Ya en(strlit "addr")addr/\Ya en(strlit "slot")slot/\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\ FLOOKUP(locals en)(strlit "new_value")=Some nv/\shape_of nv=Comb[One;One;One;One] /\Yl en=Yl caller.
Proof. exact(YeMd YbH initial s en(proj1(proj2 add_site_checked)) (proj1(proj2(proj2 add_site_checked)))). Qed.
Definition add_mark(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "add_storage_write")|_=>false end.
Definition YeMf:=[binding_tail;seq_first;conditional_yes;binding_tail;declaration_tail;binding_tail;conditional_yes].
Example add_route_checked:unique_route YeMf add_mark Yh0 add_site/\scope_route YeMf add_mark YbH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeMg {F}(s u:state 64 F)k sh f args q b key:child_run(DecCall k sh f args q)s b u ->key<>k ->(forall bd ls rt,QJ.entry_call s f args bd ls rt ->b=bd ->False) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
intros Run Nk NotBody;inversion Run;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>exact(NotBody _ _ _ E eq_refl)end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
  Theorem YeMh {F} scope(initial s caller:state 64 F):scope_route YeMf add_mark scope ->code initial=Yi ->reached QG.entry_call initial scope s ->reached scope s add_site caller ->exists c,reached scope s YeM4 c/\ FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals c)(strlit "s2") /\ FLOOKUP(locals caller)(strlit "e")=FLOOKUP(locals c)(strlit "e").
Proof.
intros SR Code Root Site.
pose proof(YJ _ _ Code _ _ Root)as C.
destruct add_route_checked as(UR&_).
destruct(YbkX _ _ _ _ _ _ _ _ UR SR Code Root Site)as(x&At&b1&u1&D1&R1&b2&u2&D2&R2&b3&u3&D3&R3&b4&u4&D4&R4&b5&u5&D5&R5&b6&u6&D6&R6&b7&u7&D7&R7&Eb&Eu).
subst u7.
change(Some YeM2=Some b1)in D1;injection D1 as<-.
change(Some YeM3=Some b2)in D2;injection D2 as<-.
change(Some YeM4=Some b3)in D3;injection D3 as<-.
assert(Site3:reached scope s YeM4 u3)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact At|exact R1]|exact R2]|exact R3]).
exists u3;split;[exact Site3|].
pose proof(YJ _ _ C _ _ Site3)as C3.
lazymatch type of R4 with child_run ?p _ _ _=>pose(P4:=p)end.
vm_compute in D4;injection D4 as E4;subst b4.
vm_compute in D5;injection D5 as E5;subst b5.
vm_compute in D6;injection D6 as E6;subst b6.
vm_compute in D7;injection D7 as E7;subst b7.
assert(NotIdx:forall b ls rt vs,QJ.entry_call u3(strlit "idx_start_storage")vs b ls rt ->b=index_body).
{ intros b ls rt vs(vs' &_&Look&_);unfold lookup_code in Look;rewrite C3 in Look.
destruct storage_index_caller_checked as(_&_&_&_&_&Fn);rewrite Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _ _;reflexivity|discriminate Look]. }
assert(Sh4:exists sh args rem,YeM4=DecCall(strlit "pre_v")sh(strlit "idx_start_storage")args(Dec(strlit "post_v")(Comb[One;One;One;One]) (panLang.Load(Comb[One;One;One;One])(RField 2(Var Local(strlit "e")))) (DecCall(strlit "eq2")One(strlit "u256_eq")[Var Local(strlit "pre_v");Var Local(strlit "post_v")] (If(Cmp asm.Equal(Var Local(strlit "eq2"))(Const(n2w 0)))add_site rem)))).
{ do 3 eexists;vm_compute;reflexivity. }
destruct Sh4 as(sh&args&rem&E).
pose proof R4 as R4o;rewrite E in R4.
assert(K4:forall key,key<>strlit "pre_v" ->FLOOKUP(locals u4)key=FLOOKUP(locals u3)key).
{ intros key Nk;apply(YeMg _ _ _ _ _ _ _ _ key R4 Nk).
intros bd ls rt En Eq;rewrite(NotIdx bd ls rt _ En)in Eq;vm_compute in Eq;discriminate Eq. }
assert(K5:forall key,key<>strlit "post_v" ->FLOOKUP(locals u5)key=FLOOKUP(locals u4)key).
{ intros key Nk;inversion R5;subst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(C5:code u5=Yi).
{ assert(Site5:reached scope s _ u5)by(eapply reached_child;[eapply reached_child;[exact Site3|exact R4o]|exact R5]).
exact(YJ _ _ C _ _ Site5). }
assert(K6:forall key,key<>strlit "eq2" ->FLOOKUP(locals u6)key=FLOOKUP(locals u5)key).
{ intros key Nk;apply(YeMg _ _ _ _ _ _ _ _ key R6 Nk).
intros bd ls rt(vs&_&Look&_)Eq;unfold lookup_code in Look;rewrite C5 in Look.
destruct(FLOOKUP Yi(strlit "u256_eq"))as[[ps[bd' sh']]|]eqn:L in Look;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as Ebd _ _|discriminate Look].
vm_compute in L;injection L as _ Ebd' _;subst;vm_compute in Eq;discriminate Eq. }
assert(K7:caller=u6)by(inversion R7;subst;reflexivity).
rewrite K7.
split;[rewrite K6,K5,K4 by discriminate;reflexivity|rewrite K6,K5,K4 by discriminate;reflexivity].
Qed.
Definition YeMi:prog 64:=match YeM4 with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ _ b)))=>b|_=>Skip end.
Definition YW5:=Yh guestFn_remove_storage_write.
Definition YeMj(p:prog 64):=match p with|DecCall _ _ f _(Seq _(Dec k _ _ _))=>bool_decide(f=strlit "htab_get" /\k=strlit "t")|_=>false end.
Example remove_site_checked:YAK YeMj Ymm(YbRn(strlit "remove_storage_write")) /\ excludes_site(Yij YeMj Ymm)(fun _=>true)YbH=true/\ YeMj YbH=false/\YeMj YW5=true/\ YUw(strlit "remove_storage_write")=[YeMi] /\ FLOOKUP Yi(strlit "remove_storage_write")=Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One)],(YW5,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeMk {F}(initial s en:state 64 F):code initial=Yi ->reached QG.entry_call initial YbH s ->reached YbH s YW5 en ->exists caller addr slot idx,reached YbH s YeMi caller/\ eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\ eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\ Ya en(strlit "addr")addr/\Ya en(strlit "slot")slot/\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\ Yl en=Yl caller.
Proof.
intros Code Root At.
destruct remove_site_checked as((Decl&Parents) &Allowed&Off&Mark&Only&Fn).
pose proof(YJ _ _ Code _ _ Root)as C.
destruct(Ygd _ _ _ Decl Parents YbH s en YW5 C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "remove_storage_write")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ Code(reached_trans _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YUw(strlit "remove_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "remove_storage_write"=strlit "remove_storage_write" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx")]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd(strlit "addr",One)=shape_of a|- _=>destruct(YfC a(eq_sym H))as[addr ->]end.
match goal with H:snd(strlit "slot",One)=shape_of k|- _=>destruct(YfC k(eq_sym H))as[slot ->]end.
match goal with H:snd(strlit "idx",One)=shape_of ix|- _=>destruct(YfC ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End QayV.
Module QayW.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QaP QQ Qad Qae QJ Qeg Qzv QatG.
Section Separated.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Fit:w2n buf+64<=dimword 64.
Hypothesis Away:(w2n a+8<=w2n buf \/w2n buf+64<=w2n a).
Hypothesis Writers:forall f(vs:list(panSem.v 64))body ls rt en u val, (Qzv.index_pre_reader f \/f=strlit "htab_set") ->lookup_code Yi f vs=Some(body,(ls,rt)) ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(YhT storage)u ->exists hp,Yn u hp/\w2n a+8<=w2n hp<=w2n Yy.
Local Abbreviation pending:= (Ydzz root start a buf).
End Separated.
End QayW.
Module QayX.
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
Import QN QT Qbb QfC QaP Qar QZh.
Import alignment.
Import Qau Qa7.
Import Qjj.
Import QN QT Qab Qf1 QiQ QJ QaP Qar QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Import QqH.
Import Base.
Import QlW QaX QqH.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbJ QtO.
Import QaN QaI Qfp Qom QrT QrE QfA.
Import list.
Import QfA Qau Qa7 Qab QN QT QJ Qar.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition frame_cells {F}(s:state 64 F)(X:word 64->N->Prop)(a:word 64):=exists heap rows R out acc s0,Yfi X s0 s heap rows R out/\YjD s heap acc rows R X/\ ((exists b n,Yvi rows R X b n/\YA b n a) \/exists ks ns ord half c k,accounts_at s heap acc(Yvi rows R X)(YFN rows)ks ns ord half/\ Yth acc ks ns ord(2*half)24 c k/\YA c k a).
    End QayX.
Module QayY.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbb QfC QaP QZh Qau Qjj Qa7 QJ Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8 QlW QaX.
Import ProtectedGlobal.
Import QbJ QtO QaN QaI Qfp Qom QrT QfA QaYA Qfq QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU Qe3 QaR Qqm QaZt QiY QaY7 QayG Qsu QO2 QPC Q8C Qcw QaoF QayN QayP QayV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
  Definition YeMl rows(R X:word 64->N->Prop)acc ks ns ord half(b:word 64)n:=Yvi rows R X b n \/Yth acc ks ns ord(2*half)24 b n.
        End QayY.
Module QayZ.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbb QfC Qae Qad QaP Qar QZh Qau Qjj Qa7 QdG QJ Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8 QqH QlW QaX.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qfq QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU Qe3 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Y07:word 64->table_instance->Prop:=fun _ _=>False.
Definition YeMm(out b:word 64)(n:N):=b=out/\n=96.
Lemma YeMn {F}(s:state 64 F)tab ks ns ord pos size stride cap c k:YdT s tab ks ns ord pos size stride cap ->Yth tab ks ns ord cap stride c k ->w2n tab<=w2n c/\w2n c+k<=w2n ord+(cap+1)*8.
Proof.
intros((TR&NR&OR) &K&KR&_)Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
  Lemma YeMo {F} X(t:state 64 F)stop out:Yn t stop ->aligned 3 stop ->w2n stop<=w2n Yy ->88<=w2n out ->w2n out+96<=w2n stop -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n stop/\YU b n out 96) ->Yfi X t t stop Y07(YeMm out)out.
Proof.
intros H Al Lim Lo Hi XB.
split;[split;[split;[intros rec r[]|intros rec r rec' r' []]|split]|].
- intros b n Xb;destruct(XB b n Xb)as(B1&B2&B3&B4);split;[exact B1|split;[exact B2|split;[exact B3|split]]].
+intros b' n'(-> & ->);exact B4.
+intros rec r[].
- intros b n a _ _;reflexivity.
- split;[intros b n(-> & ->);lia|split;[intros l d u c(_&Bad);discriminate Bad|split;[|split;[intros l(_&Bad);discriminate Bad|]]]].
+intros b n b' n'(-> & ->)(-> & ->);left;split;reflexivity.
+split;[split;reflexivity|split;[exact H|split;[exact Al|exact Lim]]].
Qed.
      End QayZ.
Module Qaya.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbb QfC QaP QZh Qau Qa7 QJ Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8 QlW QaX.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qfq QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU Qe3 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition no_regions(b:word 64)(n:N):Prop:=False.
        End Qaya.
Module Qayb.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbb QfC Qae Qad QaP Qar QZh Qau Qjj Qa7 QJ Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8 QlW QaX.
Import ProtectedGlobal.
Import QbJ QtO QaN QaI Qfp Qom QrT QrE QfA QaYA Qfq QeV QbW QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU Qe3 QaR Qqm QaZt QiY QaY7 QayF Qsu QO2 QPC Q8C Qcw QaoF QayY Qat QayZ.
Import Qaya FrameIterationWork Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YeMp {F}(X:word 64->N->Prop)(buf lo floor:word 64)(st:state 64 F):=exists heap acc ks ns ord half ix,Yn st heap/\aligned 3 heap/\w2n floor<=w2n heap/\w2n heap<=w2n Yy/\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n floor) /\ FLOOKUP(globals st)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc/\ accounts_at st heap acc(Yvi Y07 no_regions X)(YFN Y07)ks ns ord half/\ (forall c k,Yth acc ks ns ord(2*half)24 c k ->w2n lo<=w2n c/\w2n c+k<=w2n floor) /\ FLOOKUP(globals st)(Yaf true)=Some(ValWord(Yq ix)) /\Yav ix=60/\ YaC st heap ix/\(forall c k,YV ix c k ->w2n lo<=w2n c/\w2n c+k<=w2n floor) /\ Yau(Yu5(YeMl Y07 no_regions X acc ks ns ord half)buf)ix.
Theorem YeMq {F}(t:state 64 F)lo buf stop X:initialized_builder_tables t lo buf builder_rows ->sourceBase<=w2n lo ->Yn t stop ->aligned 3 stop ->w2n buf+64<=w2n stop ->w2n stop<=w2n Yy -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n lo) ->YeMp X buf lo buf t.
Proof.
intros Init Low Ptr At BH Top XB.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1&GA&R1&E1&stop2&_&R2&_&stop3&GI&R3&E3&Last).
destruct E1 as(ks&ns&ord&half&Lay&Hd&Em&Mn&Ak&An&Ao&End&_).
assert(Older:forall b n,Yvi Y07 no_regions X b n ->w2n b+n<=w2n lo).
{ intros b n[[]|[Xb|(rec&r& [] &_)]];destruct(XB b n Xb)as(_&_&B3);exact B3. }
assert(AT:accounts_at t stop lo(Yvi Y07 no_regions X)(YFN Y07)ks ns ord half).
{ left;split;[exact Lay|split;[exact Hd|split;[exact Em|split;[exact Mn|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
apply YeLO;intros b n O c k A.
destruct(YeMn t lo ks ns ord _ 20 24 _ c k Lay A)as(A1&A2).
pose proof(Older b n O);unfold YU;lia. }
destruct E3 as(ks' &ns' &ord' &half' &Lay' &Hd' &Em' &Mn' &Ak' &An' &Ao' &End' &_).
set(ix:=Build_table_instance stop2 60 8(Build_table_arrays ks' ns' ord' half')).
assert(Ready:YaC t stop ix).
{ split;[cbn;unfold sourceBase in*;lia|split;[left;right;right;right;reflexivity|split;[cbn;lia|]]].
refine(conj Mn'(conj Ak'(conj An'(conj Ao'(conj _(or_introl(conj Lay'(conj Hd' Em')))))))).
change(w2n ord'+(2*half'+1)*8<=w2n stop);lia. }
assert(IxSpan:forall c k,YV ix c k ->w2n stop2<=w2n c/\w2n c+k<=w2n stop3).
{ intros c k S;destruct(YeMn t stop2 ks' ns' ord'(n2w 0)60 64(2*half')c k Lay' S)as(S1&S2);split;[exact S1|lia]. }
exists stop,lo,ks,ns,ord,half,ix.
split;[exact Ptr|split;[exact At|split;[lia|split;[exact Top|split]]]].
{ intros b n Xb;destruct(XB b n Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]]. }
split;[exact GA|split;[exact Low|split;[exact AT|split]]].
{ intros c k A;destruct(YeMn t lo ks ns ord _ 20 24 _ c k Lay A)as(A1&A2);split;lia. }
split;[exact GI|split;[reflexivity|split;[exact Ready|split]]].
{ intros c k S;destruct(IxSpan c k S)as(S1&S2);split;lia. }
intros b n c k[[P|A]|(-> & ->)]S;destruct(IxSpan c k S)as(S1&S2);unfold YU.
- pose proof(Older b n P);lia.
- destruct(YeMn t lo ks ns ord _ 20 24 _ b n Lay A)as(A1&A2);lia.
- lia.
Qed.
  Theorem YeMr {F} X buf lo floor(s t:state 64 F):YeMp X buf lo floor s ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) -> (forall hp,Yn s hp ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy) -> (forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->YeMp X buf lo floor t.
Proof.
intros(heap&acc&ks&ns&ord&half&ix&H&Al&FH&Lim&XB&GA&Base&AT&ASpan&GI&W&Ready&ISpan&Sep)Dom Be KA KI Heap Keep.
destruct(Heap heap H)as(stop&Ht&At& (Grow&Top)).
exists stop,acc,ks,ns,ord,half,ix;split;[exact Ht|split;[exact At|split;[lia|split;[exact Top|split;[exact XB|]]]]].
split;[rewrite KA;exact GA|split;[exact Base|split;[|split;[exact ASpan|split;[rewrite KI;exact GI|split;[exact W|split;[|split;[exact ISpan|exact Sep]]]]]]]].
- apply(Y85 s t heap stop acc _ _ _ _ ks ns ord half AT Grow Dom Be);[| |intros v V;exact V].
+intros c k a A Cell;destruct(ASpan c k A)as(A1&A2);apply Keep;unfold YA in Cell;lia.
+destruct AT as[(_&_&_&_&_&_&_&_&Sp)|(pos&next&Sp&_)];exact Sp.
- apply(YeLh s t heap stop ix Ready Grow Dom Be).
intros c k a S Cell;destruct(ISpan c k S)as(S1&S2);apply Keep;unfold YA in Cell;lia.
Qed.
  End Qayb.
Module QGi.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbb QfC Qag QaP QZh Qau Qa7 QJ Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8 QlW QaX Qew QEf.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qfq QbW QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU Qe3 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF Qat.
Import FrameIterationWork Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Y8G {F}(lo floor:word 64)(s t:state 64 F):=forall a:word 64,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a.
Lemma YeMs {F} lo floor(s u t:state 64 F):Y8G lo floor s u ->Y8G lo floor u t ->Y8G lo floor s t.
Proof. intros A B a L R;rewrite(B a L R);exact(A a L R). Qed.
    Example system_keeps_builder_globals:forallb(Qag.entry_ok(Yaf true)YhK)(functions guestAst)=true/\ keeps_key(Yaf true)YhK(Yh guestFn_process_unchecked_system_transaction)=true/\ keeps_key(strlit "bal_accounts")YhK(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma YeMt {F}(first u:state 64 F)p:code first=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)first p u ->FLOOKUP(globals u)(Yaf true)=FLOOKUP(globals first)(Yaf true) /\ FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals first)(strlit "bal_accounts").
Proof.
intros C At;destruct system_keeps_builder_globals as(E&KI&KA);destruct accounts_key_preserved as(EA&_).
split;[exact(proj2(Yaj _ _ E _ _ _ _ C KI At))|exact(proj2(Yaj _ _ EA _ _ _ _ C KA At))].
Qed.
End QGi.
Module QKw.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT QU Qaa QaD Qbb QfC QaZ Qae Qad QaP QZh Qau Qa7 QQ QJ QbT Qab Qf1 QiQ QaS QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qdx Qms Qhi Qgq Qj0 Qh8 QlW Qfn Qav QaX.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qfq QOS QasP Qva QbH Qke Qcg Qfa Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QcQ QgU Qcr QasI Q6B QjH Qe3 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF Qat.
Import FrameIterationWork Qa5.
Import option.
Import QGi Qrd Qa0K Qa0e Qa0g Qa0N QhK Qa3 Qa9y Qzo QaRP Q7U QWH QaEe Qfm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YeMu {F}(s t:state 64 F)e v key off base r:mapped s ->Yzh key e=Some off ->Ya s key base ->w2n base+off<dimword 64 ->evaluate(Store e v,s)=(r,t) ->locals t=locals s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\code t=code s/\ forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
intros M Addr K Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YaeB _ _ _ _ _ Addr K)in E.
destruct(eval s v);[|injection E as _<-;auto 8].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as _<-;auto 8].
injection E as _<-;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]]].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yo by lia;lia).
exact(stores_above _ _ _ _ _ B W).
Qed.
Definition YeMv:=match Yh guestFn_process_unchecked_system_transaction with|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition YeMw p:=check_marks[]p=true/\Yg2 p=true/\excludes_site YmN YmT p=true.
Example te_new_floor:YeMw(Yh guestFn_te_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example msg_new_floor:YeMw(Yh guestFn_msg_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example htab_new_floor:YeMw(Yh guestFn_htab_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Walk.
Context {F:Type}(x:state 64 F)(lo floor:word 64).
Hypothesis Lo88:88<=w2n lo.
Definition YGR(st:state 64 F):=mapped st/\be st=be x/\Y8G lo floor x st/\YaK(w2n floor)(globals st).
Lemma YeMx st u e v key off base r:YGR st ->Yzh key e=Some off ->Ya st key base ->w2n floor<=w2n base ->w2n base+off<dimword 64 ->evaluate(Store e v,st)=(r,u) ->YGR u/\locals u=locals st.
Proof.
intros(M&B&Sl&H)Addr K Fl Room Run.
destruct(YeMu st u e v key off base r M Addr K Room Run)as(L&G&D&Be&C&Keep).
split;[|exact L].
split;[split;[rewrite C;exact(proj1 M)|rewrite D;exact(proj2 M)]|split;[rewrite Be;exact B|split;[|rewrite G;exact H]]].
intros a A1 A2;rewrite Keep by lia;exact(Sl a A1 A2).
Qed.
  Lemma YeMy st body ls mid ret:YGR st ->List.In body[Yh guestFn_te_new;Yh guestFn_msg_new;Yh guestFn_htab_new] ->evaluate(body,set_locals ls(dec_clock st))=(Some(panSem.Return ret),mid) ->YGR mid/\(List.In body[Yh guestFn_te_new;Yh guestFn_msg_new] ->exists m,ret=ValWord m/\w2n floor<=w2n m/\w2n m<=w2n Yy).
Proof.
intros(M&B&Sl& (h&Hh&Lo&Hi))In Run.
set(en:=set_locals ls(dec_clock st))in*.
assert(Ce:code en=Yi)by exact(proj1 M).
assert(Floor:YaK(w2n floor)(globals mid)).
{ assert(Chk:YeMw body)by(destruct In as[<-|[<-|[<-|[]]]];[exact te_new_floor|exact msg_new_floor|exact htab_new_floor]).
destruct Chk as(A1&A2&A3).
exact(YhV _ en mid _ ret Ce A1 A2 A3(ex_intro _ h(conj Hh(conj Lo Hi)))Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Cm:code mid=Yi)by exact(proj1(YI _ _ _ _ Run M)).
assert(Below:forall a,w2n a+8<=w2n h ->memory mid a=memory en a).
{ pose proof(w2n_lt Yy)as HL;change(w2n Yy)with 2952790016 in Hi.
destruct In as[<-|[<-|[<-|[]]]].
- destruct(new_environment_heap_prefix en mid ret Ce Run)as(m&Hm&_&K).
unfold Yn in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as<-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- destruct(Ybvs en mid ret Ce Run)as(m&Hm&_&K).
unfold Yn in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as<-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- exact(YbnB en mid h ret M Hh ltac:(change(w2n Yy)with 2952790016;lia)Run). }
split.
- split;[exact(YI _ _ _ _ Run M)|split;[rewrite Be;exact B|split;[|exact Floor]]].
intros a A1 A2;rewrite(Below a ltac:(lia));exact(Sl a A1 A2).
- intros Two;clear In.
destruct Two as[<-|[<-|[]]].
+destruct(new_environment_heap_prefix en mid ret Ce Run)as(m&Hm& -> &_);exists m;split;[reflexivity|].
unfold Yn in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as<-;exact(conj Lo Hi).
+destruct(Ybvs en mid ret Ce Run)as(m&Hm& -> &_);exists m;split;[reflexivity|].
unfold Yn in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as<-;exact(conj Lo Hi).
Qed.
End Walk.
Ltac YeMz st u Lu:=repeat match goal with H:Ya st ?k ?b|- _=>let H':=fresh "W" in assert(H':Ya u k b)by(unfold Ya in*;rewrite Lu;exact H);clear H end.
Ltac carry_bind st pre key:=repeat match goal with H:Ya st ?k ?b|- _=>let H':=fresh "W" in assert(H':Ya pre k b)by(unfold pre,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact H]);clear H end.
Ltac setup_step x lo floor Lo88:=lazymatch goal with|Run:evaluate(Seq(Store(Op asm.Add[Var Local ?k;panLang.Const ?w])?v)?q,?st)=_,At:reached _ _ _ ?st,I:YGR x lo floor ?st|- _=>let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in let Iu:=fresh "I" in let Lu:=fresh "Lu" in destruct(YaE(Store(Op asm.Add[Var Local k;panLang.Const w])v)q st _ _ eq_refl Run)as(u&S&T);lazymatch goal with K:Ya st k ?base,B:w2n floor<=w2n ?base/\w2n ?base<=w2n Yy|- _=>destruct(YeMx x lo floor Lo88 st u(Op asm.Add[Var Local k;panLang.Const w])v k(w2n w)base None I eq_refl K(proj1 B)ltac:(pose proof(proj2 B);change(w2n Yy)with 2952790016 in*;rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia)S)as(Iu&Lu)end;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';YeMz st u Lu;clear I At Run S;rename Iu into I;rename At' into At;rename T into Run|Run:evaluate(Seq panLang.Skip ?q,?st)=_,At:reached _ _ _ ?st|- _=>let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in destruct(YaE panLang.Skip q st _ _ eq_refl Run)as(u&S&T);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as<-;clear At Run;rename At' into At;rename T into Run|Run:evaluate(DecCall ?k _ ?f _ ?q,?st)=_,At:reached _ _ _ ?st,I:YGR x lo floor ?st,Fy:Yl _=Yl _|- _=>lazymatch f with strlit "process_message_call"=>fail|_=>idtac end;let vs:=fresh "vs" in let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let mid:=fresh "mid" in let last:=fresh "last" in destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&v&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl);rewrite(proj1(proj1 I))in Look;first[lookup_merge_table_body Look(Yh guestFn_te_new)|lookup_merge_table_body Look(Yh guestFn_msg_new)|lookup_merge_table_body Look(Yh guestFn_htab_new)];let bd:=lazymatch type of Get with evaluate(?bd,_)=_=>bd end in assert(InB:List.In bd[Yh guestFn_te_new;Yh guestFn_msg_new;Yh guestFn_htab_new])by(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]);destruct(YeMy x lo floor Lo88 st bd ls mid v I InB Get)as(Imid&Res);clear InB;let pre:=fresh "pre" in lazymatch type of Tail with evaluate(_,?pre0)=_=>set(pre:=pre0)in*end;assert(Ipre:YGR x lo floor pre)by exact Imid;carry_bind st pre k;first[let mm:=fresh "mm" in destruct(Res ltac:(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]))as(mm& -> &Fl&Hl);let Kn:=fresh "W" in assert(Kn:Ya pre k mm)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]);let Bn:=fresh "B" in assert(Bn:w2n floor<=w2n mm/\w2n mm<=w2n Yy)by exact(conj Fl Hl);clear Fl Hl|idtac];pose proof(eq_trans Fy Exit)as Fy';clear I Imid Res At Run Fy Exit Get Enter Look Args Cl;repeat match goal with H:FLOOKUP Yi _=Some _|- _=>clear H end;repeat match goal with p:list(decname*shape) |- _=>clear p end;repeat match goal with h:shape|- _=>clear h end;rename Ipre into I;rename Post into At;rename Tail into Run;rename Fy' into Fy end.
  Theorem YeN0 {F}(x y:state 64 F)lo floor rv:88<=w2n lo ->YGR x lo floor x ->evaluate(YeMv,x)=(Some(panSem.Return rv),y) ->exists c q z,q=YbfL/\reached YeMv x q c/\YGR x lo floor c/\ evaluate(q,c)=(Some(panSem.Return rv),z) /\Yl y=Yl z.
Proof.
intros Lo88 I Run.
pose proof(reached_root YeMv x)as At.
assert(Fy:Yl y=Yl y)by reflexivity.
unfold YeMv in At,Run;cbn[Yh guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:YGR x lo floor ?c,Fy:Yl y=Yl ?zz|- _=>exists c,q,zz;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|exact Fy]]]]end.
Qed.
End QKw.
Module Qayc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qlq QG QcS Qke QaJ Qci QgF QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaJ Qav Qae Qad QPU.
Import alignment.
Import Qac QaKU QaT Qa0 QeE Qde Qaz.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f[]=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(YaG fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(YaG fresh_tx_site YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->fresh_tx_site p=true ->reached QG.entry_call s p u ->YgD u.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p u)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaS fresh_tx_site YjP fresh_tx_init_exclusion Ygu(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Ygu,?st)=(None,?a) |- _=>pose proof(YyQ st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgD a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YVO YoI a 0)by(apply(Yb2H YoI a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YoI a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcy YoI a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Theorem YeN1 {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start fresh_tx_call s ->evaluate(fresh_tx_call,s)=(None,t) ->exists base stop,Yn s base/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\ Yn t stop/\aligned 3 stop/\w2n base+72<=w2n stop<=w2n Yy/\ records_in_order t base(Yac base(n2w 72))stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site)as(base&Ptr&Low&Fit&Al).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&u&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcEd st u base v Ms Ptr(conj Low Fit)Exec)as(Ts&stop&H&A&R&Rows)end.
exists base,stop;split;[exact Ptr|split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]]].
exact(Ybnb u(set_locals(locals s)u)_ _ _ _ eq_refl Rows).
Qed.
End Qayc.
Module QLc.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbb QfC Qae Qad QaP Qar QZh Qau Qa7 QQ QJ QG Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaC Qbh QaBZ Qbi QaT Qeg Qms Qai Qhi Qgq Qj0 Qh8 QlW QaX.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qa0 Qfq QbC QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl Qaay Qd9 QgU Qay QcJ Qck Qdi Qe3 Qo4 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF QIF Qat.
Import FrameIterationWork Qa5.
Import Qc0.
Import option.
Import QGi Qa0e QhK Qa3 Qa9y Q7U QWH QKw Qayc QjB QIG QHY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YeN2 {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YGD s bs pl rows n bo arr ->exists builder buf tx log,initialized_builder_tables s builder buf builder_rows/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\w2n arr+128<=w2n builder/\w2n buf+64<=w2n tx/\ Ya2 t bs pl rows n bo arr tx log(BuilderArena builder).
Proof.
intros M Base At Prior Saved Cut Run B0 Bs(hp&log&builder&buf&old&H&J&Buf&Builders&ArrBuilder&Space&Bind&Group&Unique&Bounds).
destruct(Ytq start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T& (Bg&Dom&Byte&Cells)).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPm start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YclN t hp stop tx_rows(Yac hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
exists builder,buf,hp,log;split;[exact Builders|split;[exact Buf|split;[exact ArrBuilder|split;[exact Space|]]]].
exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[rewrite Bg;exact Bs|split;[exact T|]]]]]]].
split;[apply(YcxZ s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind)|split;[exact Slots|]].
split;[exact(YcxP s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
- apply(YcxT s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
- intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
  Theorem YeN3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(lo floor:word 64):let key:=YD bs in mapped s ->Ya2 s bs pl rows n bo arr tx log(BuilderArena builder) ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n builder ->w2n builder<=w2n lo ->w2n floor<=w2n tx ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Y8G lo floor s t.
Proof.
intros key M G K KLo KHi KB BL FT Run a A1 A2;subst key.
apply(YdZ1 s t bs pl rows n bo arr tx log(BuilderArena builder)ret a M G K KLo KHi Run builder(w2n tx-w2n builder)).
- unfold Ybz;right;right;right;right;left;split;reflexivity.
- unfold YA;lia.
- right;lia.
Qed.
End QLc.
Module QKO.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbb QfC Qae QaP QZh Qau Qa7 QQ QJ QG Qab Qf1 QiQ QaS QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qai Qhi Qgq QY Qj0 Qh8 Qbl QlW QaX.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qfq QOS QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU Qcr QasI Qe3 Qo4 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF Qat.
Import FrameIterationWork Qa5.
Import Qc0.
Import option.
Import Qa0e Qa0g Qa0N QhK Qa3 Qa9y Q7U QWH QKw Qayc QjB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YeN4 {F}(root:prog 64)(start base:state 64 F)lo floor(p:prog 64):=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->YGR base lo floor s ->YGR base lo floor t.
Definition YeN5 {F}(root:prog 64)(start base:state 64 F)lo floor f:=forall(vs:list(panSem.v 64))b ls rt e z v,lookup_code Yi f vs=Some(b,(ls,rt)) ->reached root start b e ->evaluate(b,e)=(Some(panSem.Return v),z) ->YGR base lo floor e ->YGR base lo floor z.
Lemma YeN6 {F}(base s t:state 64 F)lo floor:Yl t=Yl s ->YGR base lo floor s ->YGR base lo floor t.
Proof.
intros Fr(M&B&Sl&H);split;[|split;[|split]].
- split;[change(code(Yl t)=Yi);rewrite Fr;exact(proj1 M)|change(memaddrs(Yl t)=ordinaryDomain);rewrite Fr;exact(proj2 M)].
- change(be(Yl t)=be base);rewrite Fr;exact B.
- intros a A1 A2;change(memory(Yl t)a=memory base a);rewrite Fr;exact(Sl a A1 A2).
- change(YaK(w2n floor)(globals(Yl t)));rewrite Fr;exact H.
Qed.
Lemma YeN7 {F}(base mid s:state 64 F)lo floor:YGR base lo floor mid ->YGR mid lo floor s ->YGR base lo floor s.
Proof.
intros(_&B1&S1&_)(M&B2&S2&H);split;[exact M|split;[congruence|split;[|exact H]]].
intros a A1 A2;rewrite(S2 a A1 A2);exact(S1 a A1 A2).
Qed.
Lemma YeN8 {F}(s:state 64 F)lo floor base:YGR base lo floor s ->YGR s lo floor s.
Proof. intros(M&_&_&H);split;[exact M|split;[reflexivity|split;[intros a _ _;reflexivity|exact H]]]. Qed.
  Example fresh_tx_floor:YeMw(Yh guestFn_state_fresh_tx).
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YeN9 {F}(start first:state 64 F)lower lo floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys_body first ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall s,reached sys_body first fresh_tx_call s ->lower<=clock s) ->88<=w2n lo ->YeN4 sys_body first first lo floor fresh_tx_call.
Proof.
intros M Base Root U P Time Lo88 s t At Run I.
pose proof I as(Ms&B&Sl& (h&Hh&FlH&HiH)).
destruct(Ytq start s t lower M Base(reached_trans _ _ _ _ _ _ Root At)U P(Time s At)Run)as(base&Hb&_& (_&Dom&Be&Older)).
unfold Yn in Hb;rewrite Hh in Hb;injection Hb as<-.
destruct(Ydi s t None _ _ Run)as(body&ls&sh&ret&u&Entry&Body&Fr&_).
pose proof Entry as(vs&_&Look&_).
assert(Decl:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct fresh_tx_floor as(C1&C2&C3).
change(evaluate(Yh guestFn_state_fresh_tx,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u))in Body.
pose proof(YhV(Yh guestFn_state_fresh_tx)(set_locals ls(dec_clock s))u _ ret(proj1 Ms)C1 C2 C3(ex_intro _ h(conj Hh(conj FlH HiH)))Body)as Hu.
split;[|split;[rewrite Be;exact B|split]].
- split;[change(code(Yl t)=Yi);rewrite Fr;exact(proj1(YI _ _ _ _ Body Ms))|rewrite Dom;exact(proj2 Ms)].
- intros a A1 A2;rewrite(Older a ltac:(lia)ltac:(lia));exact(Sl a A1 A2).
- change(YaK(w2n floor)(globals(Yl t)));rewrite Fr;exact Hu.
Qed.
End QKO.
Module QLd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import QKk Qce QEz Qwl Qte Qfn Qaw QH2 Qdr Qat Qck Qay QDu Qez QFV QjH QcQ QaW Qab QhD Qah Qan QcR QpQ Qai QaD QN QT QJ QU QQ QG Qac QY QbA QcJ QbC Qar Qj8 Qa0 Qbk QaT Qbs QFo QyL QGi QLc.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qaz QZ Qau QaK Qct QaY QK5 QaN Qc4.
Import ProtectedGlobal.
Import QaX QgU Qcr QbX Qfq Qa7 QlB Qm0 QdV QbB QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
  Section ArenaAccount.
Context(bs pl rows count bo arr tx log:word64)(builder:builder_region).
Local Definition act {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder.
Local Abbreviation owns:=(YdC(Ybz bs pl rows count log bo arr builder tx)tx).
Lemma YeNA {F}(s t:state 64 F):Yl t=Yl s ->act s ->act t.
Proof.
intros Fr G;change(Ya2(Yl t)bs pl rows count bo arr tx log builder);rewrite Fr;exact G.
Qed.
Theorem YeNB {F}(s t:state 64 F)(block:bool)addr:mapped s ->act s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9h block,s)=(None,t) ->act t/\(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M Group Lo Near Addr Run.
set(row:=if block then YaJ else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaJ]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yao s base(record_offset row)(Yq r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybo s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybo s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YE4 kind)=Some(ValWord(Yq r))).
{ destruct block;cbn[kind base row]in*.
- exact(YDb s "bs" bs 72(Yq r)Bs Slot).
- exact(YDb s "ts" tx 8(Yq r)Ts Slot). }
change(evaluate(YE3 kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YE4 kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ge:Ya2 en bs pl rows count bo arr tx log builder)by(exact Group).
assert(De:Yj en base(record_offset row)=Word(Yq r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,owns b len/\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yyk bs pl rows count log bo arr builder tx addr 20 ltac:(lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yq r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(YcyV en last bs pl rows count bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|exact Keep].
Qed.
Theorem YeNC {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,(forall b len a,owns b len ->YA b len a ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->act s ->observe s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->act en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->act t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->act x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->act y/\observe y).
{ intros x y block Map Tables SeenX Addr Mark.
destruct(YeNB x y block addr Map Tables Lo Hi Addr Mark)as(New&Keep).
exact(conj New(Preserve x y Keep SeenX)). }
destruct(YaE(Yd5 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnA opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd2x _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(YeNA u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(YeNA u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqj _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(YeNA z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaE(Y9h true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(YeNA z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Yj6 _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(YeNA u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(YeNA last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeND {F}(start s t:state 64 F)addr rv(observe:state 64 F->Prop):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_get_account)s ->act s ->w2n YG<=w2n bs ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall x y,(forall b len a,owns b len ->YA b len a ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->act en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last/\observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->act t/\observe t.
Proof.
intros M Base Site W Front Lo Hi A Preserve Seen Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite YwG in Run,Site,Witness.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:clock t<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ Ms Here)).
assert(Wit:forall u last r,reached opt en after_block_read u ->act u ->observe u ->evaluate(after_block_read,u)=(Some(panSem.Return r),last) ->clock z<=clock last ->act last/\observe last).
{ intros u last r At Au Ou Ev Tm;apply(Witness u last r(reached_trans _ _ _ _ _ _ Here At)Au Ou Ev);lia. }
destruct(YeNC en z addr v observe Preserve Me(YeNA s en eq_refl W)(Frames s en eq_refl Seen)Lo Hi eq_refl Wit Get)as(Z&SeenZ).
pose proof(YeNA z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaE(If Yri YgK Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yj6 _ _ _ _ End))as Result.
destruct(Yq3 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(YeNA b t Result B)(Frames b t Result SeenB))].
assert(E:reached QG.entry_call start YgK b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YgK Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof B as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_&_&_&_&_&_&Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base E Ptr Align High ltac:(lia)Call)as(top&Fr&_).
split.
- apply(YeNA mid t Result);exact(Y7u b mid bs pl rows count bo arr tx log builder hp top B Fr).
- apply(Frames mid t Result).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R[Low HighWord];destruct(Range _ _ R)as(Bottom&_&Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ArenaAccount.
Import Qcr QKw QKO QlB.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(Yh guestFn_ext_code_of).
Example ext_code_floor:YeMw ext_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YeNE input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body first ->reached sys_body first ext_body e ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 e bs pl rows n bo arr tx log(BuilderArena bld) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n bld ->w2n bld<=w2n lo ->w2n floor<=w2n tx ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya e(strlit "addr")addr ->evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->Y8G lo floor e z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
assert(Preserve:forall x y:state 64 HostMemory.HostMemory, (forall b len a,YdC(Ybz bs pl rows n log bo arr(BuilderArena bld)tx)tx b len ->YA b len a ->memory y a=memory x a) ->Y8G lo floor e x ->Y8G lo floor e y).
{ intros x y Keep Sx a A1 A2;rewrite(Keep bld(w2n tx-w2n bld)a);[exact(Sx a A1 A2)| |].
- left;unfold Ybz;right;right;right;right;left;split;reflexivity.
- unfold YA;lia. }
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ e)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval e)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
assert(Wit:forall en fin v,reached(Yh guestFn_get_account)account_entry after_block_read en ->Ya2 en bs pl rows n bo arr tx log(BuilderArena bld) ->Y8G lo floor e en ->evaluate(after_block_read,en)=(Some(panSem.Return v),fin) ->clock mid<=clock fin ->Ya2 fin bs pl rows n bo arr tx log(BuilderArena bld) /\Y8G lo floor e fin).
{ intros en fin v At Ge Se Ev Tm.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Account At))as Sys.
destruct(Ycv6 input ctxt s0 k first after_block_read en D Root Sys)as(owner&nib&Bq&NibEn&NibFit).
pose proof Ge as(_&_&_&_&_&_&_&_&BsG&_);rewrite BsG in Bq;injection Bq as<-.
assert(Startup:FLOOKUP(globals(YcG start))YaF=Some(ValWord nib)).
{ pose proof(Yj3 input ctxt s0 k first after_block_read en D Root Sys)as O;rewrite NibEn in O;exact(eq_sym O). }
assert(Low:lower<=clock fin)by lia.
split.
- exact(Yd5n input ctxt s0 k en fin lower bs pl rows n bo arr tx log(BuilderArena bld)nib v D(reached_trans _ _ _ _ _ _ Root Sys)NibEn NibFit U P Ge Front Ev Low).
- pose proof Ge as(hp&_&_&Ptr&_&Limit&_&TxEnd&_).
intros w A1 A2;rewrite<-(Se w A1 A2).
assert(Old:YOp start floor w).
{ split;[lia|split;[lia|exists nib;split;[exact Startup|lia]]]. }
assert(Ceil:w2n floor<=w2n hp)by lia.
exact(Yd79 input ctxt s0 k first en fin lower hp floor w v D Root Sys U P Ptr Limit Ceil Old Ev Low). }
destruct(YeND bs pl rows n bo arr tx log(BuilderArena bld)start account_entry mid addr a(fun x=>Y8G lo floor e x)M Base(reached_trans _ _ _ _ _ _ Full Account)G Front Lo Near eq_refl Preserve(fun w _ _=>eq_refl)Wit Get)as(Mid&SeenMid).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
assert(Mc:mapped code_entry)by(exact(path_mapped _ _ _ _ Ms CodeSite)).
assert(Gc:Ya2 code_entry bs pl rows n bo arr tx log(BuilderArena bld))by(exact(YeNA bs pl rows n bo arr tx log(BuilderArena bld)mid code_entry eq_refl Mid)).
destruct(YmX input ctxt s0 k first _ code_entry D Root(reached_trans _ _ _ _ _ _ Site CodeSite))as(bs' &Bs' &Sk).
pose proof Gc as(_&_&_&_&_&_&_&_&Bc&_).
rewrite Bc in Bs';injection Bs' as<-.
pose proof(YeN3 code_entry post bs pl rows n bo arr tx log bld v lo floor Mc Gc Sk KLo KHi KB BL FT CodeRun)as SlabCode.
pose proof(eq_trans Exit(eq_trans Exit'(Yj6 _ _ _ _ Ret)))as Final.
intros w A1 A2.
change(memory(Yl z)w=memory e w);rewrite Final.
change(memory post w=memory e w);rewrite(SlabCode w A1 A2).
exact(SeenMid w A1 A2).
Qed.
  Theorem YeNF input ctxt s0 k first base e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body first ->reached sys_body first ext_body e ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 e bs pl rows n bo arr tx log(BuilderArena bld) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->w2n(YD bs)+64<=w2n bld ->w2n bld<=w2n lo ->w2n floor<=w2n tx ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya e(strlit "addr")addr ->evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->YGR base lo floor e ->YGR base lo floor z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time(Me&Be&Sl&Al).
pose proof(YeNE input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv lo floor D Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time)as Keep.
destruct ext_code_floor as(C1&C2&C3).
split;[exact(YI _ _ _ _ Run Me)|split;[rewrite(evaluated_byte_order _ _ _ _ Run);exact Be|split]].
- exact(YeMs lo floor base e z Sl Keep).
- exact(YhV ext_body e z _ rv(proj1 Me)C1 C2 C3 Al Run).
Qed.
End QLd.
Module QKX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import QLd QLc QKw QKO Qc0 Qfq QbC Qck Qat Qay Qgf Qaz Qab QY QG QQ Qfn Qai QaW.
Import Parameters.
Import SourceSemantics.
Import Base.
Import QKk QcQ QEz Qaw Qdr QDu QFV QjH Qah Qan QaD QN QT QJ QU QaT Qbs Qau QK5 QaN Qc4.
Import QbT ProtectedGlobal.
Import QgK QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(Yh guestFn_ext_code_of).
Lemma YeNG {F}(s:state 64 F)a b x y:initialized_builder_tables s a x builder_rows ->initialized_builder_tables s b y builder_rows ->a=b.
Proof.
cbn[builder_rows initialized_builder_tables].
intros(s1&G1&_)(s2&G2&_);rewrite G1 in G2;injection G2 as E;exact E.
Qed.
  Definition YeNH {F}(first:state 64 F)lower lo floor:=forall m1 vs b ls rt z v,evaluate(fresh_tx_call,first)=(None,m1) ->extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs ->lookup_code Yi(strlit "ext_code_of")vs=Some(b,(ls,rt)) ->reached sys_body first b(set_locals ls(dec_clock m1)) ->evaluate(b,set_locals ls(dec_clock m1))=(Some(panSem.Return v),z) ->lower<=clock z ->YGR first lo floor(set_locals ls(dec_clock m1)) ->YGR first lo floor z.
Theorem YeNI input ctxt s0 k first lower bs pl rows n bo arr target(lo floor:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock first ->sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->YGD first bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->Ya first(strlit "target")target ->96<=w2n target ->w2n target+20<=w2n bs ->YeNH first lower lo floor.
Proof.
intros D start Root U P Time Low Bs Init Front KeyEarly Builder BufG Tg TLo THi m1 vs b ls rt z v Fresh Args Look Enter Run Tz I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
assert(AtF:reached sys_body first fresh_tx_call first)by(exact(reached_child _ _ _ _ _ _(reached_root sys_body first)(seq_left_run _ _ _))).
destruct(YeN2 start first m1 lower bs pl rows n bo arr M Base(reached_trans _ _ _ _ _ _ Root AtF)U P Time Fresh Low Bs Init)as(bld&buf&tx&log&Ib&Kb&ArrB&BufTx&G).
pose proof(YeNG first bld lo buf floor Ib Builder)as ->.
rewrite BufG in Kb;injection Kb as<-.
pose proof I as(Me&_).
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs0&pc0&ls0&sh0&v0&u0&_&_&_&_&Em).
assert(Tm:Ya m1(strlit "target")target)by(unfold Ya;rewrite Em;exact Tg).
change(extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Tm;rewrite Tm in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(e:=st)in*end.
assert(Ge:Ya2 e bs pl rows n bo arr tx log(BuilderArena lo))by(exact(YeNA bs pl rows n bo arr tx log(BuilderArena lo)m1 e eq_refl G)).
pose proof G as(hp&_&_&_&_&Limit&BsTx&TxHp&_&_&_&_&_&_&Range).
destruct(Range lo(w2n tx-w2n lo))as(_&Len&_).
{ left;unfold Ybz;right;right;right;right;left;split;reflexivity. }
assert(KLo:w2n bs+80<=w2n(YD bs))by(apply YlJ;lia).
exact(YeNF input ctxt s0 k first first e z lower bs pl rows n bo arr tx log lo target v lo floor D Root Enter U P Ge Front KLo ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)TLo THi eq_refl Run Tz I).
Qed.
  Theorem YeNJ {F}(first fin:state 64 F)lower lo floor rv:88<=w2n lo ->YGR first lo floor first ->lower<=clock fin ->YeN4 sys_body first first lo floor fresh_tx_call ->YeNH first lower lo floor ->YeN5 sys_body first first lo floor(strlit "process_message_call") ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->exists before last,reached sys_body first YeH before/\ evaluate(YeH,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\ YGR first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YeMv),first) =(Some(panSem.Return rv),fin))in Run.
destruct(YaE fresh_tx_call _ first fin rv eq_refl Run)as(m1&F1&T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs&b&ls&rt&v&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(YeN6 first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ipre:YGR first lo floor pre)by exact(YeN6 first mid pre lo floor eq_refl I2).
destruct(YeN0 pre last lo floor rv Lo88(YeN8 pre lo floor first Ipre)Tail)as(c&q&z& -> &AtQ&Ic&RunQ&Fz).
pose proof(YeN7 first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
destruct system_binding_shape as(args&Eb);rewrite Eb in AtC,RunQ.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2&b2&ls2&rt2&v2&mid2&last2&Args2&Look2&Enter2&Get2&Post2&Tail2&Exit2&Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk vs2 b2 ls2 rt2 _ mid2 v2 Look2 Enter2 Get2(YeN6 first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Ipre2:YGR first lo floor pre2)by exact(YeN6 first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(YaE panLang.Skip YeH pre2 last2 rv eq_refl Tail2)as(u&Sk&T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as<-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.
Import QyB.
  Theorem YeNK input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->YGD first bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->88<=w2n lo ->YGR first lo floor first ->YeN5 sys_body first first lo floor(strlit "process_message_call") ->exists before last,reached sys_body first YeH before/\ evaluate(YeH,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\ YGR first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 MsgOk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
assert(Tf:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower<=clock s).
{ intros s At;pose proof(YaP _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yd5k input ctxt s0 k first fin lower bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)as(_&_&_&target&_&_&_&_&Tg&_&_&_&_&_&_&TLo&THi&_).
exact(YeNJ first fin lower lo floor rv Lo88 I0 Cut(YeN9 start first lower lo floor M Base Root U P Time Lo88) (YeNI input ctxt s0 k first lower bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG Tg ltac:(lia)ltac:(lia))MsgOk Run).
Qed.
End QKX.
Module QLe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6 QZ.
Import Qbt QaN QaI QJ Qf1 QaP Qhi Qgq.
Import SourceSemantics Parameters.
Import alignment.
Import Qab QaP.
Import ffi.
Import Qgm QaX Qxh QjL QoN QDc Qli QIc Qaq.
Open Scope N_scope.
Import QIz.
Definition YeNL(p:prog 64):bool:=match p with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "account_deployable")|_=>false end.
Example deployable_paths:mark_paths YeNL Ybe=[Ypg++[seq_first;conditional_yes]].
Proof. vm_compute;reflexivity. Qed.
Theorem YeNM {F}(en st:state 64 F)msg ptr p args:code en=Yi ->Ya en(strlit "msg")msg ->Ypy en msg ->Yj en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->top_reached Ybe en p st ->YN p(strlit "account_deployable")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(YdLq _ _ _ _ R)as(ds&Fo).
assert(Mk:YeNL p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YeNL];apply bool_decide_spec;reflexivity. }
pose proof(YdLn _ _ _ _(YdLo _ _ _ _ _ Fo)Mk)as In.
rewrite deployable_paths in In;destruct In as[<-|[]].
change(follows_route(Ypg++[seq_first;conditional_yes])YhF en p st)in Fo.
destruct(YG9 _ _ _ _ _ _ Fo)as(b&u&Pre&Rest).
destruct(YRG en u b msg ptr C Msg Region Cell Pre)as(-> &Mu&Cu&_).
destruct Rest as(b1&u1&D1&C1&b2&u2&D2&C2&_).
rewrite(proj2 YrR)in D1,C1;cbn[descend]in D1;injection D1 as<-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as<-.
destruct(YdLr _ _ _ _ _ _ C2)as(w&G&Br&_).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal Y1D(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u Y1D)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJJ u _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as<-;rewrite Cu in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End QLe.
Module QK7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qhl Qc4 QaP QbK Qeg Qbb Qgq QJ Qab Qof QhK QG QIc QKG QKo.
Import QT QN QU Qa1 Qam Qax QjF Qaz QbJ Qep QdA Qfr QcE QZ Qbd. Open Scope N_scope. Local Opaque evaluate Yi. Import Qwa. Import QrT QaO. Import Qsh Qa2 Qhg QQ Qcc Qne Qc1 Qea Qag Qcl Qaj. Import QJ Qaf Qco QDB QyW. Import QY Qbz Qao QdX Qro Qq7 Qug QCb QGz QbL Qav QDv QHB QGA QHX QgE QGM Qcq Qys QdA QcT ProtectedGlobal QDU Qaz QCH QfH QHC QJm Qkq Qaq Qvn QlT QvB Qcg Qmw QoB QcP Qn5 QwG Qac QJM LowCells QJ5 QJ6 QJn Qas QJu QB4 Qjq Qbv Qpj QlR QIS QIc Qbt.
Import Parameters.
Import QDE.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem YeNN input ctxt s0 k p en m:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p en ->YdM0 en m.
Proof.
intros D R.
pose proof(YeQ input ctxt s0 k _ _ en(strlit "ev")D R ltac:(cbn;tauto))as(ev&Ev).
pose proof(YeQ input ctxt s0 k _ _ en(strlit "cur_cont")D R ltac:(cbn;tauto))as(cont&C).
pose proof(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D R ltac:(cbn;tauto))as(empty&E).
destruct(Yj en m 120)as[len]eqn:L;destruct(Yj en m 40)as[gas]eqn:G;destruct(Yj en m 48)as[bank]eqn:B.
exists len,gas,bank,ev,cont;split;[exact Ev|split;[exact C|split;[exists empty;exact E|auto]]].
Qed.
Import Qab.
End QK7.
Module QKY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QfC Qgv Qa6 QZ.
Import Qbt QaN QQ QaI QJ Qf1 QaP QG Qhi Qgq.
Import SourceSemantics Parameters.
Import alignment.
Import Qab QaP.
Import ffi.
Import QaX QjL QIc Qaq.
Open Scope N_scope.
Import QIz QLe QKz QG1.
Lemma YeNO {F}(en ret:state 64 F)out cell msg ptr:mapped en ->Ya en(strlit "msg")msg ->Ypy en msg ->Yj en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->w2n cell+8<=w2n out ->w2n out+96<=dimword 64 -> (forall p st args pc ls sh v u,top_reached Ybe en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u cell=memory st cell) ->memory ret cell=memory en cell.
Proof.
intros M Msg Reg Link Low Run Before Room Process;apply(YdJl en ret out cell M Run Before Room).
intros p st f args pc ls sh v u Kind Path Here Entry Call.
cbn[YdJe List.map List.In]in Kind;destruct Kind as[<-|[<-|[<-|[]]]].
- exfalso;exact(YeNM en st msg ptr p args(proj1 M)Msg Reg Link Low Path Here).
- exfalso;exact(YdLt en st msg ptr p args(proj1 M)Msg Reg Link Low Path Here).
- exact(Process _ _ _ _ _ _ _ _ Path Here Entry Call).
Qed.
End QKY.
Module QLf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKX QGi QKw QKO Qcr QAf QdR Qbt.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import QKR Qhl QZ QT QU Qan Qah Qc4 QaJ QaP QQ Qeg Qd1 Qbb Qac Qai Qgq Qaq QJ Qab Qof QhK QY QN QG QbT QIc QKG Qad QKo QjF QbJ QrT QDB Qao QwG Qn5 Qro QDv.
Import QGM ProtectedGlobal QCH.
Import Qkq LowCells QJn.
Import QKj QjL QDE QKt Qaw QK7 QKY QKe QJ9 Qqk QBZ Qul QLd Qc0 Qfq QbC Qat Qay Qfn QaW QKk QcQ QEz Qdr QDu QFV QjH QaD QaT Qbs QyL Qau QK5 QaN QaS QgK QaX QgU QbX Qa7 QK6 Qp8 QKu QyB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example message_floor:YeMw Ybe.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Definition YeNP {F}(start first:state 64 F)lower(lo floor:word 64):=forall w en z out msg,reached sys_body first YhN w ->reached YhN w Ybe en ->Yl en=Yl w ->Ya w(strlit "m")msg ->Ya en(strlit "msg")msg ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->forall p st args pc ls sh,top_reached Ybe en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->YdMH pc(set_locals ls(dec_clock st))a.
Theorem YeNQ input ctxt s0 k first lower(lo floor:word 64)w en z out msg a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start sys_body first ->YeNP start first(lower+1)lo floor ->reached sys_body first YhN w ->reached YhN w Ybe en ->Yl en=Yl w ->Ya w(strlit "m")msg ->Ya en(strlit "msg")msg ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->lower+1<=clock z ->YaK(w2n floor)(globals en) ->w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory z a=memory en a.
Proof.
intros D start U P Sys Core Site Local Link Nm Arg Entry Run Time(h&Hh&FlH&HiH)A1 A2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Entry)as Me;pose proof(Yab _ _ _ D)as B.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Site)as AtW.
destruct(YJs start w msg(lower+1)M B AtW U P ltac:(pose proof(Yay _ _ _ _ Local);pose proof(evaluate_clock _ _ _ _ Run);lia)Nm)as(ptr&Good&Region&Field).
assert(Reg:Ypy en msg)by(eapply Y15;[exact(f_equal(@globals 64 _)Link)|exact Region]).
assert(Fld:Yj en msg 24=panSem.Word ptr)by(change(Yj(Yl en)msg 24=panSem.Word ptr);rewrite Link;exact Field).
destruct(YyV en z _(proj1 Me)Run)as(o&V&H&Fit);unfold ValWord in V;injection V as<-.
rewrite Hh in H;injection H as<-.
assert(Lim:w2n Yy=2952790016)by(vm_compute;reflexivity).
assert(Ss:scratchStart=2952790016)by(vm_compute;reflexivity).
specialize(Fit ltac:(lia)).
apply(YeNO en z h a msg ptr Me Arg Reg Fld Good Run ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)).
intros p st args pc ls sh v u Path Here Enter Ev.
pose proof(YdJg Path)as R;pose proof(path_mapped _ _ _ _ Me R)as Ms.
destruct(YdM1 en st msg ptr p args pc ls sh Me Arg Reg Fld(YeNN input ctxt s0 k _ en msg D Entry)Path Here Enter)as(Pc&Ready&Es).
pose proof(Core w en z h msg Site Local Link Nm Arg Entry Run Time a A1 A2 p st args pc ls sh Path Here Enter)as Resid.
destruct(YdMI start en z h lower msg ptr p st args pc ls sh a M B U P Entry ltac:(lia)Run Arg Reg Fld(YeNN input ctxt s0 k _ en msg D Entry)Path Here Enter Resid)as(Res&ResL&Sites).
apply(YdLm st u args pc ls sh v a(proj1 Ms)Enter);[|exact Ev].
pose proof(YdME en st p _ args pc ls sh Path Here Enter)as Called.
split;[exact Ms|split;[exact Es|split;[lia|split;[exact Res|split;[exact ResL|split;[|split;[|exact(conj Sites Ready)]]]]]]].
2:{ intros site probe xs Av Callee;pose proof(Y6T _ _ _ _ _ Av)as Visit.
pose proof(YdMC _ _ _ _ _ _ _ _ Run(QY.reached_trans _ _ _ _ _ _ Called Visit)Callee)as Strict.
exact(YdM8 start _ pc(lower+1)site probe xs M B U P(QY.reached_trans _ _ _ _ _ _ Entry Called)Visit Callee ltac:(lia)). }
intros q probe Visit.
assert(Ce:code(set_locals ls(dec_clock st))=Yi)by(exact(proj1 Ms)).
destruct(YdM6 _ probe pc q Ce ltac:(rewrite Pc;exact process_open_excluded)Visit)as(kind&b& ->).
pose proof(YdMB _ _ _ _ _ _ _ _ _ Run(QY.reached_trans _ _ _ _ _ _ Called Visit))as Slack.
exact(YdM5 start(set_locals ls(dec_clock st))pc(lower+1)M B U P(QY.reached_trans _ _ _ _ _ _ Entry Called)ltac:(rewrite Pc;exact process_open_excluded)_ probe Visit ltac:(lia)).
Qed.
  Definition YeNR {F}(first:state 64 F)lower lo floor:=forall c y rv msg,reached sys_body first YhN c ->Ya c(strlit "m")msg ->evaluate(YhN,c)=(Some(panSem.Return rv),y) ->lower<=clock y ->forall vs b ls rt v z,extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs ->lookup_code Yi(strlit "process_message_call")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock c))=(Some(panSem.Return v),z) ->YGR first lo floor(set_locals ls(dec_clock c)) ->YGR first lo floor z.
Lemma YeNS:YhN=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfK.
Proof. destruct actual_system_out_bind as(E1&E2);rewrite<-E1;exact E2. Qed.
Theorem YeNT input ctxt s0 k first lower(lo floor:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start sys_body first ->YeNP start first(lower+1)lo floor ->YeNR first(lower+1)lo floor.
Proof.
intros D start U P Sys Core c y rv msg Route Mc RunR Ty vs b ls rt v z Args Look Get I.
pose proof I as(Mi&Bi&Si&Ai).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Mc;rewrite Mc in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(R0:reached YhN c(DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfK)c)by(rewrite<-YeNS;exact(reached_root _ _)).
pose proof RunR as RunD;rewrite YeNS in RunD.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ R0 RunD)as(vs' &b' &ls' &rt' &v' &mid&last&Args' &Look' &Lc&Get' &_&Tail&_&Cl).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs')in Args';cbn[extra.OPT_MMAP eval]in Args';rewrite Mc in Args';injection Args' as<-.
assert(Cc:code c=Yi)by(exact(proj1 Mi)).
unfold lookup_code in Look';rewrite Cc,Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as<- <- <-|discriminate Look'].
rewrite Get in Get';injection Get' as Ev Ez;subst v' mid.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tz:lower+1<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock z)in Le;lia. }
assert(Entry:reached QG.entry_call start Ybe en)by(exact(QY.reached_trans _ _ _ _ _ _ Sys(QY.reached_trans _ _ _ _ _ _ Route Lc))).
destruct message_floor as(C1&C2&C3).
destruct(YyV en z v(proj1 Mi)Get)as(out&Vo&_&_);subst v.
split;[exact(YI _ _ _ _ Get Mi)|split;[rewrite(evaluated_byte_order _ _ _ _ Get);exact Bi|split]].
- apply(YeMs lo floor first en z Si).
intros a A1 A2.
exact(YeNQ input ctxt s0 k first lower lo floor c en z out msg a D U P Sys Core Route Lc eq_refl Mc eq_refl Entry Get Tz Ai A1 A2).
- exact(YhV Ybe en z _ _(proj1 Mi)C1 C2 C3 Ai Get).
Qed.
  Theorem YeNU {F}(x y:state 64 F)lo floor rv:88<=w2n lo ->YGR x lo floor x ->evaluate(YeMv,x)=(Some(panSem.Return rv),y) ->exists c q z msg,q=YbfL/\reached YeMv x q c/\YGR x lo floor c/\ evaluate(q,c)=(Some(panSem.Return rv),z) /\Yl y=Yl z/\Ya c(strlit "m")msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root YeMv x)as At.
assert(Fy:Yl y=Yl y)by reflexivity.
unfold YeMv in At,Run;cbn[Yh guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:YGR x lo floor ?c,Fy:Yl y=Yl ?zz,Wm:Ya ?c(strlit "m")?mm|- _=>exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|exact Wm]]]]]end.
Qed.
  Theorem YeNV {F}(first fin:state 64 F)lower lo floor rv:88<=w2n lo ->YGR first lo floor first ->lower<=clock fin ->YeN4 sys_body first first lo floor fresh_tx_call ->YeNH first lower lo floor ->YeNR first lower lo floor ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->exists before last,reached sys_body first YeH before/\ evaluate(YeH,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\ YGR first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof Run as Run0.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YeMv),first) =(Some(panSem.Return rv),fin))in Run.
destruct(YaE fresh_tx_call _ first fin rv eq_refl Run)as(m1&F1&T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs&b&ls&rt&v&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(YeN6 first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ipre:YGR first lo floor pre)by exact(YeN6 first mid pre lo floor eq_refl I2).
destruct(YeNU pre last lo floor rv Lo88(YeN8 pre lo floor first Ipre)Tail)as(c&q&z&msg& -> &AtQ&Ic&RunQ&Fz&Mc).
pose proof(YeN7 first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
assert(Tz:lower<=clock z).
{ pose proof(YaP _ _ _ _ AtC)as T;rewrite Run0,RunQ in T;cbn[snd]in T;lia. }
destruct actual_system_out_bind as(E1&E2).
assert(AtR:reached sys_body first YhN c)by(rewrite<-E1;exact AtC).
assert(RunR:evaluate(YhN,c)=(Some(panSem.Return rv),z))by(rewrite<-E1;exact RunQ).
rewrite E2 in AtC,RunQ.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2&b2&ls2&rt2&v2&mid2&last2&Args2&Look2&Enter2&Get2&Post2&Tail2&Exit2&Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk c z rv msg AtR Mc RunR Tz vs2 b2 ls2 rt2 v2 mid2 Args2 Look2 Get2(YeN6 first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Ipre2:YGR first lo floor pre2)by exact(YeN6 first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(YaE panLang.Skip YeH pre2 last2 rv eq_refl Tail2)as(u&Sk&T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as<-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.
  Theorem YeNW input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body first ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower+1<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->YGD first bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->88<=w2n lo ->YGR first lo floor first ->YeNP start first(lower+1)lo floor ->exists before last,reached sys_body first YeH before/\ evaluate(YeH,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\ YGR first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 Core.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
assert(Tf:lower+1<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower+1<=clock s).
{ intros s At;pose proof(YaP _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yd5k input ctxt s0 k first fin(lower+1)bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)as(_&_&_&target&_&_&_&_&Tg&_&_&_&_&_&_&TLo&THi&_).
exact(YeNV first fin(lower+1)lo floor rv Lo88 I0 Cut(YeN9 start first(lower+1)lo floor M Base Root U P Time Lo88) (YeNI input ctxt s0 k first(lower+1)bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG Tg ltac:(lia)ltac:(lia)) (YeNT input ctxt s0 k first lower lo floor D U P Root Core)Run).
Qed.
End QLf.
Module QMu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QQ QJ QDB.
Import Qbz Qao QdX Qro Qq7 Qug Qav QDv QGM ProtectedGlobal QCH Qkq Qaq QcP Qn5 QwG.
Import Parameters.
Import alignment.
  Import Qul QK3 QvF QiY QCH Qkq QDv.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section Reached.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqk root=true.
Hypothesis Dr:decls_good Yo3 root=true.
Hypothesis Gs:YsZ Yo3 start.
Hypothesis Es:YMj start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9C g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)YmP)(functions guestAst)=true.
Hypothesis ResA:YdAE W root start.
Hypothesis MSum:YdI5 W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yw1 s base oev ocont rec ev ->Yek(w2n rec)(globals s) ->forall c v m,YdKe s rec c v m ->YdKf(set_locals ls(dec_clock s))m v.
  End Reached.
End QMu.
Module QMv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QQ QJ QDB.
Import Qbz Qao QdX Qro Qq7 Qug Qav QDv QGM ProtectedGlobal QCH Qkq Qaq QcP Qn5 QwG.
Import Parameters.
Import alignment.
  Import Qul QK3 QvF QiY QCH Qkq QDv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qj5 FrameIterationWork.
Section Selector.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqk root=true.
Hypothesis Dr:decls_good Yo3 root=true.
Hypothesis Gs:YsZ Yo3 start.
Hypothesis Es:YMj start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9C g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)YmP)(functions guestAst)=true.
Hypothesis ResA:YdAE W root start.
Hypothesis MSum:YdI5 W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yw1 s base oev ocont rec ev ->Yek(w2n rec)(globals s) ->forall c v m,YdKe s rec c v m ->YdKf(set_locals ls(dec_clock s))m v.
  Definition YeNX(p:prog 64):bool:=match p with|If _(Seq panLang.Skip(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "frame_epilogue") |_=>false end.
Fixpoint sel_callees(p:prog 64):list funname:=match p with|Dec _ _ _ b|While _ b=>sel_callees b|Seq a b|If _ a b=>sel_callees a++sel_callees b|DecCall _ _ g _ b=>g::sel_callees b|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>sel_callees h|_=>[]end|_=>[]end.
Definition YeNY(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition YeNZ:=map(fun it=>(fst it,sel_callees(fst(snd(snd it)))))(functions guestAst).
Fixpoint sel_grow(n:nat)(bad:list funname):=match n with O=>bad|S n=>sel_grow n(bad++map fst(filter(fun it=>negb(YeNY(fst it)bad) &&existsb(fun g=>YeNY g bad)(snd it))YeNZ))end.
      End Selector.
End QMv.
Module QNc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ QrT Qhg QQ QJ Qco QDB.
Import Qbz Qao QdX Qro Qq7 Qug Qav QDv QGM ProtectedGlobal QCH Qkq Qaq QcP Qn5 QwG LowCells QJn Qas.
Import Parameters.
Import Qul QK3 QvF QiY QJn Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section PmReach.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqk root=true.
Hypothesis Dr:decls_good Yo3 root=true.
Hypothesis Gs:YsZ Yo3 start.
Hypothesis Es:YMj start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9C g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)YmP)(functions guestAst)=true.
Hypothesis ResA:YdAE W root start.
Hypothesis MSum:YdI5 W root start.
Hypothesis ResLA:YdAC W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Yfs q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaH s hp fp sp/\YbA hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ynp)u ->exists hp fp sp,YaH u hp fp sp/\YbA hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yw1 s base oev ocont rec ev ->Yek(w2n rec)(globals s) ->forall c v m,YdKe s rec c v m ->YdKf(set_locals ls(dec_clock s))m v.
  End PmReach.
End QNc.
Module QLy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke Qav Qfm QaS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QbH Qcg Qfa QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Certified.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=Yi.
Hypothesis Marks:check_marks[]root=true.
Hypothesis Pure:Yg2 root=true.
Hypothesis No:excludes_site YmN YmT root=true.
Hypothesis Init:YaK low(globals en).
End Certified.
  End QLy.
Module QLr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import Ast.
Import QdX Qkq Qug QHB Qj6 Qj9 QcT SiteTracker.
Open Scope N_scope.
  Fixpoint av_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::r=>if in_wn f then av_closure n seen r else if existsb(fun g=>bool_decide(g=f))seen then av_closure n seen r else av_closure n(f::seen)(callees(YcLu f)++r)end end.
Definition YeNa:=Eval vm_compute in av_closure 20000[] [strlit "process_message"].
Section Sites.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
  Fixpoint site_marks(se:senv)(env ix:renv)(p:prog 64):list bool:=match p with|Seq a b=>site_marks se env ix a++site_marks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>site_marks se env ix a++site_marks se env ix b|While g b=>site_marks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>site_marks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>site_marks((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_marks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>if Yd9J de dv||mark_store(panLang.Store de dv)then[]else[match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end] |StoreByte de _=>[YQG stat env ix de 1] |_=>[]end.
End Sites.
Definition fparams(f:funname):senv:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with|Some(_,(ps,_))=>ps|None=>[]end.
    Inductive bucket:=BCert|BGlobal|BParam|BLocal|BLoad|BOther.
Fixpoint Y9z(e:exp 64):option(bool*varname):=match e with|Var Global g=>Some(true,g) |Var Local x=>Some(false,x) |Op _(a::_)=>Y9z a|_=>None end.
Fixpoint is_load(e:exp 64):bool:=match e with panLang.Load _ _=>true|Op _(a::_)=>is_load a|_=>false end.
Definition classify(ps:senv)(ok:bool)(de:exp 64):bucket:=if ok then BCert else match Y9z de with|Some(true,_)=>BGlobal|Some(false,x)=>if existsb(fun p=>bool_decide(fst p=x))ps then BParam else BLocal|None=>if is_load de then BLoad else BOther end.
Section Buckets.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
Fixpoint site_buckets(ps se:senv)(env ix:renv)(p:prog 64):list bucket:=match p with|Seq a b=>site_buckets ps se env ix a++site_buckets ps se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>site_buckets ps se env ix a++site_buckets ps se env ix b|While g b=>site_buckets ps se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>site_buckets ps((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>site_buckets ps((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_buckets ps(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>if Yd9J de dv||mark_store(panLang.Store de dv)then[]else[classify ps(match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end)de] |StoreByte de _=>[classify ps(YQG stat env ix de 1)de] |_=>[]end.
End Buckets.
Definition YeNb:=List.concat(List.map(fun f=>site_buckets(fparams f)(fparams f)[] [](YcLu f))YeNa).
Definition bcount b:=List.length(List.filter(fun x=>match x,b with|BCert,BCert|BGlobal,BGlobal|BParam,BParam|BLocal,BLocal|BLoad,BLoad|BOther,BOther=>true|_,_=>false end)YeNb).
Definition partition:=Eval vm_compute in(bcount BCert,bcount BGlobal,bcount BParam,bcount BLocal,bcount BLoad,bcount BOther).
End QLr.
Module QLs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 QId.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Ql1 Qul.
Import PlacedSites Qa6 RunInvCont.
Import SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb QcT.
Import SiteTracker QuG QjF QeN.
Import QqW Qj9 Qws QoA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chkw(se:senv)(env ix:renv)(p:prog 64):bool:=match p with|Seq a b=>chkw se env ix a&&chkw se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>chkw se env ix a&&chkw se env ix b|While g b=>chkw se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>chkw((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args&&chkw((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>callok isW wreq spec inS stat env ix f args&&match o with Some(_,Some(_,(key,h)))=>chkw(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>true end|panLang.Store de dv=>if want de dv then match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end else true|StoreByte de dv=>if want de dv then YQG stat env ix de 1 else true|_=>true end.
Definition fcheckw(f:funname):bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) &&chkw ps(env0 spec f)[]bd|None=>false end.
Section WAct.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.
End WAct.
Section WGlobal.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis Root:chkw se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckw f=true.
End WGlobal.
End W.
End QLs.
Module QLN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 QLs QLr.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP.
Import Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Ql1.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qav Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb.
Import QcT SiteTracker QuG QjF QeN.
Import QqW Qj9 Qws QoA Qke Qfm QaS Qc4 QbH Qcg Qfa QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH.
Import Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint shape_eqb(a b:shape):bool:=match a,b with|panLang.One,panLang.One=>true|panLang.Comb l1,panLang.Comb l2=>(fix go l1 l2:=match l1,l2 with[]%list,[]%list=>true|x::xs,y::ys=>shape_eqb x y&&go xs ys|_,_=>false end)l1 l2|_,_=>false end.
Definition YeNc(a b:binop):bool:=match a,b with asm.Add,asm.Add|asm.Sub,asm.Sub|asm.And,asm.And|asm.Or,asm.Or|asm.Xor,asm.Xor=>true|_,_=>false end.
Definition YeNd(a b:cmp):bool:=match a,b with asm.Equal,asm.Equal|asm.Lower,asm.Lower|asm.Less,asm.Less|asm.Test,asm.Test|asm.NotEqual,asm.NotEqual|asm.NotLower,asm.NotLower|asm.NotLess,asm.NotLess|asm.NotTest,asm.NotTest=>true|_,_=>false end.
Definition vk_eqb(a b:varkind):bool:=match a,b with panLang.Local,panLang.Local|panLang.Global,panLang.Global=>true|_,_=>false end.
Fixpoint exp_eqb(a b:exp 64):bool:=match a,b with|panLang.Const w1,panLang.Const w2=>N.eqb(w2n w1)(w2n w2) |Var k1 x1,Var k2 x2=>vk_eqb k1 k2&&bool_decide(x1=x2) |RField i1 e1,RField i2 e2=>N.eqb i1 i2&&exp_eqb e1 e2|panLang.Load s1 e1,panLang.Load s2 e2=>shape_eqb s1 s2&&exp_eqb e1 e2|Load32 e1,Load32 e2=>exp_eqb e1 e2|LoadByte e1,LoadByte e2=>exp_eqb e1 e2|Op o1 l1,Op o2 l2=>YeNc o1 o2&&(fix go l1 l2:=match l1,l2 with[]%list,[]%list=>true|x::xs,y::ys=>exp_eqb x y&&go xs ys|_,_=>false end)l1 l2|Panop panLang.Mul l1,Panop panLang.Mul l2=>(fix go l1 l2:=match l1,l2 with[]%list,[]%list=>true|x::xs,y::ys=>exp_eqb x y&&go xs ys|_,_=>false end)l1 l2|Cmp c1 x1 y1,Cmp c2 x2 y2=>YeNd c1 c2&&exp_eqb x1 x2&&exp_eqb y1 y2|BaseAddr,BaseAddr|TopAddr,TopAddr|BytesInWord,BytesInWord=>true|_,_=>false end.
Section Pairs.
Let stat:renv:=[].
Fixpoint site_pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with|Seq a b=>site_pairs se env ix a++site_pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>site_pairs se env ix a++site_pairs se env ix b|While g b=>site_pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>site_pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>site_pairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>[(de,dv,match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end)] |StoreByte de dv=>[(de,dv,YQG stat env ix de 1)] |_=>[]end.
End Pairs.
Definition same_site(a b:exp 64*exp 64):bool:=exp_eqb(fst a)(fst b) &&exp_eqb(snd a)(snd b).
Definition YeNe(ps:senv)(bd:prog 64):exp 64->exp 64->bool:=let xs:=site_pairs ps[] []bd in fun de dv=>existsb(fun t=>same_site(fst t)(de,dv))xs&&forallb(fun t=>negb(same_site(fst t)(de,dv)) ||snd t)xs.
Definition wantf(f:funname):exp 64->exp 64->bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>YeNe ps bd|None=>fun _ _=>false end.
Definition YeNf(it:funname*(list(varname*shape)*(prog 64*shape))):bool:=let '(f,(ps,(bd,_))):=it in chkw(fun _=>true)(fun _ _=>Some[])(fun _=>[])(fun _=>true)[](YeNe ps bd)ps[] []bd.
Example YeNg:forallb YeNf(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section SiteClass.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=Yi.
Hypothesis Marks:check_marks[]root=true.
Hypothesis Pure:Yg2 root=true.
Hypothesis No:excludes_site YmN YmT root=true.
Hypothesis Init:YaK low(globals en).
End SiteClass.
  End QLN.
Module QMJ.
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
Import alignment.
Import Qj6 QLN Qke.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul.
Import PlacedSites Qa6 RunInvCont.
Import SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5.
Import CoreSites3 Qbb.
Import SiteTracker QuG QjF QeN QqW.
Import Qws QoA QLr Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH.
Import Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section GTL.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F)(L:N).
Hypothesis C:code e=Yi.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
End GTL.
    Import QLr.
  End QMJ.
Module Qx3.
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
Import alignment.
Import Qj6 QFq QhC Qas QG QLr.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QLN Qke QT QN Qa2 QaP Qao Qer QaI.
Import FrameIterationWork QJ Qab Qbs QQ ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH Qkq.
Import LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition cck:=strlit "cur_cont".
Definition YeNh(a:prog 64):bool:=match a with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "frame_open") |_=>false end.
Definition cpost(d:nat)(fl:bool)(a:prog 64):bool:=YeNh a|| (fl&&gk d cck a).
Fixpoint ctr(d:nat)(se:senv)(fl:bool)(p:prog 64):bool:=match p with|Seq a b=>ctr d se fl a&&ctr d se(cpost d fl a)b|If _ a b=>ctr d se fl a&&ctr d se fl b|While _ b=>ctr d se(fl&&gk d cck b)b|Dec y sh _ b=>ctr d((y,sh)::se)fl b|DecCall y sh f _ b=>ctr d((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl&&preserves_key cck d f))b|panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctr d(srem key se)(fl&&preserves_key cck d f)h|_=>true end|panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&&match vsize se dv with Some n=>c+8*n<=?104|None=>false end else true|None=>true end|StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&& (c+1<=?104)else true|None=>true end|_=>true end.
Definition YeNi(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "frame_open") |_=>false end.
Lemma entry_sok {F}(s:state 64 F)f args bd ls rt:code s=Yi ->QJ.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs&Av&Lk&_);unfold lookup_code in Lk;rewrite C in Lk.
unfold params;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in Lk;[injection Lk as<- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQM _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdhC;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(YdhD ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdhE _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQM _ _ Rel);lia.
Qed.
Section CT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YeNi q=true ->mapped s/\Y7 s.
End CT.
    End Qx3.
Module QMK.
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
Import alignment.
Import Qj6 QhC Qas QLr Qx3 Qag QdX.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QLN Qke QT QN QaP Qao Qer QaI.
Import FrameIterationWork QJ Qab Qbs QQ Qag ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import QdX Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH Qkq.
Import LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint writes_g(g:varname)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>writes_g g a||writes_g g b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>writes_g g b|panLang.Call(Some(Some(Global,k),h))_ _=>bool_decide(k=g)||match h with Some(_,(_,b))=>writes_g g b|None=>false end|panLang.Call(Some(_,Some(_,(_,b))))_ _=>writes_g g b|Assign Global k _=>bool_decide(k=g) |_=>false end.
Definition fnames:=map fst(functions guestAst).
Definition inl(l:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(g=f))l.
Fixpoint grow(n:nat)(R:list funname):list funname:=match n with O=>R|S n=>grow n(R++List.filter(fun f=>negb(inl R f) &&existsb(inl R)(callees(YcLu f)))fnames)end.
Definition YeNj:=Eval vm_compute in grow 40(List.filter(fun f=>writes_g cck(YcLu f))fnames).
Definition callowK(f:funname):bool:=negb(inl YeNj f).
  Fixpoint nofall(p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|Seq a b=>nofall a||nofall b|If _ a b=>nofall a&&nofall b|_=>false end.
Definition dest_ok(dst:option(varkind*varname)):bool:=match dst with Some(Global,k)=>negb(bool_decide(k=cck)) |_=>true end.
Definition YeNk(a:prog 64):bool:=match a with panLang.Call(Some(dst,Some(_,(_,h))))f _=>callowK f&&nofall h&&dest_ok dst|_=>false end.
Fixpoint kk(p:prog 64):bool:=keeps_key cck callowK p||YeNk p||match p with|Seq a b=>kk a&&kk b|If _ a b=>kk a&&kk b|Dec _ _ _ b=>kk b|DecCall _ _ f _ b=>callowK f&&kk b|_=>false end.
Definition kpost(fl:bool)(a:prog 64):bool:=YeNh a|| (fl&&kk a).
Fixpoint ctk(se:senv)(fl:bool)(p:prog 64):bool:=match p with|Seq a b=>ctk se fl a&&ctk se(kpost fl a)b|If _ a b=>ctk se fl a&&ctk se fl b|While _ b=>ctk se(fl&&keeps_key cck callowK b)b|Dec y sh _ b=>ctk((y,sh)::se)fl b|DecCall y sh f _ b=>ctk((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl&&callowK f))b|panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctk(srem key se)(fl&&callowK f)h|_=>true end|panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&&match vsize se dv with Some n=>c+8*n<=?104|None=>false end else true|None=>true end|StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&& (c+1<=?104)else true|None=>true end|_=>true end.
Section CK.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YeNi q=true ->mapped s/\Y7 s.
End CK.
  End QMK.
Module QNd.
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
Import alignment.
Import Qj6 QhC Qas QLr Qx3 Qag QMK.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QLN Qke QT QN QaP Qao Qer QaI.
Import FrameIterationWork QJ Qab Qbs QQ Qag ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH Qkq.
Import LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint ctkn(se:senv)(fl:bool)(p:prog 64):bool:=match p with|Seq a b=>ctkn se fl a&&ctkn se(kpost fl a)b|If _ a b=>ctkn se fl a&&ctkn se fl b|While _ b=>ctkn se(fl&&keeps_key cck callowK b)b|Dec y sh _ b=>ctkn((y,sh)::se)fl b|DecCall y sh f _ b=>(negb(bool_decide(f=strlit "frame_start")) ||fl) &&ctkn((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl&&callowK f))b|panLang.Call o f _=>(negb(bool_decide(f=strlit "frame_start")) ||fl) &&match o with Some(_,Some(_,(key,h)))=>ctkn(srem key se)(fl&&callowK f)h|_=>true end|panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&&match vsize se dv with Some n=>c+8*n<=?104|None=>false end else true|None=>true end|StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&& (c+1<=?104)else true|None=>true end|_=>true end.
Section CKN.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YeNi q=true ->mapped s/\Y7 s.
End CKN.
  End QNd.
Module QNj.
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
Import alignment.
Import Qj6 QhC Qas QLr Qx3 Qag QMK.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QLN Qke QT QN QaP Qao Qer QaI.
Import FrameIterationWork QJ Qab Qbs QQ Qag ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH Qkq.
Import LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QK3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition fexc:=strlit "frame_exception".
        Fixpoint ctkr(r:funname)(se:senv)(fl:bool)(p:prog 64):bool:=match p with|Seq a b=>ctkr r se fl a&&ctkr r se(kpost fl a)b|If _ a b=>ctkr r se fl a&&ctkr r se fl b|While _ b=>ctkr r se(fl&&keeps_key cck callowK b)b|Dec y sh _ b=>ctkr r((y,sh)::se)fl b|DecCall y sh f _ b=>(negb(bool_decide(f=r)) ||fl) &&ctkr r((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl&&callowK f))b|panLang.Call o f _=>(negb(bool_decide(f=r)) ||fl) &&match o with Some(_,Some(_,(key,h)))=>ctkr r(srem key se)(fl&&callowK f)h|_=>true end|panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&&match vsize se dv with Some n=>c+8*n<=?104|None=>false end else true|None=>true end|StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl&& (c+1<=?104)else true|None=>true end|_=>true end.
Section CKR.
Context {F:Type}(fr:funname)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YeNi q=true ->mapped s/\Y7 s.
End CKR.
Section Act.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis C:code en=Yi.
Hypothesis HOall:forall q0 t,reached root en q0 t ->YeNi q0=true ->mapped t/\Y7 t.
          End Act.
End QNj.
Module QjZ.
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
Import alignment.
Import Qj6 QhC Qav QG QLr QdX.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QLN Qke QT QN Qbz QaP Qao Qer QaI.
Import FrameIterationWork QJ Qab Qbs QQ ProtectedGlobal.
Import Qaq.
Import Qul PlacedSites QcP Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QvF QiY.
Import QdX Qro HandlerFam3 CoreSites2.
Import Qug Qq7 Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH Qkq.
Import LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QK3 QNj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint has_fexc(p:prog 64):bool:=match p with|Seq a b|If _ a b=>has_fexc a||has_fexc b|While _ b|Dec _ _ _ b=>has_fexc b|DecCall _ _ f _ b=>bool_decide(f=fexc) ||has_fexc b|panLang.Call o f _=>bool_decide(f=fexc) ||match o with Some(_,Some(_,(_,h)))=>has_fexc h|_=>false end|_=>false end.
Lemma YmB {F} y sh ex b(e:state 64 F)q x:lreach(Dec y sh ex b)e q x -> (q=Dec y sh ex b/\x=e) \/exists v,eval e ex=Some v/\sh=shape_of v/\lreach b(set_var y v e)q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(v&Ev&Sh&A)].
- inversion L;subst;right;eexists;split;[eassumption|split;[first[eassumption|reflexivity]|apply lr0]].
- right;exists v;split;[exact Ev|split;[exact Sh|exact(lrs _ _ _ _ _ _ A L)]].
Qed.
Lemma Yew {F} a b(e:state 64 F)q x:lreach(Seq a b)e q x -> (q=Seq a b/\x=e) \/lreach a e q x \/exists u,evaluate(a,e)=(None,u) /\lreach b u q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|[A|(w&Ew&A)]].
- inversion L;subst;[right;left;apply lr0|right;right;eexists;split;[eassumption|apply lr0]].
- right;left;exact(lrs _ _ _ _ _ _ A L).
- right;right;exists w;split;[exact Ew|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma YFn {F} g a b(e:state 64 F)q x:lreach(If g a b)e q x -> (q=If g a b/\x=e) \/exists w,eval e g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)e q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(w&G&A)].
- inversion L;subst;right;eexists;split;[eassumption|apply lr0].
- right;exists w;split;[exact G|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma YeNl {F} o f args(e:state 64 F)q x:lreach(panLang.Call o f args)e q x -> (q=panLang.Call o f args/\x=e) \/exists dst tag key h body ls rt exn u sh,o=Some(dst,Some(tag,(key,h))) /\entry_call e f args body ls rt/\ evaluate(body,set_locals ls(dec_clock e))=(Some(Exception tag exn),u) /\FLOOKUP(eshapes e)tag=Some sh/\shape_of exn=sh/\ is_valid_value e Local key exn=true/\lreach h(set_var key exn(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(dst&tag&key&h&body&ls&rt&exn&u0&sh&Eo&En&Bb&Sp&Sx&Vv&A)].
- inversion L;subst;right;do 10 eexists;split;[reflexivity|].
do 5(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists dst,tag,key,h,body,ls,rt,exn,u0,sh;do 6(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Inductive witer {F}(g:exp 64)(p:prog 64)(e:state 64 F):state 64 F->Prop:= |wi0:witer g p e e|wi1 w wv r u:witer g p e w ->eval w g=Some(ValWord wv) ->wv<>n2w 0 ->clock w<>0 ->evaluate(p,dec_clock w)=(r,u) ->(r=None \/r=Some Continue) ->witer g p e u.
Lemma YeNm {F} g p(e:state 64 F)q x:lreach(While g p)e q x ->exists w,witer g p e w/\ ((q=While g p/\x=w) \/exists wv,eval w g=Some(ValWord wv) /\wv<>n2w 0/\clock w<>0/\lreach p(dec_clock w)q x).
Proof.
induction 1 as[|p0 s q u R IH L];[exists e;split;[apply wi0|left;split;reflexivity]|].
destruct IH as(w&Wi& [[-> ->]|(wv&G&Nz&Ck&A)]).
- inversion L;subst.
+eexists;split;[exact Wi|right;eexists;split;[eassumption|split;[eassumption|split;[eassumption|apply lr0]]]].
+eexists;split;[eapply wi1;eassumption|left;split;reflexivity].
- exists w;split;[exact Wi|right;exists wv;split;[exact G|split;[exact Nz|split;[exact Ck|exact(lrs _ _ _ _ _ _ A L)]]]].
Qed.
Section RH.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqk root=true.
Hypothesis Dr:decls_good Yo3 root=true.
Hypothesis Gs:YsZ Yo3 start.
Hypothesis Es:YMj start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9C g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)YmP)(functions guestAst)=true.
Hypothesis ResA:YdAE W root start.
Hypothesis MSum:YdI5 W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yw1 s base oev ocont rec ev ->Yek(w2n rec)(globals s) ->forall c v m,YdKe s rec c v m ->YdKf(set_locals ls(dec_clock s))m v.
    Definition dinv(q:prog 64)(x:state 64 F):=has_fexc q=false \/exists ph,disp_ok ph q=true/\(ph=Off ->YIo base oev ocont x).
      End RH.
End QjZ.
Module QNk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ QrT Qhg QQ QJ Qco QDB.
Import Qbz Qao QdX Qro Qq7 Qug Qav QDv QGM ProtectedGlobal QCH Qkq Qaq QcP Qn5 QwG LowCells QJn Qas.
Import Parameters.
Import Qul QK3 QvF QiY QJn Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section PmEntry.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqk root=true.
Hypothesis Dr:decls_good Yo3 root=true.
Hypothesis Gs:YsZ Yo3 start.
Hypothesis Es:YMj start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9C g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)YmP)(functions guestAst)=true.
Hypothesis ResA:YdAE W root start.
Hypothesis MSum:YdI5 W root start.
Hypothesis ResLA:YdAC W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Yfs q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaH s hp fp sp/\YbA hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ynp)u ->exists hp fp sp,YaH u hp fp sp/\YbA hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yw1 s base oev ocont rec ev ->Yek(w2n rec)(globals s) ->forall c v m,YdKe s rec c v m ->YdKf(set_locals ls(dec_clock s))m v.
Ltac feed H:=repeat lazymatch type of H with|forall _:word 64,_=>fail|forall _:funname->bool,_=>specialize(H W) |forall _:_,_=>specialize(H ltac:(assumption))end.
  End PmEntry.
End QNk.
Module Qkz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ QrT Qhg QQ QJ Qco QDB.
Import Qbz Qao QdX Qro Qq7 Qug Qav QDv QGM ProtectedGlobal QCH Qkq Qaq QcP Qn5 QwG LowCells QJn Qas.
Import Parameters.
Import Qul QK3 QvF QiY QJn Qav QjZ.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qj6 QhC QG QLr QLN Qke QaP.
Import Qer QaI FrameIterationWork Qab Qbs.
Import PlacedSites.
Import Qa6 RunInvCont SiteEm.
Import QiQ Qo0.
Import HandlerFam3 CoreSites2 CoreSites3 Qbb.
Import SiteTracker QuG.
Import QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Fixpoint hasc(r:funname)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>hasc r a||hasc r b|While _ b|Dec _ _ _ b=>hasc r b|DecCall _ _ f _ b=>bool_decide(f=r) ||hasc r b|panLang.Call o f _=>bool_decide(f=r) ||match o with Some(_,Some(_,(_,h)))=>hasc r h|_=>false end|_=>false end.
Lemma YeNn {F} r p(s:state 64 F)q u:lchild p s q u ->hasc r q=true ->hasc r p=true.
Proof.
destruct 1;cbn[hasc];intros Hq;first[exact Hq|rewrite Hq;reflexivity|rewrite Hq;apply orb_true_r|destruct(negb _);rewrite Hq;[reflexivity|apply orb_true_r]].
Qed.
Lemma YeNo {F} r root(e:state 64 F)q x:lreach root e q x ->hasc r q=true ->hasc r root=true.
Proof. induction 1 as[|p s q u R IH L];[auto|intros Hq;exact(IH(YeNn r p s q u L Hq))]. Qed.
Lemma YeNp r q args:YN q r args ->hasc r q=true.
Proof.
intros H;destruct q;cbn[YN]in H;try contradiction;destruct H as[->_];cbn[hasc];rewrite bool_decide_eq_true_2 by reflexivity;reflexivity.
Qed.
Lemma Ygf {F} r p(e x:state 64 F)q args:lreach p e q x ->YN q r args ->hasc r p=false ->False.
Proof. intros L Hq N;rewrite(YeNo r p e q x L(YeNp r q args Hq))in N;discriminate N. Qed.
Lemma Yf9 {F} k sh f args b(e:state 64 F)q x:lreach(DecCall k sh f args b)e q x -> (q=DecCall k sh f args b/\x=e) \/exists body ls rt val u,QJ.entry_call e f args body ls rt/\ evaluate(body,set_locals ls(dec_clock e))=(Some(panSem.Return val),u) /\shape_of val=sh/\shape_of val=rt/\ lreach b(set_var k val(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(body&ls&rt&val&u0&En&Bb&S1&S2&A)].
- inversion L;subst;right;do 5 eexists;do 4(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists body,ls,rt,val,u0;do 4(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Lemma Y5Z {F}(y y':state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,y)=(None,y') ->exists pc ls sh v u,QJ.entry_call y f args pc ls sh/\evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),u) /\ shape_of v=sh/\y'=set_locals(locals y)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock y=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[o u]eqn:B.
destruct o as[[| | | |v|tag exn|event]|];try discriminate E.
destruct(negb _)eqn:Sh in E;[discriminate E|];apply Bool.negb_false_iff,bool_decide_spec in Sh.
injection E as<-;exists pc,ls,sh,v,u;split;[exists vs;auto|split;[exact B|split;[first[exact Sh|exact(eq_sym Sh)]|reflexivity]]].
Qed.
Section PmFexc.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqk root=true.
Hypothesis Dr:decls_good Yo3 root=true.
Hypothesis Gs:YsZ Yo3 start.
Hypothesis Es:YMj start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9C g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)YmP)(functions guestAst)=true.
Hypothesis ResA:YdAE W root start.
Hypothesis MSum:YdI5 W root start.
Hypothesis ResLA:YdAC W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->QJ.entry_call s g args q ls rt ->forall a,low a ->Yfs q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaH s hp fp sp/\YbA hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ynp)u ->exists hp fp sp,YaH u hp fp sp/\YbA hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->QJ.entry_call s(strlit "start_child")args pc ls sh ->Yw1 s base oev ocont rec ev ->Yek(w2n rec)(globals s) ->forall c v m,YdKe s rec c v m ->YdKf(set_locals ls(dec_clock s))m v.
Ltac feed H:=repeat lazymatch type of H with|forall _:word 64,_=>fail|forall _:funname->bool,_=>specialize(H W) |forall _:_,_=>specialize(H ltac:(assumption))end.
Lemma skip_run(y:state 64 F):evaluate(panLang.Skip,y)=(None,y).
Proof. rewrite evaluate_eqn;reflexivity. Qed.
      End PmFexc.
End Qkz.
Module QNE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ QrT QJ QDB.
Import Qao Qro Qav QDv QGM ProtectedGlobal QCH Qkq Qn5 QwG LowCells QJn.
Import Parameters.
Import Qul QK3 QiY QJn.
Import QMv Qav QNk FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Definition YeNq:=strlit "process_message".
Definition YeNr f:=negb(bool_decide(f=strlit "run_frames")).
  Definition YeNs(it:funname*(list(varname*shape)*(prog 64*shape))):bool:=bool_decide(fst it=YeNq) ||negb(YeNr(fst it)) ||excludes_site YeNX YeNr(fst(snd(snd it))).
Strategy opaque[YeNs].
Local Transparent Yi.
Local Opaque Yi.
        End QNE.
Module Qhq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ QrT QJ Qaf QDB.
Import Qao Qro QDv QGM ProtectedGlobal QCH Qkq Qn5 QwG LowCells QJn.
Import Parameters.
Import Qul QK3 QiY QJn QjZ.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qj6 QhC QG QLr QLN Qke QaP.
Import Qer QaI FrameIterationWork Qab Qbs.
Import PlacedSites.
Import Qa6 RunInvCont SiteEm.
Import QiQ Qo0.
Import HandlerFam3 CoreSites2 CoreSites3 Qbb.
Import SiteTracker QuG.
Import QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Transparent Yi.
Lemma entry_in {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->exists ps sh,List.In(f,(ps,(b,sh)))(functions guestAst).
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[b' sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _ _.
exists ps,sh;unfold Yi in D;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate D];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;exact H.
Qed.
Local Opaque Yi.
  Lemma lookup_body {F}(s:state 64 F)f args b ls rt ps bb sh:code s=Yi ->QJ.entry_call s f args b ls rt ->FLOOKUP Yi f=Some(ps,(bb,sh)) ->b=bb.
Proof.
intros C(vs&_&L&_)Lk;unfold lookup_code in L;rewrite C,Lk in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
Lemma YeNt:exists ps,FLOOKUP Yi(strlit "frame_start")=Some(ps,(Yh guestFn_frame_start,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma Yhh {F}(e:state 64 F)p q u:code e=Yi ->reached p e q u ->code u=Yi.
Proof. intros C R;exact(YJ _ _ C _ _ R). Qed.
End Qhq.
Module QMB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 QId QLs QLN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QLr QT QN.
Import QaP Qao Qer QaI FrameIterationWork QJ.
Import Qab Qbs ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qav Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qke Qfm QaS Qc4 QbH Qcg Qfa QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Param.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable want:exp 64->exp 64->bool.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(pc:prog 64)(e:state 64 F).
Hypothesis C:code en=Yi.
Hypothesis Marks:check_marks[]root=true.
Hypothesis Pure:Yg2 root=true.
Hypothesis No:excludes_site YmN YmT root=true.
Hypothesis Init:YaK low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS[]want se0 en0[]pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okLo low en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS[]want f=true.
End Param.
End QMB.
Module QNe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 QLN QMB QLr.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QLr QT QN.
Import QaP Qao Qer QaI FrameIterationWork QJ.
Import Qab Qbs ProtectedGlobal.
Import Ql1 Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import QdX Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb.
Import QcT SiteTracker QuG QjF.
Import QeN QqW Qj9 Qws QoA Qke Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YeNu:list(funname*list(nat*N)):=[(strlit "p256_set_affine", [(0%nat,96)]); (strlit "p256_ec_add_affine", [(0%nat,96)]); (strlit "p256_ec_double", [(0%nat,96)]); (strlit "p256_set_infinity", [(0%nat,96)]); (strlit "p256_ec_mul2", [(0%nat,96)]); (strlit "iso_map_g1", [(0%nat,144)]); (strlit "swu_g1", [(0%nat,144)]); (strlit "bls_pairing_exec", [(2%nat,32)]); (strlit "g2_decode", [(1%nat,288)]); (strlit "bls_fp_decode64", [(1%nat,48)]); (strlit "g1_decode", [(1%nat,144)]); (strlit "fp12_exp_x", [(0%nat,576)]); (strlit "fp2_conj", [(0%nat,96)]); (strlit "fp12_frob", [(0%nat,576)]); (strlit "fp12_inv", [(0%nat,576)]); (strlit "fp6_neg", [(0%nat,288)]); (strlit "fp12_conj", [(0%nat,576)]); (strlit "fp2_scale", [(0%nat,96)]); (strlit "pair_doubling_step", [(1%nat,192)]); (strlit "fp2_mul_xi", [(0%nat,96)]); (strlit "pair_miller_loop", [(0%nat,576)]); (strlit "fp2_inv", [(0%nat,96)]); (strlit "g1_normalize", [(0%nat,96)]); (strlit "fp6_set_one", [(0%nat,96)]); (strlit "fp12_set_one", [(0%nat,96)]); (strlit "fp2_neg", [(0%nat,96)]); (strlit "g2_neg", [(0%nat,192)]); (strlit "g2_add", [(0%nat,192)]); (strlit "g2_set_inf", [(0%nat,192)]); (strlit "kzg_neg_scalar", [(1%nat,32)]); (strlit "fp2_set_one", [(0%nat,96)]); (strlit "g1_add", [(0%nat,144)]); (strlit "g1_double", [(0%nat,144)]); (strlit "kzg_decompress_g1", [(1%nat,144)]); (strlit "g1_set_inf", [(0%nat,144)]); (strlit "kzg_load_g1", [(1%nat,144)]); (strlit "kzg_point_evaluation_exec", [(1%nat,31)]); (strlit "fq12_cast", [(0%nat,800)]); (strlit "bn254_parse_g2", [(1%nat,192)]); (strlit "bn254_parse_g1", [(1%nat,96)]); (strlit "decode_account_from_leaf", [(2%nat,8)]); (strlit "ec_to_affine", [(0%nat,96)]); (strlit "ec_double", [(0%nat,96)]); (strlit "ec_add_affine", [(0%nat,96)]); (strlit "ec_set_infinity", [(0%nat,96)]); (strlit "ec_mul2", [(0%nat,96)]); (strlit "ec_set_affine", [(0%nat,96)]); (strlit "secp256k1_decompress_r", [(2%nat,96)]); (strlit "keccak256", [(2%nat,32)]); (strlit "process_message", [(0%nat,56)])].
Fixpoint slook(sm:list(funname*list(nat*N)))(f:funname):list(nat*N):=match sm with[]=>[] |(g,l)::r=>if bool_decide(g=f)then l else slook r f end.
Definition pspec(f:funname):list(nat*N):=slook YeNu f.
Definition YeNv:=Eval vm_compute in call_closure 20000[] [strlit "process_message"].
  Section Pairs.
Let stat:renv:=[].
Fixpoint spairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with|Seq a b=>spairs se env ix a++spairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>spairs se env ix a++spairs se env ix b|While g b=>spairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>spairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>spairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>spairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>[(de,dv,match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end)] |StoreByte de dv=>[(de,dv,YQG stat env ix de 1)] |_=>[]end.
End Pairs.
Definition YeNw(f:funname):list(exp 64*exp 64*bool):=match FLOOKUP Yi f with|Some(ps,(bd,_))=>spairs ps(env0 pspec f)[]bd|None=>[]end.
Definition all_pairs:=Eval vm_compute in List.concat(map YeNw YeNv).
    End QNe.
Module QLW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QcB QaI QG.
Import asm.
Import panLang.
Import QhK QaV QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QIc.
Open Scope N_scope.
Import Qj6 QbN Qc4.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Opaque guestAst Yi evaluate.
Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=excludes_site(Yij mark(Yjr mark))(fun _=>true)root&&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F)q: (exists f ps rt,FLOOKUP Yi f=Some(ps,(root,rt))) ->YqB mark parent ->root_ok root mark=true ->code start=Yi ->reached root start q s ->mark q=true ->exists x,reached root start parent x/\child_run parent x q s.
Proof.
intros(rootName&ps&rootRt&Fn)((D&P) &Only&_&_)Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Initial&Off);apply negb_true_iff in Off.
destruct(Ygd mark _ _ D P root start s q C Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C R Matched)as I.
assert(J:List.In p(YeI(Yjr mark)QG.entry_call)).
{ unfold YeI in*;apply List.in_or_app;right;apply List.in_app_iff in I as[A|A];[exact(YbN5 _ _ _ _ _ Fn p A)|exact A]. }
rewrite Only in J;clear I;rename J into I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(YLK rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F): (exists f ps rt,FLOOKUP Yi f=Some(ps,(root,rt))) ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=Yi ->reached root start goal last ->exists entry,reached root start body entry/\follows_route ds body entry goal last.
Proof.
intro Fn;revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route route_root_ok]in H,Ro;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail);apply andb_true_iff in Ro as(Ro1&Ro2).
destruct(IH b Tail Ro2 C R)as(u&At&Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Fn Parents Ro1 C At(YbQh _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Local Opaque guestAst Yi evaluate.
End QLW.
Module Qayd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QjF QbJ QrT QJ QDB.
Import Qao Qro Qq7 Qug QDv QGM ProtectedGlobal QCH Qkq Qn5 QwG LowCells QJn.
Import Parameters.
Import Qul QK3 QiY QJn.
Open Scope N_scope.
Import Qug QDv Qul Qkq Qao Qn5.
Import alignment.
Import lemmas.
Local Opaque evaluate Yi.
  Lemma YeNx(w:word 64):w2n(byte_align w)<=w2n w.
Proof.
unfold byte_align;rewrite w2n_align;change(w2n w/8*8<=w2n w).
pose proof(N.mul_div_le(w2n w)8 ltac:(lia));lia.
Qed.
Section Sites.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F).
Hypothesis C0:code start=Yi.
Hypothesis Dr:decls_good Yo3 root=true.
Hypothesis Gs:YsZ Yo3 start.
Hypothesis Es:YMj start.
End Sites.
End Qayd.
Module QML.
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
Import alignment.
Import Qj6.
Import lemmas.
Import list.
Import alist.
Import SourceSemantics.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5.
Import CoreSites3 Qbb.
Import SiteTracker QuG QjF QeN QqW.
Import Qws QoA QbJ QrT QDB QwG QDv.
Import QGM QCH Qkq LowCells.
Import QJn QK3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition avoids(P:word 64->Prop)(p c:N):=forall a,P a ->w2n a+8<=p \/p+c<=w2n a.
Definition okAv {F}(P:word 64->Prop)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->avoids P(w2n p)c.
Definition okGAv {F}(P:word 64->Prop)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->avoids P(w2n p)c.
Section AvW.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Section AvAct.
Context {F:Type}(H L:N)(P:word 64->Prop)(b:prog 64)(e:state 64 F).
Hypothesis PL:forall a,P a ->w2n a+8<=L.
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGAv P stat s.
End AvAct.
End AvW.
End QML.
Module QMM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 QId QLs QLN QMB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QLr QT QN.
Import QaP Qao Qer QaI FrameIterationWork QJ.
Import Qab Qbs ProtectedGlobal.
Import Qaq.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qav Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qke Qfm QaS Qc4 QbH QG Qcg Qfa QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section ParamF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Inductive actf:funname->prog 64->state 64 F->prog 64->state 64 F->Prop:= |af0 q u:lreach pc e q u ->actf f0 pc e q u|af1 g b0 e0 p s f args bd ls rt q u:actf g b0 e0 p s ->YN p f args ->QJ.entry_call s f args bd ls rt ->lreach bd(set_locals ls(dec_clock s))q u ->actf f bd(set_locals ls(dec_clock s))q u.
Hypothesis C:code en=Yi.
Hypothesis Marks:check_marks[]root=true.
Hypothesis Pure:Yg2 root=true.
Hypothesis No:excludes_site YmN YmT root=true.
Hypothesis Init:YaK low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS[](wantf f0)se0 en0[]pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okLo low en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS[](wantf f)f=true.
End ParamF.
End QMM.
Module QM6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 QLs QLN QMB QMM QML.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QLr QT QN.
Import QaP Qao Qer QaI FrameIterationWork QJ.
Import Qab Qbs ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qav Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qke Qfm QaS Qc4 QbH Qcg Qfa QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section AvoidF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Variable stat:renv.
Variable P:word 64->Prop.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Hypothesis PLow:forall a,P a ->w2n a+8<=low.
Hypothesis HGall:forall q(u:state 64 F),reached pc e q u ->okG scratchStart stat u.
Hypothesis HGav:forall q(u:state 64 F),reached pc e q u ->okGAv P stat u.
Hypothesis C:code en=Yi.
Hypothesis Marks:check_marks[]root=true.
Hypothesis Pure:Yg2 root=true.
Hypothesis No:excludes_site YmN YmT root=true.
Hypothesis Init:YaK low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS stat(wantf f0)se0 en0[]pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okAv P en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS stat(wantf f)f=true.
End AvoidF.
End QM6.
Module QNf.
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
Import alignment.
Import Qj6 QLN QMB QMM QLr QNe QM6.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP.
Import Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Ql1.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb.
Import QcT SiteTracker QuG QjF QeN.
Import QqW Qj9 Qws QoA Qke Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH.
Import Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition gstat:renv:=[(strlit "keccak_pad",136);(strlit "sha_pad",128);(strlit "rmd_tab",160);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128);(strlit "bs",80)].
Definition YeNy:list(funname*list(nat*N)):=[(strlit "p256_set_affine", [(0%nat,96)]); (strlit "p256_ec_add_affine", [(0%nat,96)]); (strlit "p256_ec_double", [(0%nat,96)]); (strlit "p256_set_infinity", [(0%nat,96)]); (strlit "p256_ec_mul2", [(0%nat,96)]); (strlit "iso_map_g1", [(0%nat,144)]); (strlit "swu_g1", [(0%nat,144)]); (strlit "bls_pairing_exec", [(2%nat,32)]); (strlit "g2_decode", [(1%nat,288)]); (strlit "bls_fp_decode64", [(1%nat,48)]); (strlit "g1_decode", [(1%nat,144)]); (strlit "fp12_exp_x", [(0%nat,576)]); (strlit "fp2_conj", [(0%nat,96)]); (strlit "fp12_frob", [(0%nat,576)]); (strlit "fp12_inv", [(0%nat,576)]); (strlit "fp6_neg", [(0%nat,288)]); (strlit "fp12_conj", [(0%nat,576)]); (strlit "fp2_scale", [(0%nat,96)]); (strlit "pair_doubling_step", [(1%nat,192)]); (strlit "fp2_mul_xi", [(0%nat,96)]); (strlit "pair_miller_loop", [(0%nat,576)]); (strlit "fp2_inv", [(0%nat,96)]); (strlit "g1_normalize", [(0%nat,96)]); (strlit "fp6_set_one", [(0%nat,96)]); (strlit "fp12_set_one", [(0%nat,96)]); (strlit "fp2_neg", [(0%nat,96)]); (strlit "g2_neg", [(0%nat,192)]); (strlit "g2_add", [(0%nat,192)]); (strlit "g2_set_inf", [(0%nat,192)]); (strlit "kzg_neg_scalar", [(1%nat,32)]); (strlit "fp2_set_one", [(0%nat,96)]); (strlit "g1_add", [(0%nat,144)]); (strlit "g1_double", [(0%nat,144)]); (strlit "kzg_decompress_g1", [(1%nat,144)]); (strlit "g1_set_inf", [(0%nat,144)]); (strlit "kzg_load_g1", [(1%nat,144)]); (strlit "kzg_point_evaluation_exec", [(1%nat,31)]); (strlit "fq12_cast", [(0%nat,800)]); (strlit "bn254_parse_g2", [(1%nat,192)]); (strlit "bn254_parse_g1", [(1%nat,96)]); (strlit "ripemd160_block", [(0%nat,40)]); (strlit "decode_account_from_leaf", [(2%nat,8)]); (strlit "ec_to_affine", [(0%nat,96)]); (strlit "ec_double", [(0%nat,96)]); (strlit "ec_add_affine", [(0%nat,96)]); (strlit "ec_set_infinity", [(0%nat,96)]); (strlit "ec_mul2", [(0%nat,96)]); (strlit "ec_set_affine", [(0%nat,96)]); (strlit "secp256k1_decompress_r", [(2%nat,96)]); (strlit "keccak256", [(2%nat,32)]); (strlit "process_message", [(0%nat,56)])].
Definition gspec(f:funname):list(nat*N):=slook YeNy f.
Section GPairs.
Let stat:=gstat.
Fixpoint gpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with|Seq a b=>gpairs se env ix a++gpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>gpairs se env ix a++gpairs se env ix b|While g b=>gpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>gpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>gpairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>gpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>[(de,dv,match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end)] |StoreByte de dv=>[(de,dv,YQG stat env ix de 1)] |_=>[]end.
End GPairs.
    End QNf.
Module QNq.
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
Import alignment.
Import Qj6 QLN QMB QMM QLr QNe QM6 QNf.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP.
Import Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Ql1.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb.
Import QcT SiteTracker QuG QjF QeN.
Import QqW Qj9 Qws QoA Qke Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH.
Import Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition kstat:renv:=[(strlit "keccak_pad",136);(strlit "sha_pad",128);(strlit "bs",80)].
Section KPairs.
Let stat:=kstat.
Fixpoint kpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with|Seq a b=>kpairs se env ix a++kpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>kpairs se env ix a++kpairs se env ix b|While g b=>kpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>kpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>kpairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>kpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>[(de,dv,match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end)] |StoreByte de dv=>[(de,dv,YQG stat env ix de 1)] |_=>[]end.
End KPairs.
      End QNq.
Module QNr.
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
Import alignment.
Import Qj6 QML QMM QM6.
Import lemmas.
Import list.
Import alist.
Import SourceSemantics.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Ql1 Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx Qn5.
Import CoreSites3 Qbb QcT.
Import SiteTracker QuG QjF QeN QqW.
Import Qj9 Qws QoA QbJ QrT QDB QwG QDv.
Import QGM QCH Qkq LowCells.
Import QJn QK3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition cbdc3(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")||bool_decide(f=strlit "scratch_alloc")then match args with[a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end|_=>e' end else e'.
Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chks(se:senv)(env ix:renv)(p:prog 64):bool:=match p with|Seq a b=>chks se env ix a&&chks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>chks se env ix a&&chks se env ix b|While g b=>chks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>chks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args&&chks((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>callok isW wreq spec inS stat env ix f args&&match o with Some(_,Some(_,(key,h)))=>chks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>true end|panLang.Store de dv=>if want de dv then match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end else true|StoreByte de dv=>if want de dv then YQG stat env ix de 1 else true|_=>true end.
Definition fchecks(f:funname):bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) &&chks ps(env0 spec f)[]bd|None=>false end.
Section AvAct.
Context {F:Type}(H L:N)(P:word 64->Prop)(b:prog 64)(e:state 64 F).
Hypothesis PL:forall a,P a ->w2n a+8<=L.
Hypothesis PLs:forall a,P a ->w2n a+8<=scratchStart.
Hypothesis HE:scratchEnd<=H.
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis HSc:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "scratch_alloc")args tl)s ->exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ scratchStart<=w2n fp/\w2n fp<=w2n sp/\w2n sp<=scratchEnd.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGAv P stat s.
End AvAct.
End W.
End QNr.
Module QNF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 QLN QMB QMM QML QM6 QNr.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QLr QT QN.
Import QaP Qao Qer QaI FrameIterationWork QJ.
Import Qab Qbs ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qav Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qke Qfm QaS Qc4 QbH Qcg Qfa QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section ScratchF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Variable stat:renv.
Variable P:word 64->Prop.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Hypothesis PLow:forall a,P a ->w2n a+8<=low.
Hypothesis PLs:forall a,P a ->w2n a+8<=scratchStart.
Hypothesis HSall:forall y sh args tl(s:state 64 F),reached pc e(DecCall y sh(strlit "scratch_alloc")args tl)s ->exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ scratchStart<=w2n fp/\w2n fp<=w2n sp/\w2n sp<=scratchEnd.
Hypothesis HGall:forall q(u:state 64 F),reached pc e q u ->okG scratchEnd stat u.
Hypothesis HGav:forall q(u:state 64 F),reached pc e q u ->okGAv P stat u.
Hypothesis C:code en=Yi.
Hypothesis Marks:check_marks[]root=true.
Hypothesis Pure:Yg2 root=true.
Hypothesis No:excludes_site YmN YmT root=true.
Hypothesis Init:YaK low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chks isW wreq spec inS stat(wantf f0)se0 en0[]pc=true.
Hypothesis Ro:okH scratchEnd en0 e.
Hypothesis Rl:okAv P en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fchecks isW wreq spec inS stat(wantf f)f=true.
End ScratchF.
End QNF.
Module QNG.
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
Import alignment.
Import Qj6 QLN QMB QMM QLr QNe QM6 QNf QNq QNr QNF.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP.
Import Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Ql1.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb.
Import QcT SiteTracker QuG QjF QeN.
Import QqW Qj9 Qws QoA Qke Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH.
Import Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section SPairs.
Let stat:=kstat.
Fixpoint spairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with|Seq a b=>spairs se env ix a++spairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>spairs se env ix a++spairs se env ix b|While g b=>spairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>spairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>spairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>spairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>[(de,dv,match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end)] |StoreByte de dv=>[(de,dv,YQG stat env ix de 1)] |_=>[]end.
End SPairs.
  End QNG.
Module QN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG Qx3 QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Fixpoint hasst(p:prog 64):bool:=match p with|Seq a b|If _ a b=>hasst a||hasst b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>hasst b|panLang.Call o _ _=>match o with Some(_,Some(_,(_,h)))=>hasst h|_=>false end|panLang.Store de _=>match gform de with Some(g,_)=>bool_decide(g=cck) |None=>false end|_=>false end.
End QN5.
Module Qaye.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QuT QFq Qj6 Qag Qdu Qaj Qbm QJ Qaf QN QT Qcm QaS Qad QfH QaU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeNz {F}(s:state 64 F)key span:Prop:=forall ptr,FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n ptr+span<=w2n Yy.
Definition YeO0 key span(p:prog 64):bool:=keeps_key key(sallow key)p||match gapat p with|Some(g,Const size)=>bool_decide(g=key) &&bool_decide(size=n2w span) |_=>false end.
Local Lemma YeO1 {F}(s t:state 64 F)key span:FLOOKUP(globals t)key=FLOOKUP(globals s)key ->YeNz s key span ->YeNz t key span.
Proof. unfold YeNz;intros ->;exact(fun H=>H). Qed.
Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F)key span value:evaluate(Yl8 key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold Yl8 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.
Theorem YeO2 {F}(s t:state 64 F)key span p ret:In(key,span)statT ->span<dimword 64 ->code s=Yi ->YeNz s key span ->Ye9(YeO0 key span)(sallow key)p=true -> (forall en,reached p s(Yl8 key span)en ->YaK 0(globals en)) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YeNz t key span.
Proof.
intros Member Narrow Code Before Check Heaps Run.
assert(Same:forall(x y:state 64 F),Yx y=Yx x ->YeNz x key span ->YeNz y key span).
{ intros x y Eq;apply YeO1.
rewrite(f_equal snd Eq:globals y=globals x);reflexivity. }
pose proof(YHy key span Member)as Closed.
refine(Yzj p s(fun st=>YeNz st key span)Same(YeO0 key span)(sallow key)_ _ p Check s _ t(reached_root _ _)Before Run Logic.I).
- intros q Leaf x o y At Room Execute Flow.
pose proof(YJ _ _ Code _ _ At)as C.
unfold YeO0 in Leaf;apply orb_true_iff in Leaf as[SameKey|Install].
+refine(YeO1 x y key span _ Room).
exact(Yap _ _ Closed(q,x)C SameKey _ _ Execute).
+destruct(gapat q)as[[g arg]|]eqn:Allocation;[|discriminate Install].
destruct arg;try discriminate Install.
apply andb_true_iff in Install as(Name&Size);apply bool_decide_spec in Name,Size.
subst g w;pose proof(YdhL q key(Const(n2w span))Allocation)as ->.
destruct o as[[| | | |value|tag exc|evt]|];cbn[YaZ QaU.Yah]in Flow;try contradiction.
*exact(False_rect _(allocated_statement_has_no_return x y key span value Execute)).
*subst tag;exfalso.
exact(YjZ(Yl8 key span,x)C ltac:(vm_compute;reflexivity)_ _ Execute exc eq_refl).
*destruct(Heaps x At)as(hp&Heap&_&Limit).
destruct(Ytl x y key span hp C Heap Limit Narrow Execute)as(Grow&Max&_&Globals).
intros addr Binding;rewrite Globals,FLOOKUP_UPDATE in Binding.
destruct(decide(key=key));[injection Binding as<-;lia|congruence].
- intros q f args Allowed Here x b ls sh o y At Room Enter Execute _.
destruct Enter as(vs&_&Lookup&_).
pose proof(YJ _ _ Code _ _ At)as C.
assert(Callee:keeps_key key(sallow key)b=true).
{ unfold lookup_code in Lookup;rewrite C in Lookup.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Yaz0 key(sallow key)f ps body rt Closed Decl Allowed). }
refine(YeO1 x y key span _ Room).
exact(Yap _ _ Closed(b,set_locals ls(dec_clock x))C Callee _ _ Execute).
Qed.
End Qaye.
Module QNs.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaye QuT QFq Qj6 Qag Qdu Qav Qc4 Qcg QoF QbH Qfa Qfm Qaq QaS QJ QN QT Qcm Qlq QBH QxO Qbq Qas Qad QQ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YeO3(p:prog 64):bool:=match gapat p with Some _=>true|None=>false end.
Local Example static_allocation_closed:forallb(YaG YeO3 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition YeO4 key span(p:prog 64):bool:=check_marks[]p&&Yg2 p&&excludes_site YmN YmT p&&Ye9(YeO0 key span)(sallow key)p.
Local Lemma YeO5 {F}(s t:state 64 F)key span p ret:In(key,span)statT ->span<dimword 64 ->code s=Yi ->YaK 0(globals s) ->YeNz s key span ->YeO4 key span p=true ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YeNz t key span.
Proof.
intros Member Narrow Code Heap Room Check Run.
unfold YeO4 in Check;repeat rewrite andb_true_iff in Check.
destruct Check as(((Marks&Pure) &NoInit) &Body).
refine(YeO2 s t key span p ret Member Narrow Code Room Body _ Run).
intros en At.
assert(NoReset:forall q x args,reached p s q x ->YN q(strlit "mem_init")args ->False).
{ intros q x args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
refine(YnV p s 0 Code NoReset YeO3 static_allocation_closed Marks Pure Heap(Yl8 key span)en At _).
vm_compute;reflexivity.
Qed.
Local Definition YeO6:=List.map strlit["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";
"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";
"evm_init";"fork_init"].
Local Definition YeO7 name:prog 64:=panLang.Call(Some(None,None))name[].
Local Definition YeO8(names:list funname):prog 64:=List.fold_right(fun name tail=>Seq(YeO7 name)tail)panLang.Skip names.
Local Example startup_call_shape:YbKk=YeO8 YeO6.
Proof. reflexivity. Qed.
Local Definition YeO9 key span f:bool:=sallow key f||match FLOOKUP Yi f with|Some(_, (body,_))=>YeO4 key span body|None=>false end.
Local Transparent Yi.
Local Example startup_names_checked:forallb(fun item=> (snd item<? dimword 64) &&forallb(YeO9(fst item)(snd item))YeO6)statT=true/\ forallb(fun f=>arena_check YzW(YeO7 f))YeO6=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YeOA {F}(s t:state 64 F)key span f:In(key,span)statT ->span<dimword 64 ->mapped s ->Y7 s ->YeNz s key span ->YeO9 key span f=true ->evaluate(YeO7 f,s)=(None,t) ->YeNz t key span.
Proof.
intros Member Narrow Map Arena Room Check Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(args&body&ls&sh&ret&mid&_&Lookup&Body&_& ->).
change(YeNz mid key span).
rewrite(proj1 Map)in Lookup;unfold lookup_code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[pc rt]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold YeO9 in Check;apply orb_true_iff in Check as[Safe|Init].
- assert(Keep:keeps_key key(sallow key)pc=true)by exact(Yaz0 key(sallow key)f ps pc rt(YHy key span Member)Decl Safe).
pose proof(Yap _ _(YHy key span Member) (pc,set_locals ls(dec_clock s))(proj1 Map)Keep _ _ Body)as Key.
unfold YeNz in*;now rewrite Key.
- rewrite Decl in Init.
destruct Arena as(hp&fp&sp&Ptr& (_&Limit&_)).
refine(YeO5(set_locals ls(dec_clock s))mid key span pc ret Member Narrow(proj1 Map)_ Room Init Body).
exists hp;split;[exact(proj1 Ptr)|split;[apply N.le_0_l|exact Limit]].
Qed.
Local Lemma YeOB {F}(s t:state 64 F)key span fs:In(key,span)statT ->span<dimword 64 ->mapped s ->Y7 s ->YeNz s key span ->forallb(YeO9 key span)fs=true ->forallb(fun f=>arena_check YzW(YeO7 f))fs=true ->evaluate(YeO8 fs,s)=(None,t) ->YeNz t key span.
Proof.
intros Member Narrow;revert s t;induction fs as[|f fs IH];intros s t Map Arena Room Check Arenas Run.
- cbn[YeO8 List.fold_right]in Run;rewrite evaluate_eqn in Run;injection Run as<-;exact Room.
- cbn[YeO8 List.fold_right]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeO7 f,s))as[[exit|]mid]eqn:First;[discriminate Run|].
cbn[forallb]in Check,Arenas;apply andb_true_iff in Check as(Head&Rest);apply andb_true_iff in Arenas as(A&As).
apply(IH mid t).
+exact(YI _ _ _ _ First Map).
+exact(YvQ YzW YJD _ A s mid None Map Arena First Logic.I).
+exact(YeOA s mid key span f Member Narrow Map Arena Room Head First).
+exact Rest.
+exact As.
+exact Run.
Qed.
Theorem YeOC {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->okG(w2n Yy)statT s ->evaluate(Ya1Y,s)=(None,t) ->okG(w2n Yy)statT t.
Proof.
intros Map Base Room Run key span ptr Member Key.
change(evaluate(Seq Ygu YbKk,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ygu,s))as[[exit|]mid]eqn:First;[discriminate Run|].
pose proof(YyQ s mid Map Base First)as Arena.
pose proof(YI _ _ _ _ First Map)as M.
pose proof(proj1(forallb_forall _ _)(proj1 startup_names_checked)(key,span)Member)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(Narrow&Checked);apply N.ltb_lt in Narrow.
assert(Keeps:keeps_key key(sallow key)Ygu=true).
{ clear - Member;change(In(key,span)statT)in Member.
cbv[statT In]in Member;repeat destruct Member as[Eq|Member];try contradiction;injection Eq as<- <-;vm_compute;reflexivity. }
assert(Old:YeNz mid key span).
{ unfold YeNz;rewrite(Yap _ _(YHy key span Member) (Ygu,s)(proj1 Map)Keeps _ _ First).
intros a Binding;exact(Room key span a Member Binding). }
rewrite startup_call_shape in Run.
exact(YeOB mid t key span YeO6 Member Narrow M Arena Old Checked(proj2 startup_names_checked)Run ptr Key).
Qed.
End QNs.
Module Qrl.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNs QuT Qj6 Qut Qlh QG Qaw QtD Qav Qbo QJ QN QT QQ Qac Qad Qah QCm QCa QlJ Qlq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeOD:=List.map strlit["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";
"pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check";
"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";
"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp_to_g1";
"pre_bls_map_fp2_to_g2";"pre_p256verify"].
Definition YpI f:bool:=List.existsb(fun n=>bool_decide(f=n))YeOD.
Definition YNB(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>YpI f|_=>false end.
Example portable_precompiles_after_startup:forallb(YaG YNB YRo)(functions guestAst)=true/\ init_spine YNB YRo 14 Yp4=true/\ root_keeps YD0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example precompile_rooms_declared_zero:forallb(fun item=>declared_literal(fst item)(n2w 0)false guestAst&& (snd item<=?w2n Yy))statT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeOE {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->okG(w2n Yy)statT t.
Proof.
intros Decls key span ptr Member Binding.
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(Zero&Fits);apply N.leb_le in Fits.
pose proof(Ybeg key(n2w 0)guestAst s t false(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls Zero)as Init.
rewrite Init in Binding;injection Binding as<-.
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
Local Example portable_precompiles_after_sha:init_spine YNB YRo 2 Yp4=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YeOF {F}(en s:state 64 F)p:mapped en ->base_addr en=n2w sourceBase ->YNB p=true ->reached Yp4 en p s ->YK5 s YQQ YTf.
Proof.
intros Map Base Mark Visit.
destruct(Ybd1 YNB YRo 2 Yp4 en p s(proj1 portable_precompiles_after_startup)(proj1 Map)portable_precompiles_after_sha Mark Visit)as(ready&Boot&At).
change(evaluate(Seq Ygu(Seq Yne panLang.Skip),en)=(None,ready))in Boot.
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Ygu,en))as[[exit|]mid]eqn:Mem;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Yne,mid))as[[exit|]after]eqn:Sha;[discriminate Boot|].
rewrite evaluate_eqn in Boot;injection Boot as<-.
exact(YcdN en mid after Map Base Mem Sha p s At).
Qed.
Local Transparent Yi.
Theorem YeOG input ctxt s0 k p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p s ->YNB p=true ->mapped s/\okG(w2n Yy)statT s/\YK5 s YQQ YTf.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in*.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
pose proof(YeOE _ _ D)as Init.
split;[exact(path_mapped _ _ _ _ M Site)|].
destruct(Ya4 _ _ _ _ Site)as[(<- & <-)|(body&main&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&Time);unfold lookup_code in Lookup;rewrite(proj1 M),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
destruct portable_precompiles_after_startup as(Closed&Scan&Safe).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(Ybd1 YNB YRo 14 Yp4 main p s Closed(proj1 M)Scan Mark Within)as(ready&Boot&At).
pose proof(YeOC main ready M Base Init Boot)as Rooms.
pose proof(YI _ _ _ _ Boot(M:mapped main))as Ready.
split.
- exact(okG_reached(w2n Yy)YD0 ready(proj1 Ready)Safe Rooms p s At).
- exact(YeOF main s p M Base Mark Within).
Qed.
End Qrl.
Module QLO.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qrl Qgp Qav Qc4 Qcg QoF QbH Qfa Qfm Qaq QaS QJ QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition alloc_call(p:prog 64):bool:=match p with DecCall _ _ name _ _=>bool_decide(name=strlit "alloc")|_=>false end.
Local Example alloc_call_observer_closed:forallb(YaG alloc_call writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition YeOH f:bool:=let p:=Qgp.bodyof f in check_marks[]p&&Yg2 p&&excludes_site YmN YmT p.
Local Transparent Yi.
Local Example precompile_heap_checks:forallb YeOH YeOD=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YeOI {F}(en s:state 64 F)f low y sh args tail:YpI f=true ->code en=Yi ->YaK low(globals en) ->reached(Qgp.bodyof f)en(DecCall y sh(strlit "alloc")args tail)s ->exists hp,Yn s hp/\low<=w2n hp<=scratchStart.
Proof.
intros Name Code Init At.
unfold YpI in Name;apply existsb_exists in Name as(g&In&Same).
apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)precompile_heap_checks f In)as Check.
unfold YeOH in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((Marks&Pure) &NoInit).
assert(NoReset:forall p z a,reached(Qgp.bodyof f)en p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(YnV(Qgp.bodyof f)en low Code NoReset alloc_call alloc_call_observer_closed Marks Pure Init(DecCall y sh(strlit "alloc")args tail)s At eq_refl).
Qed.
End QLO.
Module QMl.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qrl Qfm Qc4 QoF Qav QaN QJ Qaq QG Qaw QQ QN Qan QlJ Qcm Qut Qbo Qlq QtD Qah QaS.
Open Scope N_scope.
Local Opaque evaluate.
Local Example precompiles_after_heap_start:init_spine YNB YRo 3 Yp4=true.
Proof. vm_compute;reflexivity. Qed.
Local Example precompile_heap_observer:forallb(YaG YNB writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Local Lemma YeOJ {F}(en t:state 64 F):evaluate(Seq Ygu(Seq Yne(Seq YnI panLang.Skip)),en)=(None,t) ->exists after_mem after_sha,evaluate(Ygu,en)=(None,after_mem) /\ evaluate(Yne,after_mem)=(None,after_sha) /\ evaluate(YnI,after_sha)=(None,t).
Proof.
intro Boot.
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Ygu,en))as[[flow|]after_mem]eqn:Mem;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Yne,after_mem))as[[flow|]after_sha]eqn:Sha;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(YnI,after_sha))as[[flow|]after_sponge]eqn:Sponge;[discriminate Boot|].
rewrite evaluate_eqn in Boot;injection Boot as<-.
exists after_mem,after_sha;exact(conj eq_refl(conj Sha Sponge)).
Qed.
Theorem YeOK input ctxt initial k p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)p s ->YNB p=true ->YaK(w2n YG)(globals s) /\ Yb5 s Yc2 Yc1 YG.
Proof.
intros Decls Visit Check.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ Decls).
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&used&Edge&Within)];[discriminate Check|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(values&Args&Lookup&Time);unfold lookup_code in Lookup;rewrite(proj1 Map),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(Ybd1 YNB YRo 3 Yp4 main p s(proj1 portable_precompiles_after_startup)(proj1 Map)precompiles_after_heap_start Check Within)as(ready&Boot&At).
change(evaluate(Seq Ygu(Seq Yne(Seq YnI panLang.Skip)),main)=(None,ready))in Boot.
destruct(YeOJ main ready Boot)as(after_mem&after_sha&Mem&Sha&Sponge).
pose proof(Ybwq main after_mem after_sha ready Map Base Mem Sha Sponge)as Floor.
split;[|exact(Y9K main after_mem after_sha ready Map Base Mem Sha Sponge p s At)].
pose proof(evaluate_code_invariant _ _ _ _ Boot)as Code;change(code ready=code start)in Code;rewrite(proj1 Map)in Code.
destruct permanent_sponge_checks as(Closed&NoInit&Marks&Pure).
refine(YnV YE8 ready(w2n YG)Code _ YNB precompile_heap_observer Marks Pure Floor p s At Check).
intros q u args Route Here.
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Route)as Excluded.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Excluded.
Qed.
Corollary YeOL input ctxt initial k p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)p s ->YNB p=true ->YaK(w2n YG)(globals s).
Proof.
intros Decls Visit Mark.
exact(proj1(YeOK input ctxt initial k p s Decls Visit Mark)).
Qed.
End QMl.
Module QNZ.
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
Import alignment.
Import Qj6 QLN QMB QMM QLr QNe QM6 QNf QNq QNr QNF.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP.
Import Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Ql1.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb.
Import QcT SiteTracker QuG QjF QeN.
Import QqW Qj9 Qws QoA Qke Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM QCH.
Import Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import extra.
Import finite_map alist.
Import QNG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition hstat:renv:=kstat++[(strlit "keccak_st",200);(strlit "sha_st",64)].
Section HPairs.
Let stat:=hstat.
Fixpoint hpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with|Seq a b=>hpairs se env ix a++hpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>hpairs se env ix a++hpairs se env ix b|While g b=>hpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>hpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>hpairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>hpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>[(de,dv,match YjY de with Some _=>true|None=>match vsize se dv with Some n=>YQG stat env ix de(8*n) |None=>false end end)] |StoreByte de dv=>[(de,dv,YQG stat env ix de 1)] |_=>[]end.
End HPairs.
  End QNZ.
Module Qtb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import QuT.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qbs Qag ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qj6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YeOM:=Yh guestFn_digits_divmod.
Lemma YeON:forallb(Qag.entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true.
Proof. exact(YHy _ 640(or_introl eq_refl)). Qed.
    End Qtb.
Module QN6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2.
Import Qn5 CoreSites3 Qbb.
Import SiteTracker QuG QjF.
Import QeN QqW Qws QoA Qj6 QjZ Qkz.
Import asm.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import extra.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import QhC QLr QLN Qke Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv.
Import QGM QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QK3 QNk Qw4 Qe3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition lv(k:string.string):exp 64:=Var Local(strlit k).
Lemma one_nonzero:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false.
Proof. apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. Qed.
Ltac hwchain:=unfold Ya;cbn[set_var set_locals locals];repeat(rewrite upd_ne by discriminate);first[apply upd_eq|assumption].
End QN6.
Module QN7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6 Qtb.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma YeOO:exists ps,FLOOKUP Yi(strlit "digits_divmod")=Some(ps,(YeOM,Comb[One;One;One;One])).
Proof. eexists;vm_compute;reflexivity. Qed.
End QN7.
Module QvG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ Qag ProtectedGlobal QY.
Import Qak Qac Qaf.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QG QKX QKw QKO Qhl Qah Qa8 Qcm Qeg Qgq Qgu Qof QbG QbN QhK QIc QKG Qaz QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat QKk QcQ QuJ QEz Qdr QDu QFV QjH QaT Qau QK5 QaN Qdk QaX Qe2 Qdp Qdh QgU Qgb QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QnJ QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 Qfv QN5 QNZ QM6 QNF QuT Qlh QN6 Qtb.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QAp Qe2 QuT Qa8 Qlh Qtb QN7 QhS Qms Qhi Qj0 Qh8 Qfw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Example ws_order_checks:YdsG YIV=true/\YIV YP2=true/\ keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))YCc=true/\ keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))YeB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeOP input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists ws bs,FLOOKUP(globals t)(strlit "u256_ws")=Some(ValWord ws) /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs.
Proof.
intros D start Site Run;set(root:=Yh guestFn_state_init)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct ws_order_checks as(Obs&Mk&Kf&_).
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YdsI start u YIV YP2 M(Yab _ _ _ D)(YG6 _ _ D)Obs Mk Visit)as(ws&_&Gu& (bs&H&Low&Hi)).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wm:FLOOKUP(globals mid)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Gu]. }
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
pose proof(proj1(YI _ _ _ _ Alloc Mu))as Cm.
exists ws,bs;split;[|split;[|exact Low]].
- rewrite Gl,(Yap _ _ YeON(YCc,mid)Cm Kf _ _ Init);exact Wm.
- rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCc,mid)Cm initialized_block_key_frame _ _ Init);exact Bs.
Qed.
Theorem YeOQ input ctxt s0 k st p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->reached YeB st p u ->exists ws bs,FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YeOP input ctxt s0 k _ _ _ D E Run)as(ws&bs&Ws&Bs&Bound).
destruct ws_order_checks as(_&_&_&Kt).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Cs.
exists ws,bs;split;[|split;[|exact Bound]].
- rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cs Kt To));exact Ws.
- rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)To));exact Bs.
Qed.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  End QvG.
Module QxA.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QQ QT QaN QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QY QE6 QaX QG QN QLa QbJ Qel QM3 QaXj Qaq QaV QMG QcB Qav QM2 Qom QeP.
Definition Ysu:=Yh guestFn_calculate_blob_gas_price.
Example blob_digit_checks pack:let mark:=Ycsm pack in mark Ysu=false/\ excludes_site(Yij mark(fun _=>false))(fun _=>true)Ysu=true/\ excludes_site Ycsi Ycsg Ysu=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem YeOR {F}pack(start en s:state 64 F):code start=Yi ->reached QG.entry_call start Ysu en ->reached Ysu en(Ycsl pack)s ->exists p u args ls rt,reached QG.entry_call start p u/\reached Ysu en p u/\ (if pack then p=Ycsb false \/p=Ycsb true else p=Ycrb) /\ YN p(Y7l pack)args/\QJ.entry_call u(Y7l pack)args(Ycsl pack)ls rt/\ s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark&_&Decls&Parents&_);destruct(blob_digit_checks pack)as(Off&No&Safe);pose proof(YJ _ _ C _ _ Root)as Ce.
destruct(Ygd(Ycsm pack)(fun _=>false)(fun f=>bool_decide(f=Y7l pack))Decls Parents _ en s _ Ce No Off R Mark)as(p&u&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed&_&Packs&Wrappers).
pose proof(YaS _ _ Closed Ysu en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:Ycsh p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with Ycsi ?site=false=>change(negb(Ycsh site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc3 Ycsh _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:Ycrc p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with Ycsi ?site=false=>change(negb(Ycrc site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc3 Ycrc _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
Definition YeOS {F}(s:state 64 F)(ws:word 64):=forall f(vs:list(panSem.v 64))pc ls sh,YcqX f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->forall u v rv,reached Ysu s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->forall a,w2n ws+640<=w2n a ->memory v a=memory u a.
Lemma YeOT {F}(start en:state 64 F)ws:mapped start ->reached QG.entry_call start Ysu en ->FLOOKUP(globals en)Yh2=Some(ValWord ws) ->YeOS en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached Ysu en p call ->FLOOKUP(globals call)Yh2=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(Yaj _ _ workspace_table_checked Ysu en p call(YJ _ _(proj1 M)_ _ Root)eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(YeOR true start en u(proj1 M)Root Reach)as(p&call&args&ps&rt&Full&At&Sites&Here&E& ->).
assert(S:exists num,p=Ycsb num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_<-];exact(Ycso num start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
- assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QE6.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(YeOR false start en u(proj1 M)Root Reach)as(p&call&args&ps&rt&Full&At&Sites&Here&E& ->).
subst p;destruct Here as[_<-];exact(Ycsp start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
Qed.
Example blob_fee_returns_checked:checked_frame_control YQf(fees_checked 9)Ysu=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeOU {F}(start en t:state 64 F)ws rv:mapped start ->reached QG.entry_call start Ysu en ->FLOOKUP(globals en)Yh2=Some(ValWord ws) ->evaluate(Ysu,en)=(Some(panSem.Return rv),t) ->forall a,w2n ws+640<=w2n a ->memory t a=memory en a.
Proof.
intros M At W Run a High;set(P:=fun u:state 64 F=>memory u a=memory en a).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Writers:Yx5 Ysu en P YcqX).
{ intros f vs pc ls sh H L u v val R E Prev.
change(memory v a=memory en a);exact(eq_trans(YeOT start en ws M At W f vs pc ls sh H L u v val R E a High)Prev). }
exact(YNe Ysu en P C YQf(fees_checked 9) (YcqZ Ysu en P 9 C Writers) (YcqY Ysu en P)Ysu blob_fee_returns_checked en t _(reached_root _ _)Run Logic.I eq_refl).
Qed.
End QxA.
Module QAq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qut.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
End QAq.
Module QDZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qq8 Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiY PlacedSites Ql1 HandlerFam3 Qul CoreSites2 Qpx SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qj9 Qws QaP QoA Qbb QvK Qo0 CoreSites3 Qex QcT Qro QqR QHR Qj6 Qq8.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ.
Local Opaque Yi guestAst evaluate.
  Definition ixi(ie:ienv):renv:=map(fun p=>(fst p,snd(snd p)+1))ie.
Lemma okIx_ixi {F} ie(s:state 64 F):iok ie s ->okIx(ixi ie)s.
Proof.
intros O i b iv I L;unfold ixi in I;apply in_map_iff in I as([y[lo hi]] &Eq&I);cbn in Eq;injection Eq as<- <-.
destruct(O y lo hi I)as(w&Lw&B);rewrite L in Lw;injection Lw as ->;lia.
Qed.
Lemma okIx_app {F} a b(s:state 64 F):okIx a s ->okIx b s ->okIx(a++b)s.
Proof. intros A B i bd iv I L;apply in_app_or in I as[I|I];[exact(A i bd iv I L)|exact(B i bd iv I L)]. Qed.
Lemma Ytx {F}(s:state 64 F):rok[]s.
Proof. intros x y wx wy[]. Qed.
Section ProvI.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
  Variable ispec:funname->list(nat*(N*N)).
Definition YeOV(ie:ienv)(args:list(exp 64))(jb:nat*(N*N)):bool:=match nth_error args(fst jb)with|Some e=>match aev ie[]e with Some(lo,hi)=>(fst(snd jb)<=?lo) && (hi<=?snd(snd jb)) |None=>false end|None=>false end.
Definition cokI(env ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=callok isW wreq spec inS stat env(ixi ie++ix)f args&& (isW f||forallb(YeOV ie args)(ispec f)).
  Definition dpat(e:exp 64):option(bool*varname*exp 64*word 64):=match e with|Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(true,g,E,k) |Op asm.Add[Var Local x;Panop Mul[E;Const k]]=>Some(false,x,E,k) |_=>None end.
Lemma YeOW e gl x E k:dpat e=Some(gl,x,E,k) ->e=Op asm.Add[Var(if gl then Global else Local)x;Panop Mul[E;Const k]].
Proof. unfold dpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <- <- <-;reflexivity. Qed.
Definition decI(y:varname)(e:exp 64)(env:renv)(ie:ienv):renv:=match dpat e with|Some(gl,x,E,k)=>match(if gl then aget stat x else aget env x),aev ie[]E with|Some r,Some(_,hi)=>if hi*w2n k<=?r then(y,r-hi*w2n k)::ck(neqv y)env else decenv stat y e env|_,_=>decenv stat y e env end|None=>decenv stat y e env end.
Lemma YeOX {F}(s:state 64 F)H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie[]E=Some(lo,hi) ->hi*w2n k<=r ->eval s b=Some(ValWord pb) ->w2n pb+r<=H ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->exists w,val=ValWord w/\w2n w+(r-hi*w2n k)<=H.
Proof.
intros Hd Ii Ae Le Eb Rb Ev.
destruct(YJw _ _ _ _ Ev)as(pa&mb&Ea&Mb& ->);rewrite Eb in Ea;injection Ea as<-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(YdhO ie[]s Ii(Ytx s)E lo hi ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YYX by exact Mk';lia);rewrite YYX by exact Mk';lia.
Qed.
Definition pokI(env ix:renv)(ie:ienv)(e:exp 64)(n:N):bool:=YQG stat env(ixi ie++ix)e n.
Fixpoint chkI(se:senv)(env ix:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>chkI se env ix ie a&&chkI se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)(post[]a ie)b|If g a b=>chkI se env ix(refT[]g ie)a&&chkI se env ix(refF g ie)b|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with|Some J=>chkI se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end|Dec y sh e b=>chkI((y,sh)::se)(decI y e env ie)(ck(neqv y)ix)(iassign ie[]y e)b|DecCall y sh f args b=>cokI env ix ie f args&&chkI((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)(ikill y ie)b|panLang.Call o f args=>cokI env ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkI(srem key se)(ck(neqv key)env)(ck(neqv key)ix)(ikill key ie)h|_=>true end|panLang.Store de dv=>match YjY de with Some _=>true|None=>match vsize se dv with Some n=>pokI env ix ie de(8*n) |None=>false end end|StoreByte de _=>pokI env ix ie de 1|_=>true end.
Lemma decI_ok {F} H env ie(s:state 64 F)y e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->eval s e0=Some val ->okH H(decI y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:okH H(ck(neqv y)env)(set_var y val s))by(apply(okH_keep H env _ s _ O);intros k K;apply Yg7;exact(YsR y k K)).
pose proof(Ydh3 isW wreq spec inS stat H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(YeOW e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie[]E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(YJw _ _ _ _ Ev)as(pa&mb&Ea&_&_).
assert(Rb:w2n pa+r<=H).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(Ydgm _ _ _ Ag)Ea)|exact(O _ _ _(Ydgm _ _ _ Ag)Ea)]. }
destruct(YeOX s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w&Q&B);injection Q as ->;exact B.
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chkI_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkI se env ix ie p=true ->okH H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkI se' env' ix' ie' q=true/\okH H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Yda b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI x e0 env ie),(ck(neqv x)ix),(iassign ie[]x e0);split;[exact A|split;[|split;[|split]]].
+exact(decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yg7;exact(YsR x k K).
+exact(Ydhf[]s x e0 val ie Ii(Ytx s)H0).
+exact(YFB se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[tauto|split;[|split;[|split]]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(Ydha[](p,s)ie None u eq_refl Ii(Ytx s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YGa(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Ytx s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(Ydh0 g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLU r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(YdhW _ 7 J Cl),!YdNM;exact A|split;[|split;[|split]]]; [apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |refine(YdhT _ _ u Cl(Ydha[](p,dec_clock s)(refT[]g J)r u eq_refl _(Ytx _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGa(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydh2 se s _ key So);intros x N;rewrite Yg7 by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFB se _ key sh val So' Hs)end. }
3:{ apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(Ydgn s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YdMV s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-;lia.
Qed.
Theorem chkI_sound se env ix ie q(u:state 64 F):chkI se env ix ie b=true ->okH H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkI se' env' ix' ie' q=true/\okH H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma storeI_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkI se env ix ie(panLang.Store de dv)=true ->YjY de=None ->okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydgv se s dv v n So V Vs);exact(Ydgy isW wreq spec inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma byteI_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkI se env ix ie(StoreByte de dv)=true ->okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(Ydgy isW wreq spec inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma cokI_of se env ix ie q f args:chkI se env ix ie q=true ->YN q f args ->cokI env ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[chkI]in A;apply andb_true_iff in A;tauto. Qed.
Definition ie0(f:funname):ienv:=map(fun jb=>(pname f(fst jb),snd jb))(ispec f).
Definition fcheckI(f:funname):bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) &&forallb(fun jb=>Nat.ltb(fst jb)(length ps))(ispec f) &&chkI ps(env0 spec f)[] (ie0 f)bd|None=>false end.
Lemma entry_okI {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->fcheckI f=true -> (forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) -> (forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkI(params f)(env0 spec f)[] (ie0 f)bd=true/\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\ iok(ie0 f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQM _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdhC;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YdhF _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(YdhD ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdhE _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQM _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YQM _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YdhF _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkI se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI f=true.
Lemma YeOY {G}(x:state 64 G):iok[]x.
Proof. intros y lo hi[]. Qed.
Theorem actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI se env ix ie q=true/\okH H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkI_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(YeOY _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdhG rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdhG rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokI_of se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok&Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YeOV in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(YdhO ie[]s Iip(Ytx s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(YdhA isW wreq spec inS stat H env _ f args s Hd Cok Wf Op Oix(HGall p s(YkE isW rb start _ _ _ _ A)))as(Si&Bds).
pose proof(YJ _ _ C _ _(YkE isW rb start _ _ _ _ A))as Cs.
destruct(entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YkE isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YkE isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actI_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->YjY de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actI_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A))D).
Qed.
Theorem actI_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(Ydh9 isW wreq spec inS stat H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(YkE isW rb start _ _ _ _ A))).
Qed.
End GlobalI.
End ProvI.
End QDZ.
Module QGt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq Qac Qaf.
Import RunInvCont.
Import SiteEm QiY PlacedSites Ql1 HandlerFam3 Qul CoreSites2 Qpx SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qj9 Qws QaP QoA Qbb QvK Qo0 CoreSites3 Qex QcT Qro QqR QHR Qj6.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ QDZ Qac QaB QHm QaZ.
Local Opaque Yi guestAst evaluate.
  Section ProvA.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Definition mpat(e:exp 64):option(word 64*exp 64):=match e with Panop Mul[Const k;a]=>Some(k,a) |_=>None end.
Lemma YeOZ e k a:mpat e=Some(k,a) ->e=Panop Mul[Const k;a].
Proof. unfold mpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <-;reflexivity. Qed.
Definition xval(ie:ienv)(e:exp 64):option N:=match aev ie[]e with|Some(lo,hi)=>if(lo=?hi) &&(lo<?W64)then Some lo else None|None=>match mpat e with Some(k,a)=>match aev ie[]a with Some(lo,hi)=>if(lo=?hi) &&(w2n k*lo<?W64)then Some(w2n k*lo)else None|None=>None end|None=>None end end.
Lemma YeOa {F} ie(s:state 64 F)e c v:iok ie s ->xval ie e=Some c ->eval s e=Some v ->v=ValWord(n2w c).
Proof.
intros Ii X E;unfold xval in X;destruct(aev ie[]e)as[[lo hi]|]eqn:A.
- destruct((lo=?hi) &&(lo<?W64))eqn:B;[|discriminate X];injection X as<-.
apply andb_true_iff in B as(B1&_);apply N.eqb_eq in B1;subst hi.
destruct(YdhO ie[]s Ii(Ytx s)e lo lo v A E)as(x& -> &Bx);f_equal;rewrite<-(n2w_w2n x);f_equal;lia.
- destruct(mpat e)as[[k a]|]eqn:M;[|discriminate X];rewrite(YeOZ e k a M)in E.
destruct(aev ie[]a)as[[lo hi]|]eqn:Aa;[|discriminate X].
destruct((lo=?hi) &&(w2n k*lo<?W64))eqn:B;[|discriminate X];injection X as<-.
apply andb_true_iff in B as(B1&B2);apply N.eqb_eq in B1;apply N.ltb_lt in B2;subst hi.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(YdhO ie[]s Ii(Ytx s)a lo lo va Aa Ea)as(x& -> &Bx);cbn in E;injection E as<-.
f_equal;apply w2n_11;rewrite YYX by(unfold W64 in B2;change(dimword 64)with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small by(unfold W64 in B2;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
Definition opPair(e:exp 64):option(asm.binop*exp 64*exp 64):=match e with Op op[a;b]=>Some(op,a,b) |_=>None end.
Lemma opPair_sound e op a b:opPair e=Some(op,a,b) ->e=Op op[a;b].
Proof. unfold opPair;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <- <-;reflexivity. Qed.
Definition csub1(ie:ienv)(a:exp 64):exp 64:=match xval ie a with Some c=>Const(n2w c) |None=>a end.
Lemma YeOb {F} ie(s:state 64 F)a v:iok ie s ->eval s a=Some v ->eval s(csub1 ie a)=Some v.
Proof. intros Ii E;unfold csub1;destruct(xval ie a)as[c|]eqn:X;[rewrite(YeOa ie s a c v Ii X E);reflexivity|exact E]. Qed.
  Definition csub(ie:ienv)(e:exp 64):exp 64:=match xval ie e with Some c=>Const(n2w c) |None=>match opPair e with Some(op,a,b)=>Op op[csub1 ie a;csub1 ie b] |None=>e end end.
Definition altok(env ix:renv)(ie:ienv)(args:list(exp 64))(al:list(nat*N)*list(nat*(N*N))):bool:=forallb(fun jr=>match nth_error args(fst jr)with Some e=>YQG stat env(ixi ie++ix)(csub ie e)(snd jr) |None=>false end)(fst al) &&forallb(YeOV ie args)(snd al).
Definition cokA(env ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=if isW f then match wreq f(map(csub ie)args)with Some rs=>forallb(fun r=>YQG stat env(ixi ie++ix)(fst r)(snd r))rs|None=>false end else inS f&&existsb(altok env ix ie args)(alts f).
Definition aconst(ie:ienv)(a:exp 64):option(word 64):=match cval a with Some w=>Some w|None=>match xval ie a with Some c=>Some(n2w c) |None=>None end end.
Lemma YeOc {F} ie(s:state 64 F)a w v:iok ie s ->aconst ie a=Some w ->eval s a=Some v ->v=ValWord w.
Proof.
intros Ii C E;unfold aconst in C;destruct(cval a)as[w0|]eqn:Cv.
- injection C as<-;rewrite(Ydgn s a w0 Cv)in E;injection E as<-;reflexivity.
- destruct(xval ie a)as[c|]eqn:X;[|discriminate C];injection C as<-;exact(YeOa ie s a c v Ii X E).
Qed.
Definition iassignA(ie:ienv)(y:varname)(e:exp 64):ienv:=match xval ie e with Some c=>iset ie y(c,c) |None=>iassign ie[]y e end.
Lemma iassignA_ok {F}(s:state 64 F)y e val ie:iok ie s ->eval s e=Some val ->iok(iassignA ie y e)(set_var y val s).
Proof.
intros Ii E;unfold iassignA;destruct(xval ie e)as[c|]eqn:X;[|exact(Ydhf[]s y e val ie Ii(Ytx s)E)].
rewrite(YeOa ie s e c val Ii X E);apply(YdhQ y(c,c)ie s(n2w c)Ii).
unfold xval in X;destruct(aev ie[]e)as[[lo hi]|]; [destruct((lo=?hi) &&(lo<?W64))eqn:B;[|discriminate X];injection X as<-;apply andb_true_iff in B as(_&B);apply N.ltb_lt in B|destruct(mpat e)as[[k a]|];[|discriminate X];destruct(aev ie[]a)as[[lo hi]|];[|discriminate X];destruct((lo=?hi) &&(w2n k*lo<?W64))eqn:B;[|discriminate X];injection X as<-;apply andb_true_iff in B as(_&B);apply N.ltb_lt in B];cbn[fst snd];rewrite w2n_n2w,N.mod_small by(unfold W64 in B;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition cbdcA(y f:funname)(args:list(exp 64))(env:renv)(ie:ienv):renv:=let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[a]=>match aconst ie a with Some w=>(y,w2n w)::e' |None=>e' end|_=>e' end else e'.
  Definition gdec(ie:ienv)(g:exp 64):option bool:=match g with|Cmp asm.Equal a b=>match aev ie[]a,aev ie[]b with|Some(la,ha),Some(lb,hb)=>if(ha<?lb) ||(hb<?la)then Some false else if(la=?ha) &&(lb=?hb) &&(la=?lb)then Some true else None|_,_=>None end|Cmp asm.NotEqual a b=>match aev ie[]a,aev ie[]b with|Some(la,ha),Some(lb,hb)=>if(ha<?lb) ||(hb<?la)then Some true else if(la=?ha) &&(lb=?hb) &&(la=?lb)then Some false else None|_,_=>None end|_=>None end.
Lemma YeOd {F} ie g(s:state 64 F)w bv:gdec ie g=Some bv ->iok ie s ->eval s g=Some(ValWord w) ->if bv then w<>n2w 0 else w=n2w 0.
Proof.
intros D Ii E;destruct g as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm a b|sf e1 e2| | |];try discriminate D.
assert(Ev:exists wa wb,eval s a=Some(ValWord wa) /\eval s b=Some(ValWord wb) /\w=(if asm.word_cmp cm wa wb then n2w 1 else n2w 0)).
{ revert E;cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;destruct(eval s b)as[[[wb]| |]|];try discriminate.
intro E;injection E as E;exists wa,wb;split;[reflexivity|split;[reflexivity|]];rewrite<-E;destruct(asm.word_cmp cm wa wb);reflexivity. }
destruct Ev as(wa&wb&Ea&Eb& ->).
destruct cm;try discriminate D;cbn[gdec]in D; (destruct(aev ie[]a)as[[la ha]|]eqn:Aa;[|discriminate D]);(destruct(aev ie[]b)as[[lb hb]|]eqn:Ab;[|discriminate D]);destruct(YdhO ie[]s Ii(Ytx s)a la ha _ Aa Ea)as(xa&Qa&Ba);injection Qa as<-;destruct(YdhO ie[]s Ii(Ytx s)b lb hb _ Ab Eb)as(xb&Qb&Bb);injection Qb as<-;cbn[asm.word_cmp].
- destruct((ha<?lb) ||(hb<?la))eqn:Sep.
+injection D as<-;apply orb_true_iff in Sep;assert(Ne:wa<>wb)by(intro Q;subst;destruct Sep as[S|S];apply N.ltb_lt in S;lia).
destruct(bool_decide(wa=wb))eqn:Bd;[apply bool_decide_spec in Bd;contradiction|reflexivity].
+destruct((la=?ha) &&(lb=?hb) &&(la=?lb))eqn:Same;[|discriminate D];injection D as<-.
repeat rewrite andb_true_iff in Same;destruct Same as((S1&S2) &S3);apply N.eqb_eq in S1,S2,S3.
assert(Q:wa=wb)by(apply w2n_11;lia);subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate.
- destruct((ha<?lb) ||(hb<?la))eqn:Sep.
+injection D as<-;apply orb_true_iff in Sep;assert(Ne:wa<>wb)by(intro Q;subst;destruct Sep as[S|S];apply N.ltb_lt in S;lia).
destruct(bool_decide(wa=wb))eqn:Bd;[apply bool_decide_spec in Bd;contradiction|cbn;discriminate].
+destruct((la=?ha) &&(lb=?hb) &&(la=?lb))eqn:Same;[|discriminate D];injection D as<-.
repeat rewrite andb_true_iff in Same;destruct Same as((S1&S2) &S3);apply N.eqb_eq in S1,S2,S3.
assert(Q:wa=wb)by(apply w2n_11;lia);subst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity.
Qed.
Fixpoint exits(ie:ienv)(p:prog 64):bool:=match p with|panLang.Return _=>true|panLang.Call None _ _=>true|Seq a b=>exits ie a||exits(post[]a ie)b|If g a b=>match gdec ie g with Some true=>exits(refT[]g ie)a|Some false=>exits(refF g ie)b|None=>exits(refT[]g ie)a&&exits(refF g ie)b end|Dec y _ e b=>exits(iassign ie[]y e)b|DecCall y _ _ _ b=>exits(ikill y ie)b|_=>false end.
Lemma exits_sound {F} p:forall ie(s t:state 64 F),exits ie p=true ->iok ie s ->evaluate(p,s)<>(None,t).
Proof.
induction p as[|x sh e p IHp|vk x e|x pop es|ea eb|ea eb|ea eb|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f l|x sh f l p IHp|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];intros ie s0 t0 X Ii E;cbn[exits]in X;try discriminate X.
- destruct(YdV _ _ _ _ _ _ E)as(v&u&Ev&Eb&_).
exact(IHp _ _ _ X(Ydhf[]s0 x e v ie Ii(Ytx s0)Ev)Eb).
- destruct(Ya1 _ _ _ _ E)as(u&Ea&Eb);apply orb_true_iff in X as[X|X];[exact(IHp1 _ _ _ X Ii Ea)|].
exact(IHp2 _ _ _ X(Ydha[](p1,s0)ie None u eq_refl Ii(Ytx s0)Ea(or_introl eq_refl))Eb).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s0 e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
assert(Xa:exits(refT[]e ie)p1=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exact X|exfalso;exact(Nz(YeOd ie e s0 w false Gd Ii G))|apply andb_true_iff in X;tauto]. }
exact(IHp1 _ _ _ Xa(refT_ok[]e ie s0 w Ii(Ytx s0)G Nz)E).
+apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
assert(Xb:exits(refF e ie)p2=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exfalso;exact(YeOd ie e s0 _ true Gd Ii G eq_refl)|exact X|apply andb_true_iff in X;tauto]. }
exact(IHp2 _ _ _ Xb(refF_ok e ie s0 Ii G)E).
- destruct o;[discriminate X|exact(Yb8z _ _ _ _ E)].
- destruct(YdhZ _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val&u&last&_&Ev&_).
refine(IHp _ _ _ X _ Ev).
apply(Y5u x ie s0 _ Ii);intros k Nk;rewrite Yt0 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
- exact(Yazr(panLang.Return e)eq_refl s0 t0 E).
Qed.
Definition pokA(env ix:renv)(ie:ienv)(e:exp 64)(n:N):bool:=pokI stat env ix ie e n||iptr[]stat env ie e n.
Fixpoint chkA(se:senv)(env ix:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>chkA se env ix ie a&&(exits ie a||chkA se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)(post[]a ie)b) |If g a b=>match gdec ie g with Some true=>chkA se env ix(refT[]g ie)a|Some false=>chkA se env ix(refF g ie)b|None=>chkA se env ix(refT[]g ie)a&&chkA se env ix(refF g ie)b end|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with|Some J=>chkA se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end|Dec y sh e b=>chkA((y,sh)::se)(decI stat y e env ie)(ck(neqv y)ix)(iassignA ie y e)b|DecCall y sh f args b=>cokA env ix ie f args&&chkA((y,sh)::se)(cbdcA y f args env ie)(ck(neqv y)ix)(ikill y ie)b|panLang.Call o f args=>cokA env ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkA(srem key se)(ck(neqv key)env)(ck(neqv key)ix)(ikill key ie)h|_=>true end|panLang.Store de dv=>match YjY de with Some _=>true|None=>match vsize se dv with Some n=>pokA env ix ie de(8*n) |None=>false end end|StoreByte de _=>pokA env ix ie de 1|_=>true end.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chkA_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkA se env ix ie p=true ->okH H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkA se' env' ix' ie' q=true/\okH H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Yda b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+exact(decI_ok isW wreq(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yg7;exact(YsR x k K).
+exact(iassignA_ok s x e0 val ie Ii H0).
+exact(YFB se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[exact A|split;[|split;[|split]]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(Ydha[](p,s)ie None u eq_refl Ii(Ytx s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YGa(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeOd ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok[]g ie s w Ii(Ytx s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeOd ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Ytx s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(Ydh0 g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLU r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(YdhW _ 7 J Cl),!YdNM;exact A|split;[|split;[|split]]]; [apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |refine(YdhT _ _ u Cl(Ydha[](p,dec_clock s)(refT[]g J)r u eq_refl _(Ytx _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGa(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydh2 se s _ key So);intros x N;rewrite Yg7 by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFB se _ key sh val So' Hs)end. }
3:{ apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeOc ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YdMV s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-;lia.
Qed.
Theorem chkA_sound se env ix ie q(u:state 64 F):chkA se env ix ie b=true ->okH H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkA se' env' ix' ie' q=true/\okH H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma storeA_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkA se env ix ie(panLang.Store de dv)=true ->YjY de=None ->okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydgv se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Ydgy isW wreq(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Ydhe[]stat H env ie s de(8*n)dst Hd O Og Ii(Ytx s)A D)].
Qed.
Lemma byteA_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkA se env ix ie(StoreByte de dv)=true ->okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Ydgy isW wreq(fun _=>[])inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Ydhe[]stat H env ie s de 1 dst Hd O Og Ii(Ytx s)A D)].
Qed.
Lemma cokA_of se env ix ie q f args:chkA se env ix ie q=true ->YN q f args ->cokA env ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[chkA]in A;apply andb_true_iff in A;tauto. Qed.
Lemma YeOe {F} ie(s:state 64 F)e v:iok ie s ->eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros Ii E;unfold csub;destruct(xval ie e)as[c|]eqn:X;[rewrite(YeOa ie s e c v Ii X E);reflexivity|].
destruct(opPair e)as[[[op a]b]|]eqn:Op;[|exact E];rewrite(opPair_sound e op a b Op)in E.
cbn[eval extra.OPT_MMAP]in E|-*;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
rewrite(YeOb ie s a va Ii Ea),(YeOb ie s b vb Ii Eb);exact E.
Qed.
Lemma wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA env ix ie f args=true ->isW f=true ->okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->exists rs,wreq f(map(csub ie)args)=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(Ydgy isW wreq(fun _=>[])inS stat H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Definition ie0A(al:list(nat*N)*list(nat*(N*N)))(f:funname):ienv:=map(fun jb=>(pname f(fst jb),snd jb))(snd al).
Definition fcheckA(f:funname):bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) &&forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&chkA ps(env0(fun _=>fst al)f)[] (ie0A al f)bd)(alts f) |None=>false end.
Lemma entry_okA {F} H(s:state 64 F)f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->fcheckA f=true -> (forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) -> (forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkA(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true/\okH H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\ iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQM _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdhC;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YdhF _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(YdhD ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdhE _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQM _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YQM _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YdhF _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkA se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA f=true.
Theorem actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA se env ix ie q=true/\okH H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkA_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(YeOY _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdhG rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdhG rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokA_of se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(YkE isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Ydgy isW wreq(fun _=>[])inS stat H env _ s _ r a Hd Op Oix Og P(YeOe ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YeOV in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(YdhO ie[]s Iip(Ytx s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(YJ _ _ C _ _(YkE isW rb start _ _ _ _ A))as Cs.
destruct(entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YkE isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YkE isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actA_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->YjY de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actA_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A))D).
Qed.
  Theorem actA_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists ie rs,iok ie s/\wreq f(map(csub ie)args)=Some rs/\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\ forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
destruct(wcallA_site H env ix ie f args s Hd(cokA_of se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A)))as(rs&Rq&Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(YeOe ie s e v Iip E).
Qed.
End GlobalA.
End ProvA.
End QGt.
Module QHS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qac.
Import RunInvCont.
Import SiteEm QiY PlacedSites Ql1 HandlerFam3 Qul CoreSites2 Qpx SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qj9 Qws QaP QoA Qbb Qo0 CoreSites3 Qex QcT Qro Qj6.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ QDZ QGt Qac QaB QHm QaZ.
Local Opaque Yi guestAst evaluate.
  Definition symE:=list(varname*(varname*(N*N))).
Definition ckS(pr:varname->bool)(sym:symE):symE:=filter(fun e=>pr(fst e) &&pr(fst(snd e)))sym.
Definition avar(a:exp 64):option varname:=match a with Var Local z=>Some z|_=>None end.
Definition apat0(a:exp 64):option(varname*word 64*bool):=match a with|Op asm.Add[Var Local z;Const c]=>Some(z,c,true) |Panop Mul[Var Local z;Const k]=>Some(z,k,false) |_=>None end.
  Definition apat(ie:ienv)(a:exp 64):option(varname*(N*N)):=match avar a with Some z=>Some(z,(1,0)) |None=>match apat0 a with|Some(z,c,b)=>match aev ie[] (Var Local z)with|Some(_,hi)=>if b then(if hi+w2n c<?W64 then Some(z,(1,w2n c))else None)else(if hi*w2n c<?W64 then Some(z,(w2n c,0))else None) |None=>None end|None=>None end end.
Lemma YeOf {F} eid e(s t:state 64 F):evaluate(Raise eid e,s)<>(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP(eshapes s)eid),(eval s e);try destruct(_&&_)%bool;discriminate. Qed.
Fixpoint exitsS(ie:ienv)(p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|panLang.Call None _ _=>true|Seq a b=>exitsS ie a||exitsS(post[]a ie)b|If g a b=>match gdec ie g with Some true=>exitsS(refT[]g ie)a|Some false=>exitsS(refF g ie)b|None=>exitsS(refT[]g ie)a&&exitsS(refF g ie)b end|Dec y _ e b=>exitsS(iassign ie[]y e)b|DecCall y _ _ _ b=>exitsS(ikill y ie)b|_=>false end.
Lemma exitsS_sound {F} p:forall ie(s t:state 64 F),exitsS ie p=true ->iok ie s ->evaluate(p,s)<>(None,t).
Proof.
induction p as[|x sh e p IHp|vk x e|x pop es|ea eb|ea eb|ea eb|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f l|x sh f l p IHp|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];intros ie s0 t0 X Ii E;cbn[exitsS]in X;try discriminate X.
- destruct(YdV _ _ _ _ _ _ E)as(v&u&Ev&Eb&_).
exact(IHp _ _ _ X(Ydhf[]s0 x e v ie Ii(Ytx s0)Ev)Eb).
- destruct(Ya1 _ _ _ _ E)as(u&Ea&Eb);apply orb_true_iff in X as[X|X];[exact(IHp1 _ _ _ X Ii Ea)|].
exact(IHp2 _ _ _ X(Ydha[](p1,s0)ie None u eq_refl Ii(Ytx s0)Ea(or_introl eq_refl))Eb).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s0 e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
assert(Xa:exitsS(refT[]e ie)p1=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exact X|exfalso;exact(Nz(YeOd ie e s0 w false Gd Ii G))|apply andb_true_iff in X;tauto]. }
exact(IHp1 _ _ _ Xa(refT_ok[]e ie s0 w Ii(Ytx s0)G Nz)E).
+apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
assert(Xb:exitsS(refF e ie)p2=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exfalso;exact(YeOd ie e s0 _ true Gd Ii G eq_refl)|exact X|apply andb_true_iff in X;tauto]. }
exact(IHp2 _ _ _ Xb(refF_ok e ie s0 Ii G)E).
- destruct o;[discriminate X|exact(Yb8z _ _ _ _ E)].
- destruct(YdhZ _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val&u&last&_&Ev&_).
refine(IHp _ _ _ X _ Ev).
apply(Y5u x ie s0 _ Ii);intros k Nk;rewrite Yt0 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
- exact(YeOf eid e s0 t0 E).
- exact(Yazr(panLang.Return e)eq_refl s0 t0 E).
Qed.
  Definition lpat(g:exp 64):option(word 64*varname):=match g with Cmp asm.Lower(Const c)(Var Local z)=>Some(c,z) |_=>None end.
Lemma YeOg g c z:lpat g=Some(c,z) ->g=Cmp asm.Lower(Const c)(Var Local z).
Proof. unfold lpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <-;reflexivity. Qed.
Definition refFS(g:exp 64)(ie:ienv):ienv:=match lpat g with|Some(c,z)=>match iget ie z with Some(lz,hz)=>if lz<=?w2n c then iset ie z(lz,N.min hz(w2n c))else ie|None=>iset ie z(0,w2n c)end|None=>refF g ie end.
Lemma refFS_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refFS g ie)s.
Proof.
intros O G;unfold refFS;destruct(lpat g)as[[c z]|]eqn:Lp;[|exact(refF_ok g ie s O G)].
pose proof(YeOg g c z Lp)as ->.
assert(Wz:exists wz,FLOOKUP(locals s)z=Some(ValWord wz) /\w2n wz<=w2n c).
{ cbn[eval]in G;destruct(FLOOKUP(locals s)z)as[[[wz]| |]|]eqn:Lz;cbn in G;try discriminate G.
exists wz;split;[reflexivity|].
lazymatch type of G with context[if ?b then _ else _]=>destruct b eqn:Wc end.
- exfalso;injection G as G;vm_compute in G;discriminate G.
- apply N.nlt_ge;intro Q;pose proof(proj2(WORD_LO c wz)Q)as T;lazymatch type of Wc with ?b=false=>assert(T':b=true)by exact T end;congruence. }
destruct Wz as(wz&Lz&Nl).
destruct(iget ie z)as[[lz hz]|]eqn:Gz.
2:{ intros y lo hi[Eq|I];[injection Eq as<- <- <-;exists wz;split;[exact Lz|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O y lo hi I). }
destruct(lz<=?w2n c)eqn:Le;[|exact O];apply N.leb_le in Le.
destruct(O z lz hz(YdhN _ _ _ Gz))as(wz' &Lz' &Bz);rewrite Lz in Lz';injection Lz' as<-.
intros y lo hi[Eq|I];[injection Eq as<- <- <-;exists wz;split;[exact Lz|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O y lo hi I).
Qed.
  Definition postS(ie:ienv)(p:prog 64):ienv:=match p with|If g a b=>if exitsS(refT[]g ie)a then post[]b(refFS g ie)else post[]p ie|_=>post[]p ie end.
Lemma postS_sound {F} ie p(s t:state 64 F):iok ie s ->evaluate(p,s)=(None,t) ->iok(postS ie p)t.
Proof.
intros Ii E;assert(Df:iok(post[]p ie)t)by exact(Ydha[](p,s)ie None t(proj2(forallb_forall _ _)(fun x(H:In x[])=>match H with end))Ii(Ytx s)E(or_introl eq_refl)).
destruct p;try exact Df;cbn[postS].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(Ytx s)G Nz)E).
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
exact(Ydha[](p2,s)(refFS e ie)None t eq_refl(refFS_ok e ie s Ii G)(Ytx s)E(or_introl eq_refl)).
Qed.
Section ProvS.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
  Variable rets:funname->list(exp 64)->ienv->option(N*N).
Definition symok(sym:symE)(d sz:exp 64):bool:=match avar d with|Some x=>match avar sz with|Some z=>existsb(fun e=>bool_decide(fst e=x) &&bool_decide(fst(snd e)=z) &&(1<=?fst(snd(snd e))))sym|None=>match apat0 sz with Some(z,k,false)=>existsb(fun e=>bool_decide(fst e=x) &&bool_decide(fst(snd e)=z) &&(w2n k<=?fst(snd(snd e))))sym|_=>false end end|None=>false end.
Definition reqok(env:renv)(sym:symE)(ix:renv)(ie:ienv)(r:exp 64*exp 64):bool:=match xval ie(snd r)with|Some c=>YQG stat env(ixi ie++ix)(csub ie(fst r))c|None=>symok sym(fst r)(snd r) ||match aev ie[] (snd r)with Some(_,hi)=>YQG stat env(ixi ie++ix)(csub ie(fst r))hi|None=>false end end.
Definition cokS(env:renv)(sym:symE)(ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=if isW f then match wreqS f args with Some rs=>forallb(reqok env sym ix ie)rs|None=>false end else inS f&&existsb(altok stat env ix ie args)(alts f).
Definition cbdcS(y f:funname)(args:list(exp 64))(sym:symE)(ie:ienv):symE:=let s':=ckS(neqv y)sym in if bool_decide(f=strlit "alloc")then match args with| [a]=>match apat ie a with Some(z,kc)=>if bool_decide(z=y)then s' else(y,(z,kc))::s' |None=>s' end|_=>s' end else s'.
Fixpoint chkS(se:senv)(env:renv)(sym:symE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>chkS se env sym ix ie a&&(exitsS ie a||chkS se(ck(fun k=>keeps_local k a)env)(ckS(fun k=>keeps_local k a)sym)(ck(fun k=>keeps_local k a)ix)(postS ie a)b) |If g a b=>match gdec ie g with Some true=>chkS se env sym ix(refT[]g ie)a|Some false=>chkS se env sym ix(refFS g ie)b|None=>chkS se env sym ix(refT[]g ie)a&&chkS se env sym ix(refFS g ie)b end|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with|Some J=>chkS se(ck(fun k=>keeps_local k b)env)(ckS(fun k=>keeps_local k b)sym)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end|Dec y sh e b=>chkS((y,sh)::se)(decI stat y e env ie)(ckS(neqv y)sym)(ck(neqv y)ix)(iassignA ie y e)b|DecCall y sh f args b=>cokS env sym ix ie f args&&chkS((y,sh)::se)(cbdcA y f args env ie)(cbdcS y f args sym ie)(ck(neqv y)ix) (match rets f args ie with Some bd=>iset ie y bd|None=>ikill y ie end)b|panLang.Call o f args=>cokS env sym ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkS(srem key se)(ck(neqv key)env)(ckS(neqv key)sym)(ck(neqv key)ix)(ikill key ie)h|_=>true end|panLang.Store de dv=>match YjY de with Some _=>true|None=>match vsize se dv with Some n=>pokA stat env ix ie de(8*n) |None=>false end end|StoreByte de _=>pokA stat env ix ie de 1|_=>true end.
End ProvS.
Section ProvS2.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
  Variable rets:funname->list(exp 64)->ienv->option(N*N).
Section ActS.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
End ActS.
Definition fcheckS(f:funname):bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) &&forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&chkS isW wreqS alts inS stat rets ps(env0(fun _=>fst al)f)[] [] (ie0A al f)bd)(alts f) |None=>false end.
End ProvS2.
Section GlobalS.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
  Variable rets:funname->list(exp 64)->ienv->option(N*N).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkS isW wreqS alts inS stat rets se0 en0[] [] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckS isW wreqS alts inS stat rets f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
  End GlobalS.
End QHS.
Module LinDom.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qq8 Qao Qaa QZ QaG Qll Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qdi Qbs QQ ProtectedGlobal Qae QY.
Import Qds Qhj Qmn QmB QdO QZ Qaa Qi0 Qfd QfK QbD Qaq Qbj Qa9 Qac Qaf QeR QfX QbL QaF QnH QaA Qap Qbm Ql2 Qef.
Import QwZ QgT QlD QmR QmE Qcd Qa2 QkO Qmd Qs8 QcP QwV RunInvCont Qqn Qw7 QiP Qwb.
Import SiteEm Qu8 QvF QiY QlT Qmw QoB Qav QdX QvY PlacedSites Ql1 HandlerFam3 Qul QvQ QuU CoreSites2 QvA QvV Qpx Qug Qq7 QgP QvE QvD QfH QaU Qad Qas Qax Qbw QbE SiteTracker QvW Qrf Qqu Qvl Qam Qjo Qe0 Qh9 Qbf QvP QvM QiQ Qvo Qak Qaj QuG QjF Qfu Qu6 QvT Qc2 Qbn Qn5 Qa6 QeN Qqp QqW Qj9 Qws QvJ Qf7 QeT QaY QaP Qwe QoA Qhc Qbb Qv7 QvK QvX Qo0 CoreSites3 Qa1 QaD Quj Qbz Qex Qco Qvj Qnw QCg QCl QcT Qro QqR QHR Qj6 Qq8 Qag QFq.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ.
Import ZArith.
Local Opaque Yi guestAst evaluate.
  Definition lin:=(Z*list(varname*Z))%type.
Fixpoint lterm {F}(s:state 64 F)(ts:list(varname*Z)):option Z:=match ts with[]=>Some 0%Z|(x,a)::r=>match FLOOKUP(locals s)x,lterm s r with Some(Val(Word w)),Some t=>Some(a*Z.of_N(w2n w)+t)%Z|_,_=>None end end.
Definition leval {F}(s:state 64 F)(L:lin):option Z:=option_map(Z.add(fst L))(lterm s(snd L)).
Fixpoint lins(x:varname)(a:Z)(ts:list(varname*Z)):list(varname*Z):=match ts with[]=>[(x,a)] |(y,b)::r=>if bool_decide(y=x)then(y,(a+b)%Z)::r else(y,b)::lins x a r end.
Fixpoint lnormt(ts:list(varname*Z)):list(varname*Z):=match ts with[]=>[] |(x,a)::r=>lins x a(lnormt r)end.
Lemma YeOh {F}(s:state 64 F)x a ts:lterm s(lins x a ts)=lterm s((x,a)::ts).
Proof.
induction ts as[|[y b]r IH];cbn[lins lterm];[reflexivity|].
destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst y;cbn[lterm].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try reflexivity;destruct(lterm s r);[f_equal;lia|reflexivity].
- cbn[lterm];rewrite IH;cbn[lterm].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|],(FLOOKUP(locals s)y)as[[[w']| |]|];try reflexivity;destruct(lterm s r);try reflexivity;f_equal;lia.
Qed.
Lemma YeOi {F}(s:state 64 F)ts:lterm s(lnormt ts)=lterm s ts.
Proof.
induction ts as[|[x a]r IH];[reflexivity|];cbn[lnormt];rewrite YeOh;cbn[lterm];rewrite IH;reflexivity.
Qed.
Definition ladd(L1 L2:lin):lin:=((fst L1+fst L2)%Z,snd L1++snd L2).
Definition lscale(k:Z)(L:lin):lin:=((k*fst L)%Z,map(fun p=>(fst p,(k*snd p)%Z))(snd L)).
Definition lsub(L1 L2:lin):lin:=ladd L1(lscale(-1)L2).
Definition lconst(c:Z):lin:=(c,[]).
Lemma YeOj {F}(s:state 64 F)t1 t2 v1 v2:lterm s t1=Some v1 ->lterm s t2=Some v2 ->lterm s(t1++t2)=Some(v1+v2)%Z.
Proof.
revert v1;induction t1 as[|[x a]r IH];intros v1 E1 E2;cbn[lterm app]in*;[injection E1 as<-;rewrite E2;f_equal;lia|].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E1;destruct(lterm s r)as[t|]eqn:R;[|discriminate E1].
injection E1 as<-;rewrite(IH t eq_refl E2);f_equal;lia.
Qed.
Lemma YeOk {F}(s:state 64 F)k t v:lterm s t=Some v ->lterm s(map(fun p=>(fst p,(k*snd p)%Z))t)=Some(k*v)%Z.
Proof.
revert v;induction t as[|[x a]r IH];intros v E;cbn[lterm map fst snd]in*;[injection E as<-;f_equal;lia|].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E;destruct(lterm s r)as[tr|]eqn:R;[|discriminate E].
injection E as<-;rewrite(IH tr eq_refl);f_equal;lia.
Qed.
Lemma YeOl {F}(s:state 64 F)L1 L2 v1 v2:leval s L1=Some v1 ->leval s L2=Some v2 ->leval s(ladd L1 L2)=Some(v1+v2)%Z.
Proof.
unfold leval,ladd;cbn[fst snd];destruct(lterm s(snd L1))as[t1|]eqn:T1;[|discriminate];destruct(lterm s(snd L2))as[t2|]eqn:T2;[|discriminate].
cbn;intros E1 E2;injection E1 as<-;injection E2 as<-;rewrite(YeOj s _ _ t1 t2 T1 T2);cbn;f_equal;lia.
Qed.
Lemma YeOm {F}(s:state 64 F)k L v:leval s L=Some v ->leval s(lscale k L)=Some(k*v)%Z.
Proof.
unfold leval,lscale;cbn[fst snd];destruct(lterm s(snd L))as[t|]eqn:T;[|discriminate].
cbn;intro E;injection E as<-;rewrite(YeOk s k _ t T);cbn;f_equal;lia.
Qed.
Lemma YZF {F}(s:state 64 F)L1 L2 v1 v2:leval s L1=Some v1 ->leval s L2=Some v2 ->leval s(lsub L1 L2)=Some(v1-v2)%Z.
Proof. intros E1 E2;unfold lsub;rewrite(YeOl s _ _ v1(-1*v2)E1(YeOm s(-1)L2 v2 E2));f_equal;lia. Qed.
  Fixpoint tmax(ie:ienv)(ts:list(varname*Z)):option Z:=match ts with[]=>Some 0%Z|(x,a)::r=>match iget ie x,tmax ie r with Some(lo,hi),Some m=>Some((if(0<=?a)%Z then a*Z.of_N hi else a*Z.of_N lo)+m)%Z|_,_=>None end end.
Fixpoint tmin(ie:ienv)(ts:list(varname*Z)):option Z:=match ts with[]=>Some 0%Z|(x,a)::r=>match iget ie x,tmin ie r with Some(lo,hi),Some m=>Some((if(0<=?a)%Z then a*Z.of_N lo else a*Z.of_N hi)+m)%Z|_,_=>None end end.
Definition lmax(ie:ienv)(L:lin):option Z:=option_map(Z.add(fst L))(tmax ie(lnormt(snd L))).
Definition lmin(ie:ienv)(L:lin):option Z:=option_map(Z.add(fst L))(tmin ie(lnormt(snd L))).
Lemma YeOn {F} ie(s:state 64 F)ts mx mn:iok ie s ->tmax ie ts=Some mx ->tmin ie ts=Some mn ->exists v,lterm s ts=Some v/\(mn<=v<=mx)%Z.
Proof.
intro O;revert mx mn;induction ts as[|[x a]r IH];intros mx mn X N;cbn[tmax tmin lterm]in*.
- injection X as<-;injection N as<-;exists 0%Z;split;[reflexivity|lia].
- destruct(iget ie x)as[[lo hi]|]eqn:G;[|discriminate X].
destruct(tmax ie r)as[mr|];[|discriminate X];destruct(tmin ie r)as[nr|];[|discriminate N].
injection X as<-;injection N as<-.
destruct(IH mr nr eq_refl eq_refl)as(v&Ev&Bv).
destruct(O x lo hi(YdhN _ _ _ G))as(w&Lw&Bw);rewrite Lw,Ev.
exists(a*Z.of_N(w2n w)+v)%Z;split;[reflexivity|].
destruct(Z.leb_spec 0 a);nia.
Qed.
Lemma YeOo ie ts m:tmax ie ts=Some m ->exists n,tmin ie ts=Some n.
Proof.
revert m;induction ts as[|[x a]r IH];intros m X;cbn[tmax tmin]in*;[eauto|].
destruct(iget ie x)as[[lo hi]|];[|discriminate X];destruct(tmax ie r)as[mr|]eqn:R;[|discriminate X].
destruct(IH mr eq_refl)as(n& ->);eauto.
Qed.
Lemma YeOp ie ts m:tmin ie ts=Some m ->exists n,tmax ie ts=Some n.
Proof.
revert m;induction ts as[|[x a]r IH];intros m X;cbn[tmax tmin]in*;[eauto|].
destruct(iget ie x)as[[lo hi]|];[|discriminate X];destruct(tmin ie r)as[mr|]eqn:R;[|discriminate X].
destruct(IH mr eq_refl)as(n& ->);eauto.
Qed.
Lemma YeOq {F} ie(s:state 64 F)L m:iok ie s ->lmax ie L=Some m ->exists v,leval s L=Some v/\(v<=m)%Z.
Proof.
intros O X;unfold lmax in X;destruct(tmax ie(lnormt(snd L)))as[t|]eqn:T;[|discriminate X];injection X as<-.
destruct(YeOo _ _ _ T)as(n&N);destruct(YeOn ie s _ t n O T N)as(v&Ev&Bv).
rewrite YeOi in Ev;exists(fst L+v)%Z;split;[unfold leval;rewrite Ev;reflexivity|lia].
Qed.
Lemma YeOr {F} ie(s:state 64 F)L m:iok ie s ->lmin ie L=Some m ->exists v,leval s L=Some v/\(m<=v)%Z.
Proof.
intros O X;unfold lmin in X;destruct(tmin ie(lnormt(snd L)))as[t|]eqn:T;[|discriminate X];injection X as<-.
destruct(YeOp _ _ _ T)as(n&N);destruct(YeOn ie s _ n t O N T)as(v&Ev&Bv).
rewrite YeOi in Ev;exists(fst L+v)%Z;split;[unfold leval;rewrite Ev;reflexivity|lia].
Qed.
  Definition Y2a {F}(rels:list lin)(s:state 64 F):=forall R,In R rels ->exists v,leval s R=Some v/\(v<=0)%Z.
Definition leq0(ie:ienv)(L:lin):bool:=match lmax ie L with Some m=>(m<=?0)%Z|None=>false end.
End LinDom.
Module LinRel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qq8 Qao Qaa QZ QaG Qll Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qdi Qbs QQ ProtectedGlobal Qae QY.
Import Qds Qhj Qmn QmB QdO QZ Qaa Qi0 Qfd QfK QbD Qaq Qbj Qa9 Qac Qaf QeR QfX QbL QaF QnH QaA Qap Qbm Ql2 Qef.
Import QwZ QgT QlD QmR QmE Qcd Qa2 QkO Qmd Qs8 QcP QwV RunInvCont Qqn Qw7 QiP Qwb.
Import SiteEm Qu8 QvF QiY QlT Qmw QoB Qav QdX QvY PlacedSites Ql1 HandlerFam3 Qul QvQ QuU CoreSites2 QvA QvV Qpx Qug Qq7 QgP QvE QvD QfH QaU Qad Qas Qax Qbw QbE SiteTracker QvW Qrf Qqu Qvl Qam Qjo Qe0 Qh9 Qbf QvP QvM QiQ Qvo Qak Qaj QuG QjF Qfu Qu6 QvT Qc2 Qbn Qn5 Qa6 QeN Qqp QqW Qj9 Qws QvJ Qf7 QeT QaY QaP Qwe QoA Qhc Qbb Qv7 QvK QvX Qo0 CoreSites3 Qa1 QaD Quj Qbz Qex Qco Qvj Qnw QCg QCl QcT Qro QqR QHR Qj6 Qq8 Qag QFq.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ QDZ QGt QHS LinDom QiQ QHR Qex.
Local Opaque Yi guestAst evaluate.
  Definition mults2:list Z:=[1;2;4;8;16]%Z.
Definition ent(ie:ienv)(rels:list lin)(L:lin):bool:=leq0 ie L||existsb(fun R=>existsb(fun t=>leq0 ie(lsub L(lscale t R)))mults2)rels||existsb(fun R1=>existsb(fun R2=>existsb(fun t1=>existsb(fun t2=>leq0 ie(lsub(lsub L(lscale t1 R1))(lscale t2 R2)))mults2)mults2)rels)rels.
Lemma YeOs {F} ie(s:state 64 F)L v:iok ie s ->leq0 ie L=true ->leval s L=Some v ->(v<=0)%Z.
Proof.
intros O E Ev;unfold leq0 in E;destruct(lmax ie L)as[m|]eqn:M;[|discriminate E];apply Z.leb_le in E.
destruct(YeOq ie s L m O M)as(v' &Ev' &B);rewrite Ev in Ev';injection Ev' as<-;lia.
Qed.
Lemma YeOt t:In t mults2 ->(0<=t)%Z.
Proof. unfold mults2;cbn;intuition lia. Qed.
Lemma YeOu {F} ie rels(s:state 64 F)L v:iok ie s ->Y2a rels s ->ent ie rels L=true ->leval s L=Some v ->(v<=0)%Z.
Proof.
intros O R E Ev;unfold ent in E;apply orb_true_iff in E as[E|E];[apply orb_true_iff in E as[E|E]|].
- exact(YeOs ie s L v O E Ev).
- apply existsb_exists in E as(Rr&Ir&E);apply existsb_exists in E as(t&It&E);pose proof(YeOt t It).
destruct(R Rr Ir)as(vr&Er&Br).
pose proof(YeOs ie s _ _ O E(YZF s L _ v(t*vr)Ev(YeOm s t Rr vr Er)));nia.
- apply existsb_exists in E as(R1&I1&E);apply existsb_exists in E as(R2&I2&E).
apply existsb_exists in E as(t1&It1&E);apply existsb_exists in E as(t2&It2&E).
pose proof(YeOt t1 It1);pose proof(YeOt t2 It2).
destruct(R R1 I1)as(v1&E1&B1);destruct(R R2 I2)as(v2&E2&B2).
pose proof(YeOs ie s _ _ O E(YZF s _ _ _(t2*v2)(YZF s L _ v(t1*v1)Ev(YeOm s t1 R1 v1 E1))(YeOm s t2 R2 v2 E2)));nia.
Qed.
Lemma YeOv {F}(s:state 64 F)c:leval s(lconst c)=Some c.
Proof. unfold leval,lconst;cbn;f_equal;lia. Qed.
Definition lx(x:varname):lin:=(0%Z,[(x,1%Z)]).
Lemma YeOw {F}(s:state 64 F)x w:FLOOKUP(locals s)x=Some(ValWord w) ->leval s(lx x)=Some(Z.of_N(w2n w)).
Proof. intro L;unfold leval,lx;cbn[snd fst lterm];rewrite L;cbn[option_map ValWord];f_equal;ring. Qed.
Definition WM:Z:=18446744073709551615%Z.
Definition lbok {F}(s:state 64 F)(p:lin*lin)(w:word 64):=exists a b,leval s(fst p)=Some a/\leval s(snd p)=Some b/\(a<=Z.of_N(w2n w)<=b)%Z.
Definition afb(ie:ienv)(e:exp 64):option(lin*lin):=match aev ie[]e with Some(lo,hi)=>Some(lconst(Z.of_N lo),lconst(Z.of_N hi)) |None=>None end.
Lemma YeOx {F} ie(s:state 64 F)e p v:iok ie s ->afb ie e=Some p ->eval s e=Some v ->exists w,v=ValWord w/\lbok s p w.
Proof.
intros O A E;unfold afb in A;destruct(aev ie[]e)as[[lo hi]|]eqn:Ae;[|discriminate A];injection A as<-.
destruct(YdhO ie[]s O(Ytx s)e lo hi v Ae E)as(w& -> &B);exists w;split;[reflexivity|].
exists(Z.of_N lo),(Z.of_N hi);cbn[fst snd];rewrite !YeOv;split;[reflexivity|split;[reflexivity|lia]].
Qed.
Section LB.
Variable ie:ienv.
Variable R:list lin.
Definition laddc(ra rb:option(lin*lin))(e:exp 64):option(lin*lin):=match ra,rb with|Some(la,ha),Some(lb0,hb)=>if ent ie R(ladd(ladd ha hb)(lconst(-WM)))then Some(ladd la lb0,ladd ha hb)else afb ie e|_,_=>afb ie e end.
Definition lsubc(ra rb:option(lin*lin))(e:exp 64):option(lin*lin):=match ra,rb with|Some(la,ha),Some(lb0,hb)=>if ent ie R(lsub hb la)then Some(lsub la hb,lsub ha lb0)else afb ie e|_,_=>afb ie e end.
Definition lmulc(k:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with|Some(la,ha)=>if ent ie R(ladd(lscale(Z.of_N(w2n k))ha)(lconst(-WM)))then Some(lscale(Z.of_N(w2n k))la,lscale(Z.of_N(w2n k))ha)else afb ie e|None=>afb ie e end.
  Definition lmulsh(k c:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with|Some(_,ha)=>let q:=Z.of_N(w2n k/2^w2n c)in if(w2n c<?64) &&(w2n k mod 2^w2n c=?0) &&ent ie R(ladd(lscale q ha)(lconst(-WM)))then Some(lconst 0,lscale q ha)else afb ie e|None=>afb ie e end.
Definition lshc(c:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with|Some(_,ha)=>if w2n c<?64 then Some(lconst 0,ha)else afb ie e|None=>afb ie e end.
Fixpoint lb(e:exp 64):option(lin*lin):=match e with|Const c=>Some(lconst(Z.of_N(w2n c)),lconst(Z.of_N(w2n c))) |Var Local x=>match iget ie x with Some _=>Some(lx x,lx x) |None=>None end|Op asm.Add[a;b]=>laddc(lb a)(lb b)e|Op asm.Sub[a;b]=>lsubc(lb a)(lb b)e|Panop Mul[a;Const k]=>match a with panLang.Shift ast.Lsr a0(Const c)=>lmulsh k c(lb a0)e|_=>lmulc k(lb a)e end|Panop Mul[Const k;b]=>lmulc k(lb b)e|panLang.Shift ast.Lsr a(Const c)=>lshc c(lb a)e|_=>afb ie e end.
Lemma YeOy {F}(s:state 64 F)a c v:w2n c<64 ->eval s(panLang.Shift ast.Lsr a(Const c))=Some v ->exists wa,eval s a=Some(ValWord wa) /\v=ValWord(word_lsr wa(w2n c)).
Proof.
intro Lc;cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;intro E;exists wa;split;[reflexivity|].
unfold wordLang.word_sh in E;cbn in E;rewrite(proj2(N.leb_gt 64(w2n c))Lc),andb_false_r in E;cbn in E;injection E as<-;reflexivity.
Qed.
Lemma YeOz {F}(s:state 64 F)a k v:eval s(Panop Mul[a;Const k])=Some v ->exists wa,eval s a=Some(ValWord wa) /\v=ValWord(wa*k)%w.
Proof. intro E;destruct(mul_inputs s a k v E)as(wa&Ea& ->);exists wa;split;[exact Ea|reflexivity]. Qed.
Lemma YeP0 {F}(s:state 64 F)k b v:eval s(Panop Mul[Const k;b])=Some v ->exists wa,eval s b=Some(ValWord wa) /\v=ValWord(wa*k)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s b)as[[[wb]| |]|];try discriminate;intros[= <-];exists wb;split;[reflexivity|].
f_equal;apply WORD_MULT_COMM.
Qed.
Section LBS.
Context {F:Type}(s:state 64 F).
Hypothesis Ii:iok ie s.
Hypothesis Rk:Y2a R s.
Definition lbres(a:exp 64)(r:option(lin*lin)):=forall p v,r=Some p ->eval s a=Some v ->exists w,v=ValWord w/\lbok s p w.
Lemma YeP1 a b ra rb:lbres a ra ->lbres b rb ->lbres(Op asm.Add[a;b])(laddc ra rb(Op asm.Add[a;b])).
Proof.
intros Ha Hb p v A E;unfold laddc in A.
destruct ra as[[la ha]|];[|exact(YeOx ie s _ p v Ii A E)];destruct rb as[[lb0 hb]|];[|exact(YeOx ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(YeOx ie s _ p v Ii A E)];injection A as<-.
destruct(YJw s a b v E)as(wa&wb&Ea&Eb& ->).
destruct(Ha _ _ eq_refl Ea)as(xa&Qa&a1&a2&La&Ua&Ba);injection Qa as<-;cbn[fst snd]in La,Ua.
destruct(Hb _ _ eq_refl Eb)as(xb&Qb&b1&b2&Lb&Ub&Bb);injection Qb as<-;cbn[fst snd]in Lb,Ub.
pose proof(YeOu ie R s _ _ Ii Rk En(YeOl s _ _ _ _(YeOl s _ _ _ _ Ua Ub)(YeOv s(-WM))))as W.
exists(wa+wb)%w;split;[reflexivity|];unfold lbok.
rewrite wadd by(unfold WM in W;change(dimword 64)with 18446744073709551616;lia).
exists(a1+b1)%Z,(a2+b2)%Z;cbn[fst snd];split;[exact(YeOl s _ _ _ _ La Lb)|split;[exact(YeOl s _ _ _ _ Ua Ub)|lia]].
Qed.
Lemma YeP2 a b ra rb:lbres a ra ->lbres b rb ->lbres(Op asm.Sub[a;b])(lsubc ra rb(Op asm.Sub[a;b])).
Proof.
intros Ha Hb p v A E;unfold lsubc in A.
destruct ra as[[la ha]|];[|exact(YeOx ie s _ p v Ii A E)];destruct rb as[[lb0 hb]|];[|exact(YeOx ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(YeOx ie s _ p v Ii A E)];injection A as<-.
destruct(YdGl s a b v E)as(wa&wb&Ea&Eb& ->).
destruct(Ha _ _ eq_refl Ea)as(xa&Qa&a1&a2&La&Ua&Ba);injection Qa as<-;cbn[fst snd]in La,Ua.
destruct(Hb _ _ eq_refl Eb)as(xb&Qb&b1&b2&Lb&Ub&Bb);injection Qb as<-;cbn[fst snd]in Lb,Ub.
pose proof(YeOu ie R s _ _ Ii Rk En(YZF s _ _ _ _ Ub La))as W.
assert(Le:w2n wb<=w2n wa)by lia.
exists(wa-wb)%w;split;[reflexivity|];unfold lbok.
rewrite word_sub_w2n by(apply WORD_LS;exact Le).
exists(a1-b2)%Z,(a2-b1)%Z;cbn[fst snd];split;[exact(YZF s _ _ _ _ La Ub)|split;[exact(YZF s _ _ _ _ Ua Lb)|lia]].
Qed.
Lemma YeP3 a k e ra:lbres a ra ->(forall v,eval s e=Some v ->exists wa,eval s a=Some(ValWord wa) /\v=ValWord(wa*k)%w) ->lbres e(lmulc k ra e).
Proof.
intros Ha Ev p v A E;unfold lmulc in A.
destruct ra as[[la ha]|];[|exact(YeOx ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(YeOx ie s _ p v Ii A E)];injection A as<-.
destruct(Ev v E)as(wa&Ea& ->).
destruct(Ha _ _ eq_refl Ea)as(xa&Qa&a1&a2&La&Ua&Ba);injection Qa as<-;cbn[fst snd]in La,Ua.
pose proof(YeOu ie R s _ _ Ii Rk En(YeOl s _ _ _ _(YeOm s _ _ _ Ua)(YeOv s(-WM))))as W.
exists(wa*k)%w;split;[reflexivity|];unfold lbok.
rewrite YYX by(unfold WM in W;change(dimword 64)with 18446744073709551616;nia).
exists(Z.of_N(w2n k)*a1)%Z,(Z.of_N(w2n k)*a2)%Z;cbn[fst snd];split;[exact(YeOm s _ _ _ La)|split;[exact(YeOm s _ _ _ Ua)|nia]].
Qed.
Lemma YeP4 a0 k c ra:lbres a0 ra ->lbres(Panop Mul[panLang.Shift ast.Lsr a0(Const c);Const k])(lmulsh k c ra(Panop Mul[panLang.Shift ast.Lsr a0(Const c);Const k])).
Proof.
intros Ha p v A E;unfold lmulsh in A.
destruct ra as[[la ha]|];[|exact(YeOx ie s _ p v Ii A E)].
destruct((w2n c<?64) &&(w2n k mod 2^w2n c=?0) &&ent ie R _)eqn:Cnd;[|exact(YeOx ie s _ p v Ii A E)];injection A as<-.
repeat rewrite andb_true_iff in Cnd;destruct Cnd as((Lc&Dv) &En);apply N.ltb_lt in Lc;apply N.eqb_eq in Dv.
destruct(YeOz s _ k v E)as(x&Ex& ->);destruct(YeOy s a0 c _ Lc Ex)as(wa&Ea&Qx);injection Qx as ->.
destruct(Ha _ _ eq_refl Ea)as(xa&Qa&a1&a2&La&Ua&Ba);injection Qa as<-;cbn[fst snd]in La,Ua.
set(q:=w2n k/2^w2n c)in*.
pose proof(YeOu ie R s _ _ Ii Rk En(YeOl s _ _ _ _(YeOm s _ _ _ Ua)(YeOv s(-WM))))as W.
assert(P2:2^w2n c<>0)by(apply N.pow_nonzero;discriminate).
assert(Kq:w2n k=q*2^w2n c)by(pose proof(N.div_mod(w2n k)(2^w2n c)P2)as D;unfold q;rewrite Dv in D;lia).
assert(Dl:2^w2n c*(w2n wa/2^w2n c)<=w2n wa)by(pose proof(N.div_mod(w2n wa)(2^w2n c)P2);lia).
assert(Bd:w2n wa/2^w2n c*w2n k<=q*w2n wa)by(rewrite Kq;nia).
assert(Wl:w2n(word_lsr wa(w2n c))=w2n wa/2^w2n c)by apply w2n_lsr.
exists(word_lsr wa(w2n c)*k)%w;split;[reflexivity|];unfold lbok.
rewrite YYX by(rewrite Wl;unfold WM in W;change(dimword 64)with 18446744073709551616;nia).
exists 0%Z,(Z.of_N q*a2)%Z;cbn[fst snd];rewrite YeOv;split;[reflexivity|split;[exact(YeOm s _ _ _ Ua)|]].
rewrite Wl;nia.
Qed.
Lemma YeP5 a c ra:lbres a ra ->lbres(panLang.Shift ast.Lsr a(Const c))(lshc c ra(panLang.Shift ast.Lsr a(Const c))).
Proof.
intros Ha p v A E;unfold lshc in A.
destruct ra as[[la ha]|];[|exact(YeOx ie s _ p v Ii A E)].
destruct(w2n c<?64)eqn:Lc;[|exact(YeOx ie s _ p v Ii A E)];injection A as<-;apply N.ltb_lt in Lc.
destruct(YeOy s a c v Lc E)as(wa&Ea& ->).
destruct(Ha _ _ eq_refl Ea)as(xa&Qa&a1&a2&La&Ua&Ba);injection Qa as<-;cbn[fst snd]in La,Ua.
assert(P2:2^w2n c<>0)by(apply N.pow_nonzero;discriminate).
assert(Dl:w2n wa/2^w2n c<=w2n wa)by(pose proof(N.div_mod(w2n wa)(2^w2n c)P2);nia).
exists(word_lsr wa(w2n c));split;[reflexivity|];unfold lbok;rewrite w2n_lsr.
exists 0%Z,a2;cbn[fst snd];rewrite YeOv;split;[reflexivity|split;[exact Ua|lia]].
Qed.
Ltac afbt A E:=first[exact(YeOx ie s _ _ _ Ii A E)|lazymatch type of A with context[match ?x with _=>_ end]=>destruct x;afbt A E end].
Lemma YeP6:forall e,lbres e(lb e).
Proof.
fix IH 1;intros e p v A E.
destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[lb]in A;try exact(YeOx ie s _ p v Ii A E).
- injection A as<-;cbn[eval]in E;injection E as<-;exists c;split;[reflexivity|].
exists(Z.of_N(w2n c)),(Z.of_N(w2n c));cbn[fst snd];rewrite YeOv;split;[reflexivity|split;[reflexivity|lia]].
- destruct vk;[|exact(YeOx ie s _ p v Ii A E)].
destruct(iget ie x)as[[lo hi]|]eqn:G;[|discriminate A];injection A as<-.
destruct(Ii x lo hi(YdhN _ _ _ G))as(w&L&_);cbn[eval]in E;rewrite L in E;injection E as<-.
exists w;split;[reflexivity|];exists(Z.of_N(w2n w)),(Z.of_N(w2n w));cbn[fst snd];rewrite(YeOw s x w L);split;[reflexivity|split;[reflexivity|lia]].
- destruct bop;try exact(YeOx ie s _ p v Ii A E);destruct l as[|a[|b[|c rest]]];try exact(YeOx ie s _ p v Ii A E).
+exact(YeP1 a b _ _(IH a)(IH b)p v A E).
+exact(YeP2 a b _ _(IH a)(IH b)p v A E).
- destruct pop;destruct l as[|a[|b[|c rest]]];try exact(YeOx ie s _ p v Ii A E).
2:{ pose proof(IH a)as IHa;pose proof(IH b)as IHb.
destruct b as[k|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf b0 c0| | |].
1:{ destruct a as[k'|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf a0 c0| | |];try exact(YeP3 _ k _ _ IHa(YeOz s _ k)p v A E).
destruct sf;try exact(YeP3 _ k _ _ IHa(YeOz s _ k)p v A E).
destruct c0 as[c|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf b0 c0| | |];try exact(YeP3 _ k _ _ IHa(YeOz s _ k)p v A E).
exact(YeP4 a0 k c _(IH a0)p v A E). }
all:destruct a as[k|vk2 y2|es2|i2 e3|nm2 fl2|fn2 e3|sh2 e3|e3|e3|bop2 l2|pop2 l2|cm2 e3 e4|sf2 a0 c2| | |];first[exact(YeOx ie s _ p v Ii A E)|exact(YeP3 _ k _ _ IHb(YeP0 s k _)p v A E)]. }
all:afbt A E.
- destruct sf;try exact(YeOx ie s _ p v Ii A E).
destruct e2 as[c|vk y|es|i e3|nm fl|fn e3|sh e3|e3|e3|bop l|pop l|cm e3 e4|sf e3 e4| | |];try exact(YeOx ie s _ p v Ii A E).
exact(YeP5 e1 c _(IH e1)p v A E).
Qed.
End LBS.
End LB.
  Lemma cmp_words {F}(s:state 64 F)c a b w:eval s(Cmp c a b)=Some(ValWord w) ->exists wa wb,eval s a=Some(ValWord wa) /\eval s b=Some(ValWord wb) /\w=(if asm.word_cmp c wa wb then n2w 1 else n2w 0).
Proof.
cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;destruct(eval s b)as[[[wb]| |]|];try discriminate.
intro E;injection E as<-;exists wa,wb;auto.
Qed.
Lemma one_nz:(n2w 1:word 64)<>n2w 0.
Proof. intro Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q. Qed.
Definition grel(pos:bool)(ie:ienv)(R:list lin)(g:exp 64):list lin:=match g with|Cmp c a b=>match lb ie R a,lb ie R b with|Some(la,ha),Some(lb0,hb)=>let lt:=[ladd(lsub la hb)(lconst 1)]in let ge:=[lsub lb0 ha]in let nz:=match b with Const k=>if w2n k=?0 then[lsub(lconst 1)ha]else[] |_=>[]end in match c,pos with|asm.Lower,true|asm.NotLower,false=>lt|asm.Lower,false|asm.NotLower,true=>ge|asm.Equal,true|asm.NotEqual,false=>[lsub la hb;lsub lb0 ha] |asm.Equal,false|asm.NotEqual,true=>nz|_,_=>[]end|_,_=>[]end|_=>[]end.
Lemma YeP7 {F} ie R(s:state 64 F)pos g w:iok ie s ->Y2a R s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->Y2a(grel pos ie R g)s.
Proof.
intros Ii Rk G P L I;destruct g as[ | | | | | | | | | | |c a b| | | |];try destruct I.
cbn[grel]in I;destruct(cmp_words s c a b w G)as(wa&wb&Ea&Eb& ->).
destruct(lb ie R a)as[[la ha]|]eqn:Aa;[|destruct I];destruct(lb ie R b)as[[lb0 hb]|]eqn:Ab;[|destruct I].
destruct(YeP6 ie R s Ii Rk a _ _ Aa Ea)as(xa&Qa&a1&a2&La&Ua&Ba);injection Qa as<-;cbn[fst snd]in La,Ua.
destruct(YeP6 ie R s Ii Rk b _ _ Ab Eb)as(xb&Qb&b1&b2&Lb&Ub&Bb);injection Qb as<-;cbn[fst snd]in Lb,Ub.
assert(Cp:pos=asm.word_cmp c wa wb).
{ rewrite P;destruct(asm.word_cmp c wa wb).
- destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(one_nz Q)|reflexivity].
- rewrite(proj2(bool_decide_spec((n2w 0:word 64)=n2w 0))eq_refl);reflexivity. }
clear P G;subst pos.
assert(LT:asm.word_cmp asm.Lower wa wb=true ->exists v,leval s(ladd(lsub la hb)(lconst 1))=Some v/\(v<=0)%Z).
{ intro T;change(word_lo wa wb=true)in T;apply WORD_LO in T;exists(a1-b2+1)%Z;split;[exact(YeOl s _ _ _ _(YZF s _ _ _ _ La Ub)(YeOv s 1))|lia]. }
assert(GE:asm.word_cmp asm.Lower wa wb=false ->exists v,leval s(lsub lb0 ha)=Some v/\(v<=0)%Z).
{ intro T;change(word_lo wa wb=false)in T;assert(N:w2n wb<=w2n wa)by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wa wb)Q)in T;discriminate T).
exists(b1-a2)%Z;split;[exact(YZF s _ _ _ _ Lb Ua)|lia]. }
assert(EQ:wa=wb ->forall L,In L[lsub la hb;lsub lb0 ha] ->exists v,leval s L=Some v/\(v<=0)%Z).
{ intros Q L0[<-|[<-|[]]];subst wb;[exists(a1-b2)%Z|exists(b1-a2)%Z];(split;[apply YZF;assumption|lia]). }
assert(NZ:wa<>wb ->forall L,In L(match b with Const k=>if w2n k=?0 then[lsub(lconst 1)ha]else[] |_=>[]end) ->exists v,leval s L=Some v/\(v<=0)%Z).
{ intros Q L0 I0;destruct b as[k| | | | | | | | | | | | | | |];try destruct I0;destruct(w2n k=?0)eqn:K;[|destruct I0].
destruct I0 as[<-|[]];apply N.eqb_eq in K;cbn[eval]in Eb;injection Eb as ->.
assert(Ne:w2n wa<>0)by(intro Z0;apply Q;apply w2n_11;rewrite Z0,K;reflexivity).
exists(1-a2)%Z;split;[exact(YZF s _ _ _ _(YeOv s 1)Ua)|lia]. }
destruct c;cbn[asm.word_cmp]in I|-*.
- destruct(bool_decide(wa=wb))eqn:Q;cbn in I.
+exact(EQ(proj1(bool_decide_spec _)Q)L I).
+exact(NZ(fun E=>ltac:(rewrite(proj2(bool_decide_spec _)E)in Q;discriminate Q))L I).
- destruct(word_lo wa wb)eqn:T;cbn in I;destruct I as[<-|[]];[exact(LT T)|exact(GE T)].
- first[destruct I|destruct(word_lt wa wb);destruct I].
- first[destruct I|destruct(bool_decide((wa&&wb)%w=n2w 0));destruct I].
- destruct(bool_decide(wa=wb))eqn:Q;cbn in I.
+exact(EQ(proj1(bool_decide_spec _)Q)L I).
+exact(NZ(fun E=>ltac:(rewrite(proj2(bool_decide_spec _)E)in Q;discriminate Q))L I).
- destruct(word_lo wa wb)eqn:T;cbn in I;destruct I as[<-|[]];[exact(LT T)|exact(GE T)].
- first[destruct I|destruct(word_lt wa wb);destruct I].
- first[destruct I|destruct(bool_decide((wa&&wb)%w=n2w 0));destruct I].
Qed.
  Definition memv(y:varname)(L:lin):bool:=existsb(fun t=>bool_decide(fst t=y))(snd L).
Lemma YeP8 y k L:memv y(lscale k L)=memv y L.
Proof. unfold memv,lscale;cbn[snd];induction(snd L)as[|[x a]r IH];cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma YeP9 y A B:memv y(ladd A B)=memv y A||memv y B.
Proof. unfold memv,ladd;cbn[snd];apply existsb_app. Qed.
Lemma YePA y A B:memv y A=false ->memv y B=false ->memv y(lsub A B)=false.
Proof. intros MA MB;unfold lsub;rewrite YeP9,YeP8,MA,MB;reflexivity. Qed.
Lemma YePB {F}(s u:state 64 F)ts:(forall k,In k(map fst ts) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->lterm u ts=lterm s ts.
Proof.
induction ts as[|[x a]r IH];intro K;[reflexivity|];cbn[lterm].
rewrite(K x(or_introl eq_refl)),IH by(intros k I;exact(K k(or_intror I)));reflexivity.
Qed.
Lemma YePC {F}(s u:state 64 F)L:(forall k,In k(map fst(snd L)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->leval u L=leval s L.
Proof. intro K;unfold leval;rewrite(YePB s u _ K);reflexivity. Qed.
Lemma YePD y L k:memv y L=false ->In k(map fst(snd L)) ->y<>k.
Proof.
intros M I Q;subst k;apply in_map_iff in I as([x a] &Eq&I);cbn in Eq;subst x.
assert(T:memv y L=true)by(apply existsb_exists;exists(y,a);split;[exact I|apply bool_decide_spec;reflexivity]).
rewrite T in M;discriminate M.
Qed.
Lemma YePE {F}(s:state 64 F)y v L:memv y L=false ->leval(set_var y v s)L=leval s L.
Proof. intro M;apply YePC;intros k I;apply Yg7;exact(YePD y L k M I). Qed.
Definition lkeep(pr:varname->bool)(L:lin):bool:=forallb pr(map fst(snd L)).
Lemma YePF {F}(s u:state 64 F)pr L:lkeep pr L=true ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->leval u L=leval s L.
Proof. intros P K;apply YePC;intros k I;apply K;unfold lkeep in P;rewrite forallb_forall in P;exact(P k I). Qed.
  Definition rmE:=list(varname*lin).
Definition okRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\(Z.of_N(w2n px)+v<=Z.of_N H)%Z.
Definition YePG(env:renv)(rm:rmE)(x:varname):list lin:=map(fun e=>lconst(Z.of_N(snd e)))(filter(fun e=>bool_decide(fst e=x))env) ++map snd(filter(fun e=>bool_decide(fst e=x))rm).
Lemma YePH {F} H env rm(s:state 64 F)x L px:okH H env s ->okRm H rm s ->In L(YePG env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\(Z.of_N(w2n px)+v<=Z.of_N H)%Z.
Proof.
intros O Om I Lx;unfold YePG in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- &I);apply filter_In in I as(I&B);apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite YeOv;split;[reflexivity|];pose proof(O x c px I Lx);lia.
- exact(Om x c px I Lx).
Qed.
Definition pdec(e:exp 64):option(varname*exp 64):=match e with|Var Local x=>Some(x,Const(n2w 0)) |Op asm.Add[Var Local x;o]=>Some(x,o) |_=>None end.
Lemma YePI {F}(s:state 64 F)e x o d:pdec e=Some(x,o) ->eval s e=Some(ValWord d) ->exists px ov,FLOOKUP(locals s)x=Some(ValWord px) /\eval s o=Some(ValWord ov) /\d=(px+ov)%w.
Proof.
intros P E;destruct e as[ |vk y| | | | | | | |bop l| | | | | |];cbn in P;try discriminate P.
- destruct vk;[|discriminate P];injection P as<- <-;cbn[eval]in E;exists d,(n2w 0);split;[exact E|split;[reflexivity|]].
rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct bop;try discriminate P;destruct l as[|a[|b[|c rest]]];try discriminate P;destruct a as[ |vk y| | | | | | | | | | | | | |];try discriminate P;destruct vk;try discriminate P;injection P as<- <-.
destruct(YJw s _ _ _ E)as(px&ov&Ex&Eo&Q);injection Q as ->;cbn[eval]in Ex.
exists px,ov;auto.
Qed.
Lemma YePJ(px ov:word 64)(H:N)(lx uo n:Z):H<dimword 64 ->(Z.of_N(w2n px)+lx<=Z.of_N H)%Z ->(Z.of_N(w2n ov)<=uo)%Z ->(uo+n-lx<=0)%Z ->(0<=n)%Z ->w2n(px+ov)%w=w2n px+w2n ov/\(Z.of_N(w2n(px+ov)%w)+n<=Z.of_N H)%Z.
Proof. intros Hd A B C D;assert(W:w2n px+w2n ov<dimword 64)by lia;rewrite(wadd px ov W);split;[reflexivity|lia]. Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Definition pokR(de:exp 64)(n:Z):bool:=match pdec de with|Some(x,o)=>match lb ie R o with Some(_,Uo)=>existsb(fun Lx=>ent ie R(ladd(lsub Uo Lx)(lconst n)))(YePG env rm x) |None=>false end|None=>false end.
Lemma pokR_sound {F} H(s:state 64 F)de n d:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->Y2a R s ->pokR de n=true ->(0<=n)%Z ->eval s de=Some(ValWord d) ->(Z.of_N(w2n d)+n<=Z.of_N H)%Z.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&En).
destruct(YePI s de x o d Pd E)as(px&ov&Lx' &Eo& ->).
destruct(YePH H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YeP6 ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YeOu ie R s _ _ Ii Rk En(YeOl s _ _ _ _(YZF s _ _ _ _ Ub Ex)(YeOv s n)))as W.
exact(proj2(YePJ px ov H vx b n Hd Bx(proj2 Bo)ltac:(lia)Np)).
Qed.
  Definition drm(y:varname)(e:exp 64):rmE:=match pdec e with|Some(x,o)=>if bool_decide(x=y)then[]else match lb ie R o with|Some(_,Uo)=>if memv y Uo then[]else flat_map(fun Lx=>if negb(memv y Lx) &&ent ie R(lsub Uo Lx)then[(y,lsub Lx Uo)]else[])(YePG env rm x) |None=>[]end|None=>[]end.
Lemma YePK {F} H(s:state 64 F)y e val:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->Y2a R s ->eval s e=Some val ->okRm H(drm y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0&I0&I);destruct(negb(memv y L0) &&ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as<- <-;apply andb_true_iff in C as(M0&En);apply negb_true_iff in M0.
rewrite YoO in Lx;injection Lx as ->.
destruct(YePI s e x0 o px Pd E)as(p0&ov&Lx0&Eo&Qd).
destruct(YePH H env rm s x0 L0 p0 O Om I0 Lx0)as(vx&Ex&Bx).
destruct(YeP6 ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YeOu ie R s _ _ Ii Rk En(YZF s _ _ _ _ Ub Ex))as W.
destruct(YePJ p0 ov H vx b 0 Hd Bx(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists(vx-b)%Z;split;[|rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false)by exact(YePA y L0 Uo M0 My).
rewrite(YePE s y _ _ Ml);exact(YZF s _ _ _ _ Ex Ub).
Qed.
End Rooms.
  Definition drel(y:varname)(e:exp 64)(ie:ienv)(R:list lin):list lin:= (match lb ie R e with Some(L,U)=>if memv y L||memv y U then[]else[lsub(lx y)U;lsub L(lx y)] |None=>[]end) ++ (match e with panLang.Shift ast.Lsr a(Const c)=>match lb ie R a with|Some(La,Ua)=>if(w2n c<?64) &&negb(memv y La||memv y Ua)then let m:=Z.of_N(2^w2n c)in[lsub(lscale m(lx y))Ua;ladd(lsub La(lscale m(lx y)))(lconst(1-m))]else[] |None=>[]end|_=>[]end).
Lemma YePL {F} ie R(s:state 64 F)y e val:iok ie s ->Y2a R s ->eval s e=Some val ->Y2a(drel y e ie R)(set_var y val s).
Proof.
intros Ii Rk E L I;unfold drel in I;apply in_app_or in I as[I|I].
- destruct(lb ie R e)as[[Lf Uf]|]eqn:Lb;[|destruct I];destruct(memv y Lf||memv y Uf)eqn:M;[destruct I|];apply orb_false_iff in M as(ML&MU).
destruct(YeP6 ie R s Ii Rk e _ _ Lb E)as(w& -> &a&b&La&Ua&Bw);cbn[fst snd]in La,Ua.
pose proof(YeOw(set_var y(ValWord w)s)y w(YoO s y _))as Ly.
rewrite<-(YePE s y(ValWord w)_ ML)in La;rewrite<-(YePE s y(ValWord w)_ MU)in Ua.
destruct I as[<-|[<-|[]]];[exists(Z.of_N(w2n w)-b)%Z|exists(a-Z.of_N(w2n w))%Z];(split;[apply YZF;assumption|lia]).
- destruct e as[ | | | | | | | | | | | |sf a c0| | |];try destruct I;destruct sf;try destruct I;destruct c0 as[c| | | | | | | | | | | | | | |];try destruct I.
destruct(lb ie R a)as[[La Ua]|]eqn:Lb;[|destruct I];destruct((w2n c<?64) &&negb(memv y La||memv y Ua))eqn:C;[|destruct I].
apply andb_true_iff in C as(Lc&M);apply N.ltb_lt in Lc;apply negb_true_iff,orb_false_iff in M as(ML&MU).
destruct(YeOy s a c val Lc E)as(wa&Ea& ->).
destruct(YeP6 ie R s Ii Rk a _ _ Lb Ea)as(x&Q&a1&b1&La' &Ua' &Bw);injection Q as<-;cbn[fst snd]in La',Ua'.
set(u:=set_var y(ValWord(word_lsr wa(w2n c)))s).
pose proof(YeOw u y _(YoO s y _))as Ly;rewrite w2n_lsr in Ly.
rewrite<-(YePE s y(ValWord(word_lsr wa(w2n c)))_ ML)in La';rewrite<-(YePE s y(ValWord(word_lsr wa(w2n c)))_ MU)in Ua';fold u in La',Ua'.
assert(P2:2^w2n c<>0)by(apply N.pow_nonzero;discriminate).
pose proof(N.div_mod(w2n wa)(2^w2n c)P2)as D;pose proof(N.mod_lt(w2n wa)(2^w2n c)P2)as Ml.
set(m:=Z.of_N(2^w2n c))in*;set(qq:=w2n wa/2^w2n c)in*.
destruct I as[<-|[<-|[]]].
+exists(m*Z.of_N qq-b1)%Z;split;[exact(YZF u _ _ _ _(YeOm u m _ _ Ly)Ua')|unfold m;lia].
+exists(a1-m*Z.of_N qq+(1-m))%Z;split;[exact(YeOl u _ _ _ _(YZF u _ _ _ _ La'(YeOm u m _ _ Ly))(YeOv u _))|unfold m;lia].
Qed.
  Definition plin:=(Z*list(nat*Z))%type.
Fixpoint pvt(vs:list(panSem.v 64))(ts:list(nat*Z)):option Z:=match ts with[]=>Some 0%Z|(i,a)::r=>match nth_error vs i,pvt vs r with Some(Val(Word w)),Some t=>Some(a*Z.of_N(w2n w)+t)%Z|_,_=>None end end.
Definition pval(P:plin)(vs:list(panSem.v 64)):option Z:=option_map(Z.add(fst P))(pvt vs(snd P)).
Section PSub.
Variable ie:ienv.
Variable R:list lin.
Variable args:list(exp 64).
Fixpoint psubt(up:bool)(ts:list(nat*Z)):option lin:=match ts with[]=>Some(lconst 0) |(i,a)::r=>match nth_error args i with|Some e=>match lb ie R e,psubt up r with Some(L,U),Some T=>Some(ladd(lscale a(if Bool.eqb up(0<=?a)%Z then U else L))T) |_,_=>None end|None=>None end end.
Definition psub(up:bool)(P:plin):option lin:=option_map(ladd(lconst(fst P)))(psubt up(snd P)).
Lemma YePM {F}(s:state 64 F)vs up ts T:iok ie s ->Y2a R s ->extra.OPT_MMAP(eval s)args=Some vs ->psubt up ts=Some T ->exists pv t,pvt vs ts=Some pv/\leval s T=Some t/\(if up then pv<=t else t<=pv)%Z.
Proof.
intros Ii Rk Av;revert T;induction ts as[|[i a]r IH];intros T P;cbn[psubt pvt]in*.
- injection P as<-;exists 0%Z,0%Z;rewrite YeOv;split;[reflexivity|split;[reflexivity|destruct up;lia]].
- destruct(nth_error args i)as[e|]eqn:Ni;[|discriminate P];destruct(lb ie R e)as[[L U]|]eqn:Lb;[|discriminate P].
destruct(psubt up r)as[T0|];[|discriminate P];injection P as<-.
destruct(IH T0 eq_refl)as(pv&t&Pv&Et&Bt).
destruct(mmap_nth _ _ _ i e Av Ni)as(v&Nv&Ev).
destruct(YeP6 ie R s Ii Rk e _ _ Lb Ev)as(w& -> &l&u&El&Eu&Bw);cbn[fst snd]in El,Eu.
rewrite Nv,Pv;exists(a*Z.of_N(w2n w)+pv)%Z.
destruct up,(0<=?a)%Z eqn:Sa;cbn[Bool.eqb]; [exists(a*u+t)%Z|exists(a*l+t)%Z|exists(a*l+t)%Z|exists(a*u+t)%Z]; (split;[reflexivity|split;[apply YeOl;[apply YeOm|];assumption|]]); [apply Z.leb_le in Sa|apply Z.leb_gt in Sa|apply Z.leb_le in Sa|apply Z.leb_gt in Sa];nia.
Qed.
Lemma YePN {F}(s:state 64 F)vs up P T:iok ie s ->Y2a R s ->extra.OPT_MMAP(eval s)args=Some vs ->psub up P=Some T ->exists pv t,pval P vs=Some pv/\leval s T=Some t/\(if up then pv<=t else t<=pv)%Z.
Proof.
intros Ii Rk Av P0;unfold psub in P0;destruct(psubt up(snd P))as[T0|]eqn:Ps;[|discriminate P0];injection P0 as<-.
destruct(YePM s vs up _ T0 Ii Rk Av Ps)as(pv&t&Pv&Et&Bt).
exists(fst P+pv)%Z,(fst P+t)%Z;unfold pval;rewrite Pv;split;[reflexivity|split;[|destruct up;lia]].
exact(YeOl s _ _ _ _(YeOv s _)Et).
Qed.
End PSub.
Definition YUl(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->exists pv,pval(snd jp)vs=Some pv/\(Z.of_N(w2n p)+pv<=Z.of_N H)%Z.
Definition YePO(P:plin)(vs:list(panSem.v 64)):=exists pv,pval P vs=Some pv/\(pv<=0)%Z.
Definition prelok(env:renv)(rm:rmE)(ie:ienv)(R:list lin)(args:list(exp 64))(jp:nat*plin):bool:=match nth_error args(fst jp)with|Some e=>match pdec e,psub ie R args true(snd jp)with|Some(x,o),Some U=>match lb ie R o with|Some(_,Uo)=>existsb(fun Lx=>ent ie R(lsub Uo Lx) &&ent ie R(lsub(ladd Uo U)Lx))(YePG env rm x) |None=>false end|_,_=>false end|None=>false end.
Definition prrok(ie:ienv)(R:list lin)(args:list(exp 64))(P:plin):bool:=match psub ie R args true P with Some U=>ent ie R U|None=>false end.
Lemma YePP {F} H env rm ie R(s:state 64 F)args vs jp:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->Y2a R s ->extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->YUl H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&C);apply andb_true_iff in C as(E1&E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
destruct(YePI s e x o p Pd Ev)as(px&ov&Lx' &Eo& ->).
destruct(YePH H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YeP6 ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
destruct(YePN ie R args s vs true _ U Ii Rk Av Ps)as(pv&u&Pv&Eu&Bu).
pose proof(YeOu ie R s _ _ Ii Rk E1(YZF s _ _ _ _ Ub Ex))as W1.
pose proof(YeOu ie R s _ _ Ii Rk E2(YZF s _ _ _ _(YeOl s _ _ _ _ Ub Eu)Ex))as W2.
destruct(YePJ px ov H vx b 0 Hd Bx(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists pv;split;[exact Pv|rewrite Ad;lia].
Qed.
Lemma YePQ {F} ie R(s:state 64 F)args vs P:iok ie s ->Y2a R s ->extra.OPT_MMAP(eval s)args=Some vs ->prrok ie R args P=true ->YePO P vs.
Proof.
intros Ii Rk Av C;unfold prrok in C;destruct(psub ie R args true P)as[U|]eqn:Ps;[|discriminate C].
destruct(YePN ie R args s vs true P U Ii Rk Av Ps)as(pv&u&Pv&Eu&Bu).
pose proof(YeOu ie R s U u Ii Rk C Eu);exists pv;split;[exact Pv|lia].
Qed.
  Definition YePR(y:varname)(ie:ienv)(R:list lin)(args:list(exp 64))(rr:list(plin*Z)):list lin:=flat_map(fun pb=>match psub ie R args false(fst pb)with Some Lp=>if memv y Lp then[]else[ladd Lp(lscale(snd pb)(lx y))] |None=>[]end)rr.
Lemma YePS {F} ie R(s:state 64 F)args vs y rr(u:state 64 F):iok ie s ->Y2a R s ->extra.OPT_MMAP(eval s)args=Some vs -> (forall pb,In pb rr ->exists w pv,FLOOKUP(locals u)y=Some(ValWord w) /\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z) -> (forall k,k<>y ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->Y2a(YePR y ie R args rr)u.
Proof.
intros Ii Rk Av Hr K L I;apply in_flat_map in I as(pb&Ipb&I).
destruct(psub ie R args false(fst pb))as[Lp|]eqn:Ps;[|destruct I];destruct(memv y Lp)eqn:M;[destruct I|];destruct I as[<-|[]].
destruct(YePN ie R args s vs false _ Lp Ii Rk Av Ps)as(pv&t&Pv&Et&Bt).
destruct(Hr pb Ipb)as(w&pv' &Ly&Pv' &B);rewrite Pv in Pv';injection Pv' as<-.
assert(Et':leval u Lp=Some t)by(rewrite(YePC s u Lp(fun k I=>K k(fun Q=>YePD y Lp k M I(eq_sym Q))));exact Et).
exists(t+snd pb*Z.of_N(w2n w))%Z;split;[exact(YeOl u _ _ _ _ Et'(YeOm u _ _ _(YeOw u y w Ly)))|nia].
Qed.
End LinRel.
Module QGO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qq8 Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiY PlacedSites Ql1 HandlerFam3 Qul CoreSites2 Qpx SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qj9 Qws QaP QoA Qbb QvK Qo0 CoreSites3 Qex QcT Qro QqR Qj6 Qq8.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ QDZ QGt QHS LinDom LinRel QvK Qex.
Local Opaque Yi guestAst evaluate.
  Definition lrE:=(rmE*list lin)%type.
Definition okR {F} H(lr:lrE)(s:state 64 F):=okRm H(fst lr)s/\Y2a(snd lr)s.
Definition ckR(pr:varname->bool)(lr:lrE):lrE:=(filter(fun e=>pr(fst e) &&lkeep pr(snd e))(fst lr),filter(lkeep pr)(snd lr)).
Lemma okR_keep {F} H lr pr(s u:state 64 F):okR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okR H(ckR pr lr)u.
Proof.
intros(Om&Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(Px&PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YePF s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I&P);destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YePF s u pr L P K);exact Ev|exact B].
Qed.
Lemma filter_idem {A}(f:A->bool)l:filter f(filter f l)=filter f l.
Proof. induction l as[|a r IH];cbn;[reflexivity|];destruct(f a)eqn:E;cbn;[rewrite E,IH|rewrite IH];reflexivity. Qed.
Lemma ckR_idem pr lr:ckR pr(ckR pr lr)=ckR pr lr.
Proof. unfold ckR;cbn[fst snd];rewrite !filter_idem;reflexivity. Qed.
Lemma okR_same {F} H lr(s u:state 64 F):locals u=locals s ->okR H lr s ->okR H lr u.
Proof.
intros Q(Om&Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YePC s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YePC s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma okR_nil {F} H(s:state 64 F):okR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma YePT {F} A B(s:state 64 F):Y2a A s ->Y2a B s ->Y2a(A++B)s.
Proof. intros RA RB L I;apply in_app_or in I as[I|I];[exact(RA L I)|exact(RB L I)]. Qed.
Definition gaddR(pos:bool)(ie:ienv)(g:exp 64)(lr:lrE):lrE:=(fst lr,grel pos ie(snd lr)g++snd lr).
Lemma gaddR_ok {F} H ie lr(s:state 64 F)pos g w:iok ie s ->okR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->okR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om&Rk)G P;split;[exact Om|exact(YePT _ _ s(YeP7 ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Definition decR(y:varname)(e:exp 64)(env:renv)(ie:ienv)(lr:lrE):lrE:=let b:=ckR(neqv y)lr in(drm env(fst lr)ie(snd lr)y e++fst b,drel y e ie(snd lr)++snd b).
Lemma okRm_app {F} H A B(s:state 64 F):okRm H A s ->okRm H B s ->okRm H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma decR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->eval s e=Some val ->okR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om&Rk)E;pose proof(okR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>Yg7 s y val k(YsR y k K)))as(Om' &Rk').
split;[exact(okRm_app H _ _ _(YePK env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(YePT _ _ _(YePL ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
  Definition lbi(ie:ienv)(R:list lin)(e:exp 64):option(N*N):=match lb ie R e with|Some(L,U)=>match lmin ie L,lmax ie U with Some lo,Some hi=>Some(Z.to_N lo,Z.to_N hi) |_,_=>None end|None=>None end.
Lemma YePU {F} ie R(s:state 64 F)e lo hi v:iok ie s ->Y2a R s ->lbi ie R e=Some(lo,hi) ->eval s e=Some v ->exists w,v=ValWord w/\lo<=w2n w<=hi.
Proof.
intros Ii Rk B E;unfold lbi in B;destruct(lb ie R e)as[[L U]|]eqn:Lb;[|discriminate B].
destruct(lmin ie L)as[l|]eqn:Ml;[|discriminate B];destruct(lmax ie U)as[h|]eqn:Mh;[|discriminate B];injection B as<- <-.
destruct(YeP6 ie R s Ii Rk e _ _ Lb E)as(w& -> &a&b&La&Ub&Bw);cbn[fst snd]in La,Ub.
destruct(YeOr ie s L l Ii Ml)as(a' &La' &Ba);rewrite La in La';injection La' as<-.
destruct(YeOq ie s U h Ii Mh)as(b' &Ub' &Bb);rewrite Ub in Ub';injection Ub' as<-.
exists w;split;[reflexivity|lia].
Qed.
Definition iassignR(ie:ienv)(R:list lin)(y:varname)(e:exp 64):ienv:=match xval ie e,aev ie[]e with|None,None=>match lbi ie R e with Some b=>iset ie y b|None=>iassignA ie y e end|_,_=>iassignA ie y e end.
Lemma iassignR_ok {F}(s:state 64 F)y e val ie R:iok ie s ->Y2a R s ->eval s e=Some val ->iok(iassignR ie R y e)(set_var y val s).
Proof.
intros Ii Rk E;unfold iassignR.
destruct(xval ie e),(aev ie[]e);try exact(iassignA_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)s y e val ie Ii E).
destruct(lbi ie R e)as[[lo hi]|]eqn:B;[|exact(iassignA_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)s y e val ie Ii E)].
destruct(YePU ie R s e lo hi val Ii Rk B E)as(w& -> &Bw);exact(YdhQ y(lo,hi)ie s w Ii Bw).
Qed.
  Definition postR(ie:ienv)(p:prog 64)(lr:lrE):lrE:=let K:=fun k=>keeps_local k p in let b:=ckR K lr in match p with|If g a _=>if exitsS(refT[]g ie)a then(fst b,filter(lkeep K)(grel false ie(snd lr)g)++snd b)else b|_=>b end.
Lemma postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->okR H lr s ->evaluate(p,s)=(None,t) ->okR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k)by(intros k K;exact(YeJ k(p,s)K None t E(or_introl eq_refl))).
pose proof(okR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(Ytx s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om&Rk);destruct Df as(Om' &Rk');split;[exact Om'|].
apply YePT;[|exact Rk'].
pose proof(YeP7 ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I&Pk);destruct(Gr L I)as(v&Ev&B);exists v;split;[rewrite(YePF s t _ L Pk Kp);exact Ev|exact B].
Qed.
Definition ptrans(f:funname)(P:plin):lin:=(fst P,map(fun t=>(pname f(fst t),snd t))(snd P)).
Section ProvR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Definition iargR(ie:ienv)(R:list lin)(args:list(exp 64))(jb:nat*(N*N)):bool:=match nth_error args(fst jb)with|Some x=>match lbi ie R x with Some(l,h)=>(fst(snd jb)<=?l) &&(h<=?snd(snd jb)) |None=>false end|None=>false end.
Definition altokR(env ix:renv)(ie:ienv)(R:list lin)(args:list(exp 64))(al:list(nat*N)*list(nat*(N*N))):bool:=forallb(fun jr=>match nth_error args(fst jr)with Some e=>YQG stat env(ixi ie++ix)(csub ie e)(snd jr) |None=>false end)(fst al) &&forallb(iargR ie R args)(snd al).
Definition prelokS(env ix:renv)(ie:ienv)(R:list lin)(args:list(exp 64))(jp:nat*plin):bool:=match nth_error args(fst jp),psub ie R args true(snd jp)with|Some e,Some U=>match lmax ie U with Some c=>YQG stat env(ixi ie++ix)(csub ie e)(Z.to_N c) |None=>false end|_,_=>false end.
Definition cokR(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:= (if isW f then true else inS f&&existsb(altokR env ix ie(snd lr)args)(alts f)) &&forallb(fun jp=>prelok env(fst lr)ie(snd lr)args jp||prelokS env ix ie(snd lr)args jp)(prel f) &&forallb(prrok ie(snd lr)args)(prr f).
Definition cbdcR(y f:funname)(args:list(exp 64))(env:renv)(ie:ienv)(lr:lrE):lrE:=let b:=ckR(neqv y)lr in let am:=if bool_decide(f=strlit "alloc")then match args with| [a]=>match lb ie(snd lr)a with Some(La,_)=>if memv y La then[]else[(y,La)] |None=>[]end|_=>[]end else[]in(am++fst b,YePR y ie(snd lr)args(rrel f)++snd b).
Fixpoint chkR(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>chkR se env lr ix ie a&&(exitsS ie a||chkR se(ck(fun k=>keeps_local k a)env)(postR ie a lr)(ck(fun k=>keeps_local k a)ix)(postS ie a)b) |If g a b=>match gdec ie g with Some true=>chkR se env(gaddR true ie g lr)ix(refT[]g ie)a|Some false=>chkR se env(gaddR false ie g lr)ix(refFS g ie)b|None=>chkR se env(gaddR true ie g lr)ix(refT[]g ie)a&&chkR se env(gaddR false ie g lr)ix(refFS g ie)b end|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with|Some J=>chkR se(ck(fun k=>keeps_local k b)env)(gaddR true J g(ckR(fun k=>keeps_local k b)lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end|Dec y sh e b=>chkR((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b|DecCall y sh f args b=>cokR env lr ix ie f args&&chkR((y,sh)::se)(cbdcA y f args env ie)(cbdcR y f args env ie lr)(ck(neqv y)ix) (match rets f args ie with Some bd=>iset ie y bd|None=>ikill y ie end)b|panLang.Call o f args=>cokR env lr ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkR(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h|_=>true end|panLang.Store de dv=>match YjY de with Some _=>true|None=>match vsize se dv with Some n=>pokA stat env ix ie de(8*n) ||pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end|StoreByte de _=>pokA stat env ix ie de 1||pokR env(fst lr)ie(snd lr)de 1|_=>true end.
Definition lr0(f:funname):lrE:=(map(fun jp=>(pname f(fst jp),ptrans f(snd jp)))(prel f),map(ptrans f)(prr f)).
Definition fcheckR(f:funname):bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>forallb(fun jp=>Nat.ltb(fst jp)(length ps) &&forallb(fun t=>Nat.ltb(fst t)(length ps))(snd(snd jp)))(prel f) &&forallb(fun P=>forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P))(prr f) &&forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) &&forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&chkR ps(env0(fun _=>fst al)f)(lr0 f)[] (ie0A al f)bd)(alts f) |None=>false end.
End ProvR.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma cokR_of se env lr ix ie q f args:chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true ->YN q f args ->cokR isW alts inS stat prel prr env lr ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[chkR]in A;apply andb_true_iff in A;tauto. Qed.
Lemma prelokS_sound {F} H env ix ie R(s:state 64 F)args vs jp:H<dimword 64 ->okH H env s ->okIx ix s ->iok ie s ->Y2a R s ->okG H stat s ->extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->YUl H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
pose proof(Ydgy(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(YeOe ie s e _ Ii Ev))as B.
destruct(YePN ie R args s vs true _ U Ii Rk Av Ps)as(pv&t&Pv&Et&Bt).
destruct(YeOq ie s U c Ii Mx)as(t' &Et' &Bc);rewrite Et in Et';injection Et' as<-.
exists pv;split;[exact Pv|lia].
Qed.
Lemma cokR_req {F} H env lr ix ie(s:state 64 F)f args vs:H<dimword 64 ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prel f) ->YUl H jp vs) /\(forall P,In P(prr f) ->YePO P vs).
Proof.
intros Hd O(Om&Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C&Cr);apply andb_true_iff in C as(_&Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+exact(YePP H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+exact(prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(YePQ ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkR_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Yda b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yg7;exact(YsR x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YFB se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(postR_ok H ie lr p s u Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(postS_sound ie p s u Ii H0).
+exact(sok_SP se s u So(YGa(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeOd ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Ytx s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeOd ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Ytx s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(okR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+exact(Ydh0 g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLU r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkR];rewrite(YdhW _ 7 J Cl),!YdNM,ckR_idem;exact A|split;[|split;[|split;[|split]]]]; [apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |apply(okR_keep H lr _ s u OR);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |refine(YdhT _ _ u Cl(Ydha[](p,dec_clock s)(refT[]g J)r u eq_refl _(Ytx _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGa(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okR_keep H lr _ s _ OR);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydh2 se s _ key So);intros x N;rewrite Yg7 by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeOc ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YdMV s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>YsR key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YeP6 ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(YdMV s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-.
exists l0;split;[rewrite(YePC s _ La(fun k I=>Kk k(fun Q=>YePD key La k M I(eq_sym Q))));exact El|lia].
*apply YePT;[|exact Rk'].
refine(YePS ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply YoO|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YdhQ key(lo,hi)ie _ w Ii' Bw).
*apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFB se _ key sh val So' Hs)end.
Qed.
Theorem chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma storeR_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->YjY de=None ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydgv se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Ydgy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Ydhe[]stat H env ie s de(8*n)dst Hd O Og Ii(Ytx s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);lia.
Qed.
Lemma byteR_site {F} H se env lr ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros Hd A O(Om&Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Ydgy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Ydhe[]stat H env ie s de 1 dst Hd O Og Ii(Ytx s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia)D);lia.
Qed.
Lemma YePV {F}(x:state 64 F)f ts vs:(forall i,In i(map fst ts) ->FLOOKUP(locals x)(pname f i)=nth_error vs i) ->lterm x(map(fun t=>(pname f(fst t),snd t))ts)=pvt vs ts.
Proof.
induction ts as[|[i a]r IH];intro K;[reflexivity|];cbn[map lterm pvt fst snd].
rewrite(K i(or_introl eq_refl)),IH by(intros j I;exact(K j(or_intror I)));reflexivity.
Qed.
Lemma YePW {F}(x:state 64 F)f P vs:(forall i,In i(map fst(snd P)) ->FLOOKUP(locals x)(pname f i)=nth_error vs i) ->leval x(ptrans f P)=pval P vs.
Proof. intro K;unfold leval,ptrans,pval;cbn[fst snd];rewrite(YePV x f _ vs K);reflexivity. Qed.
Lemma entry_okR {F} H(s:state 64 F)f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true -> (forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) -> (forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) -> (forall jp,In jp(prel f) ->YUl H jp vs) ->(forall P,In P(prr f) ->YePO P vs) ->chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true/\okH H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\okR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:okR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQM _ _ Rel)).
set(x0:=set_locals(FEMPTY|++ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply YdhC;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- &I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc&_);apply andb_true_iff in Fc as(Fp&Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] &Eq&I);injection Eq as<- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj&Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv&Pv&B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YePW x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P& <- &I).
destruct(Pq _ I)as(pv&Pv&B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YePW x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_&Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQM _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdhC;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YdhF _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(YdhD ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdhE _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQM _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YQM _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YdhF _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true/\okH H env u/\okR H lr u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs[] []q u Root Ro Rl(okIx_nil _)(YeOY _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdhG rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdhG rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs&Av&_).
pose proof(HGall p s(YkE isW rb start _ _ _ _ A))as Og.
destruct(cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr&Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok&_);apply andb_true_iff in Cok as(Cok&_).
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Ydgy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s _ r a Hd Op Oix Og P(YeOe ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v&_&Ev).
destruct(YePU ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w& -> &Bw);exists w;split;[exact Ev|lia]. }
pose proof(YJ _ _ C _ _(YkE isW rb start _ _ _ _ A))as Cs.
destruct(entry_okR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab&Ob&Sb&Ib&Rb).
refine(chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ HRall HRRall _ _ _[]_ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YkE _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YkE _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actR_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->YjY de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actR_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A))D).
Qed.
  Theorem actR_wcall b0 e0 q(s:state 64 F)f args vs:act isW rb start b0 e0 q s ->YN q f args ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prel f) ->YUl H jp vs) /\(forall P,In P(prr f) ->YePO P vs).
Proof.
intros A Here Av;destruct(actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(YkE isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.
End GlobalR.
End QGO.
Module QNH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qq8 Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Ql1 HandlerFam3 Qul CoreSites2 Qpx SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qj9 Qws QaP QoA Qbb QvK Qo0 CoreSites3 Qex QcT Qro QqR Qj6 Qq8.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ QDZ QGt QHS LinDom LinRel QGO QvK Qex QaO QJH QBx QHC.
Local Opaque Yi guestAst evaluate.
  Fixpoint coeft(y:varname)(ts:list(varname*Z)):Z:=match ts with[]=>0%Z|(x,a)::r=>if bool_decide(x=y)then(a+coeft y r)%Z else coeft y r end.
Lemma YePX {F}(s u:state 64 F)j wj wj' ts v:(forall k,In k(map fst ts) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->lterm s ts=Some v ->lterm u ts=Some(v+coeft j ts*(Z.of_N(w2n wj')-Z.of_N(w2n wj)))%Z.
Proof.
intros K Ls Lu;revert v;induction ts as[|[x a]r IH];intros v E;cbn[lterm coeft]in*;[injection E as<-;f_equal;lia|].
destruct(lterm s r)as[t|]eqn:Er;[|destruct(FLOOKUP(locals s)x)as[[[?]| |]|];discriminate E].
rewrite(IH(fun k I N=>K k(or_intror I)N)t eq_refl).
destruct(bool_decide(x=j))eqn:Xj.
- apply bool_decide_spec in Xj;subst x;rewrite Ls in E;rewrite Lu;injection E as<-;cbn;f_equal;ring.
- assert(N:x<>j)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xj;discriminate Xj).
rewrite(K x(or_introl eq_refl)N);destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E;injection E as<-;f_equal;lia.
Qed.
Definition coefv(y:varname)(L:lin):Z:=coeft y(snd L).
Lemma YePY {F}(s u:state 64 F)j wj wj' L v:(forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->leval s L=Some v ->leval u L=Some(v+coefv j L*(Z.of_N(w2n wj')-Z.of_N(w2n wj)))%Z.
Proof.
intros K Ls Lu E;unfold leval in*;destruct(lterm s(snd L))as[t|]eqn:T;[|discriminate E];injection E as<-.
rewrite(YePX s u j wj wj' _ t K Ls Lu T);cbn;unfold coefv;f_equal;lia.
Qed.
  Definition subpat(y:varname)(e:exp 64):option(word 64):=match e with Op asm.Sub[Var Local z;Const c]=>if bool_decide(z=y)then Some c else None|_=>None end.
Lemma YePZ y e c:subpat y e=Some c ->e=Op asm.Sub[Var Local y;Const c].
Proof.
unfold subpat;intro P;destruct e;try discriminate P.
all:repeat(match type of P with context[match ?zz with _=>_ end]=>lazymatch zz with bool_decide _=>fail|_=>destruct zz;try discriminate P end end).
all:destruct(bool_decide _)eqn:B in P;[|discriminate P];apply bool_decide_spec in B;subst;injection P as<-;reflexivity.
Qed.
Definition shiftL(y:varname)(c:Z)(L:lin):lin:=ladd L(lconst(coefv y L*c)).
Definition asgR(y:varname)(e:exp 64)(env:renv)(ie:ienv)(lr:lrE):lrE:=match subpat y e with|Some c=>if ent ie(snd lr)(lsub(lconst(Z.of_N(w2n c)))(lx y))then(map(fun p=>(fst p,shiftL y(Z.of_N(w2n c))(snd p)))(filter(fun p=>negb(bool_decide(fst p=y)))(fst lr)),map(shiftL y(Z.of_N(w2n c)))(snd lr))else ckR(neqv y)lr|None=>decR y e env ie lr end.
Lemma YePa {F}(s:state 64 F)y(w c:word 64)(L:lin)(v:Z):FLOOKUP(locals s)y=Some(ValWord w) ->(Z.of_N(w2n c)<=Z.of_N(w2n w))%Z ->leval s L=Some v ->leval(set_var y(ValWord(w-c)%w)s)(shiftL y(Z.of_N(w2n c))L)=Some v.
Proof.
intros Ly Le E;assert(Wc:w2n(w-c)%w=w2n w-w2n c)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
pose proof(YePY s(set_var y(ValWord(w-c)%w)s)y w(w-c)%w L v(fun k _ N=>Yg7 s y _ k(fun Q=>N(eq_sym Q)))Ly(YoO s y _)E)as E'.
unfold shiftL;rewrite(YeOl _ _ _ _ _ E'(YeOv _ _));f_equal;rewrite Wc,N2Z.inj_sub by lia;ring.
Qed.
Lemma asgR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->eval s e=Some val ->okR H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(decR_ok H env ie lr s y e val Hd O Ii OR E)].
pose proof(YePZ y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(okR_keep H lr(neqv y)s _ OR(fun k K=>Yg7 s y val k(YsR y k K)))].
destruct(YdGl s _ _ _ E)as(w&c' &Ew&Ec& ->);cbn[eval]in Ew,Ec;injection Ec as<-.
destruct OR as(Om&Rk).
pose proof(YeOu ie(snd lr)s _ _ Ii Rk En(YZF s _ _ _ _(YeOv s _)(YeOw s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] &Eq&I);injection Eq as<- <-;apply filter_In in I as(I&Nx);cbn[fst snd]in*.
apply negb_true_iff in Nx;assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite Yg7 in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v&Ev&B);exists v;split;[exact(YePa s y w c L0 v Ew ltac:(lia)Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0& <- &I);destruct(Rk L0 I)as(v&Ev&B).
exists v;split;[exact(YePa s y w c L0 v Ew ltac:(lia)Ev)|exact B].
Qed.
Definition postL(env:renv)(ie:ienv)(p:prog 64)(lr:lrE):lrE:=match p with Assign Local y e=>asgR y e env ie lr|_=>postR ie p lr end.
Lemma postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->evaluate(p,s)=(None,t) ->okR H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(postR_ok H ie lr _ s t Ii OR E).
destruct v;[|exact(postR_ok H ie lr _ s t Ii OR E)].
destruct(YEF _ _ _ _ E)as(val&Ev& ->);exact(asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
  Definition postSL(ie:ienv)(R:list lin)(p:prog 64):ienv:=match p with Assign Local y e=>iassignR ie R y e|_=>postS ie p end.
Lemma postSL_ok {F} ie R p(s t:state 64 F):iok ie s ->Y2a R s ->evaluate(p,s)=(None,t) ->iok(postSL ie R p)t.
Proof.
intros Ii Rk E;destruct p;try exact(postS_sound ie _ s t Ii E).
destruct v;[|exact(postS_sound ie _ s t Ii E)].
destruct(YEF _ _ _ _ E)as(val&Ev& ->);exact(iassignR_ok s _ _ val ie R Ii Rk Ev).
Qed.
  Definition YePb(j:varname)(a:prog 64):bool:=match a with|Assign Local k(Op asm.Sub[Var Local k';Const o])=>bool_decide(k=j) &&bool_decide(k'=j) &&(w2n o=?1) |_=>false end.
Lemma YePc j a:YePb j a=true ->a=YxM j.
Proof.
unfold YePb;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end).
repeat rewrite andb_true_iff in P;destruct P as((P1&P2) &P3);apply bool_decide_spec in P1,P2;apply N.eqb_eq in P3;subst.
assert(Q:w=n2w 1)by(apply w2n_11;rewrite P3;reflexivity);subst w;reflexivity.
Qed.
Definition gpos(g:exp 64):option varname:=match g with Cmp asm.Lower(Const z)(Var Local j)=>if w2n z=?0 then Some j else None|_=>None end.
Lemma YePd g j:gpos g=Some j ->g=positive_guard j.
Proof.
unfold gpos;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>lazymatch zz with N.eqb _ _=>fail|_=>destruct zz;try discriminate P end end).
match type of P with context[N.eqb(w2n ?z)0]=>destruct(N.eqb(w2n z)0)eqn:Z0;[|discriminate P];injection P as<-;apply N.eqb_eq in Z0;assert(Q:z=n2w 0)by(apply w2n_11;rewrite Z0;reflexivity);subst z;reflexivity end.
Qed.
Definition cdpat(g:exp 64)(b:prog 64):option varname:=match gpos g,b with|Some j,Seq a c=>if(YePb j a&&framed j c) ||(YePb j c&&framed j a)then Some j else None|_,_=>None end.
Lemma cd_step {F} g b j(s u:state 64 F)w r:cdpat g b=Some j ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(b,dec_clock s)=(r,u) -> (r=None \/r=Some panSem.Continue) ->exists wj wj',FLOOKUP(locals s)j=Some(ValWord wj) /\FLOOKUP(locals u)j=Some(ValWord wj') /\w2n wj'<=w2n wj.
Proof.
intros P G Nz Ev Nr;unfold cdpat in P;destruct(gpos g)as[j0|]eqn:Gp;[|discriminate P].
assert(Hb:exists a c,b=Seq a c)by(destruct b;try discriminate P;eauto);destruct Hb as(a&c& ->).
destruct((YePb j0 a&&framed j0 c) ||(YePb j0 c&&framed j0 a))eqn:B;[|discriminate P];injection P as<-.
pose proof(YePd g j0 Gp)as ->.
destruct(YaKK j0 s w G Nz)as(wj&Lj&Pos).
assert(Res:resumes r)by(destruct Nr as[-> | ->];exact Logic.I).
exists wj;apply orb_true_iff in B as[B|B];apply andb_true_iff in B as(D&Fr);pose proof(YePc j0 _ D)as ->.
- pose proof(YaKL j0 c(dec_clock s)u wj r Lj Fr Ev Res)as Hw;unfold Ya in Hw.
exists(wj-n2w 1)%w;split;[exact Lj|split;[exact Hw|]];rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n wj);lia].
- destruct(YK3 _ _ _ _ _ Ev)as[(r' & -> &Ea)|(m&Ea&Eb)].
+exists wj;split;[exact Lj|split;[|lia]];rewrite(Ybf j0 a Fr _ _ _ Ea Res);exact Lj.
+pose proof(Ybf j0 a Fr _ _ _ Ea Logic.I)as Km.
unfold YxM in Eb;destruct r as[r0|].
*exfalso;destruct Nr as[Q|Q];[discriminate Q|injection Q as ->].
rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval m _);[destruct(is_valid_value _ _ _ _)|];discriminate Eb.
*destruct(YEF _ _ _ _ Eb)as(val&Ev2& ->).
cbn[eval extra.OPT_MMAP]in Ev2;rewrite Km in Ev2;change(FLOOKUP(locals(dec_clock s))j0)with(FLOOKUP(locals s)j0)in Ev2;rewrite Lj in Ev2;cbn in Ev2;injection Ev2 as<-.
exists(wj-n2w 1)%w;split;[exact Lj|split;[apply YoO|]];rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n wj);lia].
Qed.
Definition cdkeep(j:varname)(b:prog 64)(lr:lrE):lrE:=let K:=fun k=>keeps_local k b in let KJ:=fun k=>K k||bool_decide(k=j)in(filter(fun e=>K(fst e) &&lkeep KJ(snd e) &&(0<=?coefv j(snd e))%Z)(fst lr),filter(fun L=>lkeep KJ L&&(0<=?coefv j L)%Z)(snd lr)).
Lemma YePe j b lr:cdkeep j b(cdkeep j b lr)=cdkeep j b lr.
Proof. unfold cdkeep;cbn[fst snd];rewrite !filter_idem;reflexivity. Qed.
Lemma YePf {F} H j b lr(s u:state 64 F)wj wj':okR H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->okR H(cdkeep j b lr)u.
Proof.
intros(Om&Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b||bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P]; [exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(YePY s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&P);repeat rewrite andb_true_iff in P;destruct P as((Px&PL) &Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(PL&Pc).
destruct(Rk L I)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|lia].
Qed.
Definition lkeepW(g:exp 64)(b:prog 64)(lr:lrE):lrE:=match cdpat g b with Some j=>cdkeep j b lr|None=>ckR(fun k=>keeps_local k b)lr end.
Lemma lkeepW_idem g b lr:lkeepW g b(lkeepW g b lr)=lkeepW g b lr.
Proof. unfold lkeepW;destruct(cdpat g b);[apply YePe|apply ckR_idem]. Qed.
Lemma lkeepW_same {F} H g b lr(s:state 64 F):okR H lr s ->okR H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(okR_keep H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(YePf H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
Qed.
Section ProvL.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkL(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>chkL se env lr ix ie a&&(exitsS ie a||chkL se(ck(fun k=>keeps_local k a)env)(postL env ie a lr)(ck(fun k=>keeps_local k a)ix)(postSL ie(snd lr)a)b) |If g a b=>match gdec ie g with Some true=>chkL se env(gaddR true ie g lr)ix(refT[]g ie)a|Some false=>chkL se env(gaddR false ie g lr)ix(refFS g ie)b|None=>chkL se env(gaddR true ie g lr)ix(refT[]g ie)a&&chkL se env(gaddR false ie g lr)ix(refFS g ie)b end|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with|Some J=>chkL se(ck(fun k=>keeps_local k b)env)(gaddR true J g(lkeepW g b lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end|Dec y sh e b=>chkL((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b|DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args&&chkL((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix) (match rets f args ie with Some bd=>iset ie y bd|None=>ikill y ie end)b|panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkL(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h|_=>true end|panLang.Store de dv=>match YjY de with Some _=>true|None=>match vsz se dv with Some n=>pokA stat env ix ie de(8*n) ||pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end|StoreByte de _=>pokA stat env ix ie de 1||pokR env(fst lr)ie(snd lr)de 1|_=>true end.
End ProvL.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->scratchStart<=H/\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkL_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Yda b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yg7;exact(YsR x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YFB se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(postL_ok H env ie lr p s u Hd O Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+exact(sok_SP se s u So(YGa(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeOd ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Ytx s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeOd ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Ytx s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(lkeepW_same H g p lr s OR)H0 Pw)).
+exact(Ydh0 g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdhV(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLU r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkL];rewrite(YdhW _ 7 J Cl),!YdNM,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]]; [apply(okH_keep H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp; [destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj&wj' &Lj&Lj' &Le);exact(YePf H j p lr s u wj wj' OR(fun k K=>YeJ k(p,dec_clock s)K r u Ev NE)Lj Lj' Le) |apply(okR_keep H lr _ s u OR);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)] |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE) |refine(YdhT _ _ u Cl(Ydha[](p,dec_clock s)(refT[]g J)r u eq_refl _(Ytx _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Ytx s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGa(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okR_keep H lr _ s _ OR);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydh2 se s _ key So);intros x N;rewrite Yg7 by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeOc ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YdMV s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>YsR key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YeP6 ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(YdMV s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite YoO;intro Q;injection Q as<-.
exists l0;split;[rewrite(YePC s _ La(fun k I=>Kk k(fun Q=>YePD key La k M I(eq_sym Q))));exact El|lia].
*apply YePT;[|exact Rk'].
refine(YePS ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply YoO|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YdhQ key(lo,hi)ie _ w Ii' Bw).
*apply(Y5u key ie s _ Ii);intros k Nk;rewrite Yg7 by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFB se _ key sh val So' Hs)end.
Qed.
Theorem chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma storeL_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->YjY de=None ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydhb se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Ydgy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Ydhe[]stat H env ie s de(8*n)dst Hd O Og Ii(Ytx s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);lia.
Qed.
End ProvL2.
End QNH.
Module QNt.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qch Qj6 Qbz QJ Qab Qco SiteTracker Qo0 SiteEm QN QT.
Open Scope N_scope.
Definition YY8:=Yh guestFn_bn_divmnu.
Local Example bn_division_sites_checked: (forallb(fun f=>memb f dvC)(callees YY8)=true) /\ (forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs YY8)=true) /\ Yqk YY8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Definition YePg {F}(en:state 64 F)(H:N):Prop:=forall de dv s dst v,lreach YY8 en(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Theorem YePh {F}(en t:state 64 F)a r:code en=Yi ->YePg en(w2n a) ->evaluate(YY8,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Bound Run.
destruct bn_division_sites_checked as(Root&NoBytes&Checked).
destruct dvC_ok as(_&Closed&Stores).
assert(Scope:forall p(s:state 64 F),reached YY8 en p s ->lreach YY8 en p s \/exists g,In g dvC/\In p(subs(bodyof g))).
{ intros p s R;exact(Ydhm YY8 en dvC Code(fun f I=>Ysh f dvC(proj1(forallb_forall _ _)Root f I)) (fun g f Ig I=>Ysh f dvC(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:Yfs YY8 en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g&G&I)].
+apply YZN;exact(Bound _ _ _ _ _ L D V).
+exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g&G&I)].
+pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(YhB YY8 en a Code Layout(YY8,en) (reached_root _ _)Checked r t Run).
Qed.
End QNt.
Module QN0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 Qpx SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qj6 QxJ LinDom LinRel QGO.
Import QNH Qch QNt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition dvL(f:funname):list(nat*plin):=[].
Definition dvP(f:funname):list plin:=[].
Definition dvRR(f:funname):list(plin*Z):=[].
Definition dvA(f:funname):list(list(nat*N)*list(nat*(N*N))):=[].
Definition dvRets(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=None.
Definition vq:=strlit "q". Definition vr:=strlit "r". Definition vm:=strlit "m". Definition vn':=strlit "n".
Definition vun:=strlit "un". Definition vvn:=strlit "vn".
Definition dv_lr:lrE:=([(vq,(0%Z,[(vm,8%Z)]));(vr,(0%Z,[(vn',8%Z)]));(vun,(8%Z,[(vm,8%Z)]));(vvn,(0%Z,[(vn',8%Z)]))], [(0%Z,[(vn',1%Z);(vm,(-1)%Z)]);(1%Z,[(vn',(-1)%Z)])]).
Definition dv_ie:ienv:=[(vm,(0,4096));(vn',(1,4096))].
Definition dv_chk:=chkL(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR[] []dv_lr[]dv_ie YY8.
Definition YePi(p:prog 64):bool:=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "alloc")) |_=>true end.
Definition YePj(p:prog 64):bool:=match p with panLang.Store de _=>match YjY de with None=>true|Some _=>false end|_=>true end.
Example dv_ok:dv_chk=true/\forallb YePi(subs YY8)=true/\forallb YePj(subs YY8)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  End QN0.
Module QOo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qq8 Qao Qer QaI FrameIterationWork QJ Qab.
Import QNH LinRel QGO.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qbs ProtectedGlobal.
Import Ql1 Qul PlacedSites Qa6.
Import RunInvCont SiteEm.
Import QiQ Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qpx.
Import Qn5 CoreSites3 Qbb.
Import QcT SiteTracker QuG QjF.
Import QeN QqW Qj9 Qws QoA Qj6 QxJ QDZ.
Import QGt QHS LinDom.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section ProvLlo.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkLlo(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>chkLlo se env lr ix ie a&&(exitsS ie a||chkLlo se(ck(fun k=>keeps_local k a)env)(postL env ie a lr)(ck(fun k=>keeps_local k a)ix)(postSL ie(snd lr)a)b) |If g a b=>match gdec ie g with Some true=>chkLlo se env(gaddR true ie g lr)ix(refT[]g ie)a|Some false=>chkLlo se env(gaddR false ie g lr)ix(refFS g ie)b|None=>chkLlo se env(gaddR true ie g lr)ix(refT[]g ie)a&&chkLlo se env(gaddR false ie g lr)ix(refFS g ie)b end|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with|Some J=>chkLlo se(ck(fun k=>keeps_local k b)env)(gaddR true J g(lkeepW g b lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end|Dec y sh e b=>chkLlo((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b|DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args&&chkLlo((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix) (match rets f args ie with Some bd=>iset ie y bd|None=>ikill y ie end)b|panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkLlo(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h|_=>true end|panLang.Store de dv=>match YjY de with Some _=>true|None=>match vsz se dv with Some n=>pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end|StoreByte de _=>pokR env(fst lr)ie(snd lr)de 1|_=>true end.
End ProvLlo.
Section ProvL2lo.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->scratchStart<=H/\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
End ActL.
End ProvL2lo.
  End QOo.
Module QJf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qaq.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb QcT SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qex Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qc4.
Import Qom LinRel LinDom.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition kmem(K:list varname)(x:varname):bool:=existsb(fun k=>bool_decide(k=x))K.
Definition krm(y:varname)(K:list varname):=List.filter(fun k=>negb(bool_decide(k=y)))K.
Definition kkeep(p:prog 64)(K:list varname):=List.filter(fun k=>keeps_local k p)K.
Definition wexp(e:exp 64):bool:=match e with Op _ _|Panop _ _|panLang.Const _=>true|_=>false end.
Definition lreq(f:funname):list nat:=if bool_decide(f=strlit "bn_mod")then[4;5;6;7]%nat else if bool_decide(f=strlit "bn_divmnu")then[0;1;6;7]%nat else[].
Definition argsK(K:list varname)(args:list(exp 64))(ix:list nat):bool:=forallb(fun i=>match nth_error args i with Some(Var Local x)=>kmem K x|_=>false end)ix.
Definition alloc_ok(y:varname)(args:list(exp 64)):bool:=negb(bool_decide(y=strlit "out")) &&match args with[e]=>wexp e|_=>false end.
Fixpoint lbk(K:list varname)(p:prog 64):bool:=match p with|Seq a b=>lbk K a&&lbk(kkeep a K)b|If _ a b=>lbk K a&&lbk K b|While _ b=>lbk(kkeep b K)b|Dec y _ _ b=>lbk(krm y K)b|DecCall y _ f args b=>argsK K args(lreq f) && (if bool_decide(f=strlit "alloc")then alloc_ok y args&&lbk(y::krm y K)b else lbk(krm y K)b) |panLang.Call o f args=>argsK K args(lreq f) &&match o with Some(_,Some(_,(key,h)))=>lbk(krm key K)h|_=>true end|_=>true end.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section LBK.
Context {F:Type}(low:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->alloc_ok y args=true ->exists hp,Yn s hp/\low<=w2n hp.
End LBK.
Lemma mmap_nth {F}(s:state 64 F)l vs i a:extra.OPT_MMAP(eval s)l=Some vs ->nth_error l i=Some a ->exists b,eval s a=Some b/\nth_error vs i=Some b.
Proof.
revert vs i;induction l as[|x l IH];intros vs i M N;[destruct i;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(eval s x)as[bx|]eqn:Ex;[|discriminate M].
destruct(extra.OPT_MMAP(eval s)l)as[vl|]eqn:Ml;[|discriminate M];injection M as<-.
destruct i as[|i];cbn in N|-*;[injection N as<-;exists bx;auto|exact(IH vl i eq_refl N)].
Qed.
Lemma YePk {F}(p:prog 64)(s:state 64 F)f args body ls rt:YN p f args ->QJ.entry_call s f args body ls rt ->child_run p s body(set_locals ls(dec_clock s)).
Proof. intros H En;destruct p;cbn[YN]in H;try contradiction;destruct H as[-> ->];first[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
  End QJf.
Module QOB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QgK QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 Qsa QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import QN0 Qom LinRel LinDom.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition bn_contract {F}(e3:state 64 F):=exists H q r m n un vn,H<dimword 64/\ FLOOKUP(locals e3)vq=Some(ValWord q) /\FLOOKUP(locals e3)vr=Some(ValWord r) /\FLOOKUP(locals e3)vm=Some(ValWord m) /\ FLOOKUP(locals e3)vn'=Some(ValWord n) /\FLOOKUP(locals e3)vun=Some(ValWord un) /\FLOOKUP(locals e3)vvn=Some(ValWord vn) /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ w2n q+8*w2n m<=H/\w2n r+8*w2n n<=H/\w2n un+8*w2n m+8<=H/\w2n vn+8*w2n n<=H.
End QOB.
Module Qym.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiY QdX PlacedSites HandlerFam3 Qul CoreSites2 Qpx SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qro Qj6 QAw QuT Qgp.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition hashW:=map strlit["sha256";"ripemd160"].
Definition isW3 f:=isW1 f||memb f hashW.
Definition wreq3(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "sha256")then match args with[_;_;d]=>Some[(d,32)] |_=>None end else if bool_decide(f=strlit "ripemd160")then match args with[_;_;d]=>Some[(d,20)] |_=>None end else wreq1 f args.
Fixpoint reach3(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::rest=>if memb f seen then reach3 n seen rest else if isW3 f then reach3 n seen rest else reach3 n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootS3 r:=filter(fun f=>negb(isW3 f))(reach3 5000[] [r]).
  Section Inf3.
Variable sp:funname->list(nat*N).
Definition callreq3 al ix f args:=if isW3 f then match wreq3 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs|None=>[]end else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[]end)(sp f).
Fixpoint ireq3 al ix(se:senv)(p:prog 64):list(varname*N):=match p with|Seq a b|If _ a b=>ireq3 al ix se a++ireq3 al ix se b|While g b=>ireq3 al(ixadd g ix)se b|Dec y sh e b=>ireq3((y,resolve al e)::al)ix((y,sh)::se)b|DecCall y sh f args b=>callreq3 al ix f args++ireq3((y,None)::al)ix((y,sh)::se)b|panLang.Call o f args=>callreq3 al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq3((key,None)::al)ix se h|_=>[]end|panLang.Store de dv=>match YjY de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[]end end|StoreByte de _=>onei al ix de 1|_=>[]end.
End Inf3.
Definition YePl(sp:funname->list(nat*N))(f:funname):list(nat*N):=let ps:=params f in let rs:=ireq3 sp(map(fun p=>(fst p,Some(fst p,0)))ps)[]ps(bodyof f)in filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint iter3(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t|S n=>iter3 n fs(map(fun f=>(f,YePl(tlook t)f))fs)end.
Definition closed3:=map strlit["pre_sha256";"pre_kzg_point_evaluation";"pre_ripemd160"].
Definition allS3:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS3 r))closed3[].
Definition T3:=iter3 30 allS3[].
Definition spT3:=tlook T3.
Definition rootok3(r:funname):bool:=let calleesHere:=rootS3 r in chk isW3 wreq3 spT3(fun g=>memb g calleesHere)statT[] [] [] (bodyof r) &&forallb(fcheck isW3 wreq3 spT3(fun g=>memb g calleesHere)statT)calleesHere&&root_keeps(bodyof r).
Example closed3_ok:forallb rootok3 closed3=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed3.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
  Hypothesis Start:okG H statT start.
Lemma YePm:rootok3 r=true.
Proof. pose proof closed3_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YePn f:memb f(rootS3 r)=true ->fcheck isW3 wreq3 spT3(fun g=>memb g(rootS3 r))statT f=true.
Proof. intro M;pose proof YePm as A;apply andb_true_iff in A as(A&_);apply andb_true_iff in A as(_&A);rewrite forallb_forall in A;exact(A f(Ysh f _ M)). Qed.
Lemma c3_chk:chk isW3 wreq3 spT3(fun g=>memb g(rootS3 r))statT[] [] [] (bodyof r)=true.
Proof. pose proof YePm as A;apply andb_true_iff in A as(A&_);apply andb_true_iff in A;tauto. Qed.
Lemma YePo:root_keeps(bodyof r)=true.
Proof. pose proof YePm as A;apply andb_true_iff in A;tauto. Qed.
Lemma c3_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C YePo Start q u). Qed.
Lemma okH3:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok3:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem YePp b0 e0 de dv(s:state 64 F)dst:act isW3(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(YdhJ isW3 wreq3 spT3 _ statT H(bodyof r)start[] []C Hd HS HAall c3_chk c3_HG okH3 sok3 YePn b0 e0 de dv s dst). Qed.
Theorem YePq b0 e0 q(s:state 64 F)f args:act isW3(bodyof r)start b0 e0 q s ->YN q f args ->isW3 f=true ->exists rs,wreq3 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(YdhK isW3 wreq3 spT3 _ statT H(bodyof r)start[] []C Hd HS HAall c3_chk c3_HG okH3 sok3 YePn b0 e0 q s f args). Qed.
End Closed3.
End Qym.
Module QIe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY QdX PlacedSites HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qro Qj6 QuT Qgp.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qym QxJ QDZ QfB QDt.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition isWM f:=isW3 f||bool_decide(f=strlit "modexp").
Definition retsM(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=if bool_decide(f=strlit "min")then match args with| [x;y]=>match aev ie[]x,aev ie[]y with Some(lx,hx),Some(ly,hy)=>Some(N.min lx ly,N.min hx hy) |_,_=>None end|_=>None end else None.
Fixpoint reachM(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::rest=>if memb f seen then reachM n seen rest else if isWM f then reachM n seen rest else reachM n(f::seen)(callees(bodyof f)++rest)end end.
Definition mR:=strlit "pre_modexp".
Definition mS:=filter(fun f=>negb(isWM f))(reachM 5000[] [mR]).
Definition mT:=iter3 30 mS[].
Definition malts(f:funname):list(list(nat*N)*list(nat*(N*N))):=[(tlook mT f,[])].
Strategy opaque[mS mT malts].
Example min_decl:FLOOKUP Yi(strlit "min")=Some([(strlit "a",One);(strlit "b",One)], (Seq(If(Cmp asm.Lower(Var Local(strlit "a"))(Var Local(strlit "b")))(panLang.Return(Var Local(strlit "a")))panLang.Skip)(panLang.Return(Var Local(strlit "b"))),One)).
Proof. vm_compute;reflexivity. Qed.
  Lemma YePr {F}(s:state 64 F)f args body ls rt val u ie lo hi:code s=Yi ->iok ie s ->retsM f args ie=Some(lo,hi) ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Proof.
intros C Ii R En Ev;unfold retsM in R;destruct(bool_decide(f=strlit "min"))eqn:Fm;[|discriminate R];apply bool_decide_spec in Fm;subst f.
destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(aev ie[]x)as[[lx hx]|]eqn:Ax;[|discriminate R];destruct(aev ie[]y)as[[ly hy]|]eqn:Ay;[|discriminate R];injection R as<- <-.
destruct En as(vs&Args&L&Cl);cbn[extra.OPT_MMAP]in Args.
destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Args];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Args];injection Args as<-.
destruct(YdhO ie[]s Ii(Ytx s)x lx hx vx Ax Ex)as(wx& -> &Bx).
destruct(YdhO ie[]s Ii(Ytx s)y ly hy vy Ay Ey)as(wy& -> &By).
rewrite C in L;destruct(Ycr7 _ _ _ _ min_decl _ _ _ _ L)as(-> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(La:FLOOKUP(locals en)(strlit "a")=Some(ValWord wx))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lb:FLOOKUP(locals en)(strlit "b")=Some(ValWord wy))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev;rewrite ?fix_clock_evaluate in Ev.
destruct(evaluate(If(Cmp asm.Lower(Var Local(strlit "a"))(Var Local(strlit "b")))(panLang.Return(Var Local(strlit "a")))panLang.Skip,en))as[[r|]m]eqn:Ei.
- injection Ev as ->_.
rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wx wy)eqn:Lo;cbn in Ei.
+destruct(Ymd en m(Var Local(strlit "a"))wx val La Ei)as(-> &_).
apply WORD_LO in Lo;exists wx;split;[reflexivity|lia].
+rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;discriminate Ei.
- rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wx wy)eqn:Lo;cbn in Ei.
+exfalso;rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La in Ei;destruct(_<=?_)in Ei;discriminate Ei.
+rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;injection Ei as<-.
destruct(Ymd en u(Var Local(strlit "b"))wy val Lb Ev)as(-> &_).
assert(N:w2n wy<=w2n wx)by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wx wy)Q)in Lo;discriminate Lo).
exists wy;split;[reflexivity|lia].
Qed.
Section Closed6.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
End Closed6.
End QIe.
Module QIf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qro Qj6 Qex SiteTracker QDU Qnw.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma while_step {F} g b(s t:state 64 F)r:evaluate(While g b,s)=(r,t) -> (exists w,eval s g=Some(ValWord w) /\w=n2w 0/\r=None/\t=s) \/ (exists w,eval s g=Some(ValWord w) /\w<>n2w 0/\clock s<>0/\exists r1 u1,evaluate(b,dec_clock s)=(r1,u1) /\ (((r1=None \/r1=Some Continue) /\evaluate(While g b,u1)=(r,t)) \/(r1=Some Break/\r=None/\t=u1) \/ (r1<>None/\r1<>Some Continue/\r1<>Some Break/\r=r1/\t=u1))) \/ (r<>None/\forall v,r<>Some(Return v)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try(right;right;injection E as<- <-;split;[discriminate|intros v D;discriminate D]).
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
2:{ left;apply negb_false_iff,bool_decide_spec in Z;injection E as<- <-;exists w;auto. }
apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
destruct(clock s=?0)eqn:C;[right;right;injection E as<- <-;split;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s))as[r1 u1]eqn:B.
right;left;exists w;split;[reflexivity|split;[exact Nz|split;[exact C|exists r1,u1;split;[reflexivity|]]]].
destruct r1 as[[| | | |v|tag exn|ev']|];try(right;right;injection E as<- <-;repeat split;discriminate); [right;left;injection E as<- <-;auto|left;split;[right;reflexivity|exact E]|left;split;[left;reflexivity|exact E]].
Qed.
Definition YePs:exp 64:=Op asm.Add[Var Local(strlit "p");Panop Mul[Op asm.Sub[Var Local(strlit "n");Const(n2w 1)];Const(n2w 8)]].
Definition dl_g:exp 64:=Cmp asm.Lower(Const(n2w 0))(Var Local(strlit "n")).
Definition dl_B:prog 64:=Seq(If(Cmp asm.NotEqual(panLang.Load One YePs)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))panLang.Skip) (Assign Local(strlit "n")(Op asm.Sub[Var Local(strlit "n");Const(n2w 1)])).
Example dl_shape:Yh guestFn_digits_len=Seq(While dl_g dl_B)(panLang.Return(Const(n2w 0))).
Proof. reflexivity. Qed.
Lemma return_var {F}(x y:state 64 F)k v r:FLOOKUP(locals x)k=Some v ->evaluate(panLang.Return(Var Local k),x)=(r,y) ->r=Some(Return v) \/r=Some Error.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite L in E.
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);injection E as<- _;auto.
Qed.
Lemma YePt {F} g a b(x y:state 64 F)r:evaluate(If g a b,x)=(r,y) -> (exists w,eval x g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then a else b),x)=(r,y)) \/(r=Some Error/\y=x).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x g)as[[[w]| |]|]eqn:G;try(right;injection E as<- <-;auto;fail);left;exists w;split;[reflexivity|destruct(negb _);exact E].
Qed.
Lemma cmp_eq {F}(x:state 64 F)c a b:eval x(Cmp c a b)=match eval x a,eval x b with|Some(Val(Word wa)),Some(Val(Word wb))=>Some(ValWord(if asm.word_cmp c wa wb then n2w 1 else n2w 0)) |_,_=>None end.
Proof. reflexivity. Qed.
Lemma YePu {F}(x y:state 64 F)r:evaluate(panLang.Skip,x)=(r,y) ->r=None/\y=x.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intro E;injection E as<- <-;auto. Qed.
Lemma YePv(k:N):1<=k ->k<dimword 64 ->((n2w k:word 64)-n2w 1)%w=n2w(k-1).
Proof.
intros H1 Hk;apply w2n_11;rewrite word_sub_w2n;[rewrite !w2n_n2w,!N.mod_small;lia|apply WORD_LS;rewrite !w2n_n2w,!N.mod_small;lia].
Qed.
Lemma YePw {F}:forall k(s t:state 64 F)r w0 pv,w2n w0=N.of_nat k ->FLOOKUP(locals s)(strlit "n")=Some(ValWord w0) ->FLOOKUP(locals s)(strlit "p")=Some(ValWord pv) ->evaluate(While dl_g dl_B,s)=(r,t) -> (forall v,r=Some(Return v) ->exists w,v=ValWord w/\1<=w2n w<=w2n w0) /\ (r=None ->forall j,j<w2n w0 ->memory s(pv+n2w(8*j))%w=panSem.Word(n2w 0)).
Proof.
induction k as[|k IH];intros s t r w0 pv Wk Ln Lp E; (destruct(while_step _ _ _ _ _ E)as[(w&G& -> & -> & ->)|[(w&G&Nz&C&r1&u1&B&Cases)|(Nn&Nr)]]; [split;[intros v D;discriminate D|intros _ j Lj;cbn[dl_g eval]in G;rewrite Ln in G;injection G as G;cbn[asm.word_cmp]in G;destruct(word_lo(n2w 0)w0)eqn:Lo;[vm_compute in G;discriminate G|];destruct(N.eq_dec(w2n w0)0)as[Z|Z];[lia|exfalso;assert(Q:word_lo(n2w 0)w0=true)by(apply(proj2(WORD_LO _ _));change(w2n(n2w 0:word 64))with 0;lia);rewrite Q in Lo;discriminate Lo]] | |split;[intros v D;exfalso;exact(Nr v D)|intros D;contradiction]]).
- exfalso;cbn[dl_g eval]in G;rewrite Ln in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Z:w0=n2w 0)by(apply w2n_11;rewrite Wk;reflexivity);subst w0.
destruct(word_lo(n2w 0)(n2w 0))eqn:Lo;[apply WORD_LO in Lo;lia|subst w;exact(Nz eq_refl)].
-   assert(Hk:N.of_nat(S k)<dimword 64)by(rewrite<-Wk;apply w2n_lt).
assert(W0:w0=n2w(N.of_nat(S k)))by(rewrite<-Wk,n2w_w2n;reflexivity).
set(x:=dec_clock s)in B.
assert(Lnx:FLOOKUP(locals x)(strlit "n")=Some(ValWord w0))by exact Ln.
assert(Lpx:FLOOKUP(locals x)(strlit "p")=Some(ValWord pv))by exact Lp.
assert(Ea:eval x YePs=Some(ValWord(pv+n2w(8*N.of_nat k))%w)).
{ cbn[YePs eval extra.OPT_MMAP];rewrite Lnx,Lpx;cbn.
rewrite W0,YePv by lia;rewrite !(proj1 WORD_ADD_0),word_mul_n2w;replace((N.of_nat(S k)-1)*8)with(8*N.of_nat k)by lia;reflexivity. }
destruct(eval x(panLang.Load One YePs))as[lv|]eqn:Ev.
2:{   unfold dl_B in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite ?fix_clock_evaluate in B.
destruct(evaluate(If _ _ _,x))as[rI uI]eqn:BI;destruct(YePt _ _ _ _ _ _ BI)as[(gw&Gw&_)|(-> & ->)].
- rewrite cmp_eq,Ev in Gw;discriminate Gw.
- injection B as<- <-;destruct Cases as[([D|D] &_)|[(D&_)|(_&_&_& -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D]. }
destruct(YZJ x YePs _ lv Ea Ev)as(cv& -> &Mc).
assert(Gc:eval x(Cmp asm.NotEqual(panLang.Load One YePs)(Const(n2w 0)))=Some(ValWord(if negb(bool_decide(cv=n2w 0))then n2w 1 else n2w 0))).
{ rewrite cmp_eq,Ev;reflexivity. }
unfold dl_B in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite ?fix_clock_evaluate in B.
destruct(evaluate(If _ _ _,x))as[rI uI]eqn:BI;destruct(YePt _ _ _ _ _ _ BI)as[(gw&Gw&BI')|(-> & ->)].
2:{ injection B as<- <-;destruct Cases as[([D|D] &_)|[(D&_)|(_&_&_& -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D]. }
rewrite Gc in Gw;injection Gw as<-.
destruct(bool_decide(cv=n2w 0))eqn:Zc;cbn[negb]in BI'.
+apply bool_decide_spec in Zc;subst cv.
assert(Ng:negb(bool_decide((n2w 0:word 64)=n2w 0))=false)by(rewrite bool_decide_eq_true_2 by reflexivity;reflexivity).
rewrite Ng in BI';destruct(YePu _ _ _ BI')as(-> & ->).
assert(Es:eval x(Op asm.Sub[Var Local(strlit "n");Const(n2w 1)])=Some(ValWord(w0-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lnx;reflexivity).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite Es in B.
destruct(is_valid_value _ _ _ _);[injection B as<- <-|injection B as<- <-;destruct Cases as[([D|D] &_)|[(D&_)|(_&_&_& -> & ->)]];try discriminate D;split;[intros v D;discriminate D|intros D;discriminate D]].
destruct Cases as[(_&Ew)|[(D&_)|(D&_)]];[|discriminate D|contradiction(D eq_refl)].
set(x':=set_var _ _ x)in Ew.
assert(Wk':w2n(w0-n2w 1)%w=N.of_nat k)by(rewrite W0,YePv,w2n_n2w,N.mod_small by lia;lia).
assert(Lnx':FLOOKUP(locals x')(strlit "n")=Some(ValWord(w0-n2w 1)%w)).
{ unfold x';rewrite YoO;reflexivity. }
assert(Lpx':FLOOKUP(locals x')(strlit "p")=Some(ValWord pv))by(unfold x';rewrite Yt0 by discriminate;exact Lpx).
destruct(IH x' t r _ pv Wk' Lnx' Lpx' Ew)as(Ir&In).
split.
*intros v D;destruct(Ir v D)as(wr& -> &Bw);exists wr;split;[reflexivity|lia].
*intros D j Lj;destruct(N.eq_dec j(N.of_nat k))as[->|Nj];[exact Mc|].
change(memory s)with(memory x');apply In;[exact D|lia].
+assert(Ng:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(rewrite bool_decide_eq_false_2;[reflexivity|intro Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q]).
cbn in BI';rewrite ?Ng in BI';destruct(return_var _ _ _ _ _ Lnx BI')as[->| ->].
*injection B as<- <-;destruct Cases as[([D|D] &_)|[(D&_)|(_&_&_& -> & ->)]];try discriminate D.
split;[intros v D;injection D as<-;exists w0;split;[reflexivity|lia]|intros D;discriminate D].
*injection B as<- <-;destruct Cases as[([D|D] &_)|[(D&_)|(_&_&_& -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D].
Qed.
Lemma YePx {F}(x y:state 64 F)c r:evaluate(panLang.Return(Const c),x)=(r,y) ->r=Some(Return(ValWord c)) \/r=Some Error.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);injection E as<- _;auto.
Qed.
  Theorem YePy {F}(s t:state 64 F)n0 pv v:FLOOKUP(locals s)(strlit "n")=Some(ValWord n0) ->FLOOKUP(locals s)(strlit "p")=Some(ValWord pv) ->evaluate(Yh guestFn_digits_len,s)=(Some(Return v),t) ->exists w,v=ValWord w/\w2n w<=w2n n0/\(w2n w=0 ->forall j,j<w2n n0 ->memory s(pv+n2w(8*j))%w=panSem.Word(n2w 0)).
Proof.
intros Ln Lp E;rewrite dl_shape in E.
assert(Wk:w2n n0=N.of_nat(N.to_nat(w2n n0)))by lia.
destruct(YMQ _ _ _ _ _ E)as[El|(m&El&Er)].
- destruct(YePw _ s t _ n0 pv Wk Ln Lp El)as(R&_).
destruct(R v eq_refl)as(w& -> &Bw);exists w;split;[reflexivity|split;[lia|intro Z;lia]].
- destruct(YePw _ s m _ n0 pv Wk Ln Lp El)as(_&Z).
destruct(YePx _ _ _ _ Er)as[Q|Q];[injection Q as ->|discriminate Q].
exists(n2w 0);split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|intros _;exact(Z eq_refl)]].
Qed.
End QIf.
Module QEg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qq8 Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiY QdX PlacedSites HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP Qq8 QoA Qbb Qo0 CoreSites3 Qro Qj6 QuT Qgp.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qym QIe QxJ LinDom LinRel QGO QfB QIf.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition isWR f:=isW3 f||bool_decide(f=strlit "bn_divmnu").
Definition nm(f:string)(g:funname):bool:=bool_decide(g=strlit f).
Definition prelR(f:funname):list(nat*plin):=if nm "memzero" f then[(0%nat,(0%Z,[(1%nat,1%Z)]))]else if nm "memcpy" f then[(0%nat,(0%Z,[(2%nat,1%Z)]))]else if nm "buffer_read" f then[(4%nat,(0%Z,[(3%nat,1%Z)]))]else if nm "st_be64" f then[(0%nat,(8%Z,[]))]else if nm "st_be32" f then[(0%nat,(4%Z,[]))]else if nm "u256_to_be32" f then[(1%nat,(32%Z,[]))]else if nm "keccak256" f then[(2%nat,(32%Z,[]))]else if nm "divmnu" f then[(0%nat,(128%Z,[]));(1%nat,(64%Z,[]))]else if nm "sha256" f then[(2%nat,(32%Z,[]))]else if nm "ripemd160" f then[(2%nat,(20%Z,[]))]else if nm "bn_divmnu" f then[(0%nat,(0%Z,[(3%nat,8%Z)]));(1%nat,(0%Z,[(5%nat,8%Z)]));(6%nat,(8%Z,[(3%nat,8%Z)]));(7%nat,(0%Z,[(5%nat,8%Z)]))]else if nm "bn_mod" f then[(4%nat,(0%Z,[(3%nat,8%Z)]));(5%nat,(0%Z,[(1%nat,8%Z)]));(6%nat,(8%Z,[(1%nat,8%Z)]));(7%nat,(0%Z,[(3%nat,8%Z)]))]else if nm "bn_mul" f then[(4%nat,(0%Z,[(1%nat,8%Z);(3%nat,8%Z)]))]else if nm "bn_from_be" f then[(2%nat,(6%Z,[(1%nat,2%Z)]))]else if nm "bn_to_be" f then[(2%nat,(0%Z,[(3%nat,1%Z)]))]else if nm "modexp" f then[(6%nat,(0%Z,[(5%nat,1%Z)]))]else[].
Definition prrR(f:funname):list plin:=if nm "bn_divmnu" f then[(0%Z,[(5%nat,1%Z);(3%nat,(-1)%Z)]);(1%Z,[(5%nat,(-1)%Z)]);((-4096)%Z,[(3%nat,1%Z)])]else[].
Definition rrelR(f:funname):list(plin*Z):=if nm "digits_len" f then[((0%Z,[(1%nat,(-1)%Z)]),1%Z)]else if nm "max" f then[((0%Z,[(0%nat,1%Z)]),(-1)%Z);((0%Z,[(1%nat,1%Z)]),(-1)%Z)]else[].
Definition retsR(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=if nm "min" f then retsM f args ie else if nm "max" f then match args with[x;y]=>match lbi ie[]x,lbi ie[]y with Some(lx,hx),Some(ly,hy)=>Some(N.max lx ly,N.max hx hy) |_,_=>None end|_=>None end else if nm "digits_len" f then match args with[_;n]=>match lbi ie[]n with Some(_,hn)=>Some(0,hn) |None=>None end|_=>None end else None.
Definition ivR(f:funname):list(nat*(N*N)):=if nm "modexp" f then[(1%nat,(0,1024));(5%nat,(0,1024))]else if nm "bn_from_be" f then[(1%nat,(0,4096))]else if nm "bn_to_be" f then[(3%nat,(0,4096))]else if nm "bn_mul" f then[(1%nat,(0,4096));(3%nat,(0,4096))]else if nm "bn_mod" f then[(1%nat,(0,4096));(3%nat,(1,4096))]else[].
Fixpoint reachR(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::rest=>if memb f seen then reachR n seen rest else if isWR f then reachR n seen rest else reachR n(f::seen)(callees(bodyof f)++rest)end end.
Definition rS:=filter(fun f=>negb(isWR f))(reachR 5000[] [mR]).
Definition rT:=iter3 30 rS[].
Definition ralts(f:funname):list(list(nat*N)*list(nat*(N*N))):=[(tlook rT f,ivR f)].
Example b7_ok:chkR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR[] [] ([],[]) [] [] (bodyof mR)=true/\ forallb(fcheckR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR)rS=true/\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque[rS rT ralts].
Example prelR_divmnu:prelR(strlit "bn_divmnu")=[(0%nat,(0%Z,[(3%nat,8%Z)]));(1%nat,(0%Z,[(5%nat,8%Z)]));(6%nat,(8%Z,[(3%nat,8%Z)]));(7%nat,(0%Z,[(5%nat,8%Z)]))].
Proof. vm_compute;reflexivity. Qed.
Example prrR_divmnu:prrR(strlit "bn_divmnu")=[(0%Z,[(5%nat,1%Z);(3%nat,(-1)%Z)]);(1%Z,[(5%nat,(-1)%Z)]);((-4096)%Z,[(3%nat,1%Z)])].
Proof. vm_compute;reflexivity. Qed.
Lemma YePz(v:panSem.v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. intro Q;destruct v as[wl|xs|nm xs];[destruct wl as[w];exists w;reflexivity|cbn in Q;discriminate Q|cbn in Q;discriminate Q]. Qed.
Lemma YeQ0 {F}(s:state 64 F):Y2a[]s.
Proof. intros L[]. Qed.
Example max_decl:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)], (Seq(If(Cmp asm.Lower(Var Local(strlit "b"))(Var Local(strlit "a")))(panLang.Return(Var Local(strlit "a")))panLang.Skip)(panLang.Return(Var Local(strlit "b"))),One)).
Proof. vm_compute;reflexivity. Qed.
Example dl_decl:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)).
Proof. vm_compute;reflexivity. Qed.
  Lemma entry2 {F}(s:state 64 F)f x y b0 args vs body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(x,One);(y,One)],(b0,One)) ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->exists wa wb,vs=[ValWord wa;ValWord wb] /\body=b0/\ls=(FEMPTY|++list.ZIP([x;y],[ValWord wa;ValWord wb])).
Proof.
intros C D Av(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C,D in L.
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Rel);apply bool_decide_spec in Rel.
pose proof(YQM _ _ Rel)as RL;destruct vs as[|va[|vb[|vc r]]];cbn in RL;try discriminate RL.
pose proof(YdhE _ _ 0 _ _ Rel eq_refl eq_refl)as Sa;pose proof(YdhE _ _ 1 _ _ Rel eq_refl eq_refl)as Sb;cbn in Sa,Sb.
destruct(YePz va(eq_sym Sa))as(wa& ->);destruct(YePz vb(eq_sym Sb))as(wb& ->).
exists wa,wb;split;[reflexivity|split;reflexivity].
Qed.
Lemma max_spec {F}(s:state 64 F)args vs body ls rt val u:code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s(strlit "max")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists wa wb w,vs=[ValWord wa;ValWord wb] /\val=ValWord w/\w2n wa<=w2n w/\w2n wb<=w2n w/\(w=wa \/w=wb).
Proof.
intros C Av En Ev;destruct(entry2 s _ _ _ _ args vs body ls rt C max_decl Av En)as(wa&wb& -> & -> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(La:FLOOKUP(locals en)(strlit "a")=Some(ValWord wa))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lb:FLOOKUP(locals en)(strlit "b")=Some(ValWord wb))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev;rewrite ?fix_clock_evaluate in Ev.
destruct(evaluate(If(Cmp asm.Lower(Var Local(strlit "b"))(Var Local(strlit "a")))(panLang.Return(Var Local(strlit "a")))panLang.Skip,en))as[[r|]m]eqn:Ei.
- injection Ev as ->_.
rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wb wa)eqn:Lo;cbn in Ei.
+destruct(Ymd en m(Var Local(strlit "a"))wa val La Ei)as(-> &_).
apply WORD_LO in Lo;exists wa,wb,wa;repeat split;[lia|lia|left;reflexivity].
+rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;discriminate Ei.
- rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wb wa)eqn:Lo;cbn in Ei.
+exfalso;rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La in Ei;destruct(_<=?_)in Ei;discriminate Ei.
+rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;injection Ei as<-.
destruct(Ymd en u(Var Local(strlit "b"))wb val Lb Ev)as(-> &_).
assert(N:w2n wa<=w2n wb)by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wb wa)Q)in Lo;discriminate Lo).
exists wa,wb,wb;repeat split;[lia|lia|right;reflexivity].
Qed.
Lemma YeQ1 {F}(s:state 64 F)args vs body ls rt val u:code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s(strlit "digits_len")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists wp wn w,vs=[ValWord wp;ValWord wn] /\val=ValWord w/\w2n w<=w2n wn.
Proof.
intros C Av En Ev;destruct(entry2 s _ _ _ _ args vs body ls rt C dl_decl Av En)as(wp&wn& -> & -> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(Lp:FLOOKUP(locals en)(strlit "p")=Some(ValWord wp))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals en)(strlit "n")=Some(ValWord wn))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YePy en u wn wp val Ln Lp Ev)as(w& -> &B&_).
exists wp,wn,w;auto.
Qed.
Lemma retsR_sound {F}(s:state 64 F)f args body ls rt val u ie lo hi:code s=Yi ->iok ie s ->retsR f args ie=Some(lo,hi) ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Proof.
intros C Ii R En Ev;unfold retsR in R.
destruct(nm "min" f)eqn:Fm;[exact(YePr s f args body ls rt val u ie lo hi C Ii R En Ev)|].
pose proof En as(vs&Av&_).
destruct(nm "max" f)eqn:Fx.
- apply bool_decide_spec in Fx;subst f;destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(lbi ie[]x)as[[lx hx]|]eqn:Bx;[|discriminate R];destruct(lbi ie[]y)as[[ly hy]|]eqn:By;[|discriminate R];injection R as<- <-.
destruct(max_spec s _ vs body ls rt val u C Av En Ev)as(wa&wb&w& -> & -> &Ba&Bb&Ew).
cbn in Av;destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Av];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Av];injection Av as -> ->.
destruct(YePU ie[]s x lx hx _ Ii(YeQ0 s)Bx Ex)as(xa&Qx&Bxa);injection Qx as<-.
destruct(YePU ie[]s y ly hy _ Ii(YeQ0 s)By Ey)as(xb&Qy&Byb);injection Qy as<-.
exists w;split;[reflexivity|];destruct Ew as[->| ->];lia.
- destruct(nm "digits_len" f)eqn:Fd;[|discriminate R].
apply bool_decide_spec in Fd;subst f;destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(lbi ie[]y)as[[ly hy]|]eqn:By;[|discriminate R];injection R as<- <-.
destruct(YeQ1 s _ vs body ls rt val u C Av En Ev)as(wp&wn&w& -> & -> &Bw).
cbn in Av;destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Av];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Av];injection Av as -> ->.
destruct(YePU ie[]s y ly hy _ Ii(YeQ0 s)By Ey)as(xb&Qy&Byb);injection Qy as<-.
exists w;split;[reflexivity|lia].
Qed.
Lemma rrelR_sound {F}(s:state 64 F)f args vs body ls rt val u:code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrelR f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Proof.
intros C Av En Ev pb I;unfold rrelR in I.
destruct(nm "digits_len" f)eqn:Fd.
- apply bool_decide_spec in Fd;subst f.
destruct(YeQ1 s args vs body ls rt val u C Av En Ev)as(wp&wn&w& -> & -> &B).
destruct I as[<-|[]];exists w;eexists;split;[reflexivity|split;[reflexivity|cbn[fst snd];lia]].
- destruct(nm "max" f)eqn:Fx;[|destruct I].
apply bool_decide_spec in Fx;subst f.
destruct(max_spec s args vs body ls rt val u C Av En Ev)as(wa&wb&w& -> & -> &Ba&Bb&_).
destruct I as[<-|[<-|[]]];exists w;eexists;(split;[reflexivity|split;[reflexivity|cbn[fst snd];lia]]).
Qed.
Section Closed7.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma YeQ2 f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 b7_ok))as A;rewrite forallb_forall in A;exact(A f(Ysh f _ M)). Qed.
Lemma b7_HG q(u:state 64 F):reached(bodyof mR)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof mR)start C(proj2(proj2 b7_ok))Start q u). Qed.
Lemma okH7:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok7:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem YeQ3 b0 e0 de dv(s:state 64 F)dst:act isWR(bodyof mR)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
exact(actR_byte isWR ralts _ statT retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 b7_ok)b7_HG okH7(okR_nil H start)sok7 YeQ2(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 de dv s dst).
Qed.
Theorem YeQ4 b0 e0 q(s:state 64 F)f args vs:act isWR(bodyof mR)start b0 e0 q s ->YN q f args ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prelR f) ->YUl H jp vs) /\(forall P,In P(prrR f) ->YePO P vs).
Proof.
exact(actR_wcall isWR ralts _ statT retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 b7_ok)b7_HG okH7(okR_nil H start)sok7 YeQ2(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Lemma YeQ5 vs:pvt vs[]=Some 0%Z.
Proof. reflexivity. Qed.
Lemma YeQ6 vs i a r w:nth_error vs i=Some(ValWord w) ->pvt vs((i,a)::r)=option_map(fun t=>a*Z.of_N(w2n w)+t)%Z(pvt vs r).
Proof. intro N;cbn[pvt];rewrite N;destruct(pvt vs r);reflexivity. Qed.
Lemma zm1 x:match x with Z0=>Z0|Z.pos y=>Z.pos y|Z.neg y=>Z.neg y end=x.
Proof. destruct x;reflexivity. Qed.
Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite YeQ6 in Q by reflexivity);rewrite YeQ5 in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z|None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in*.
  Theorem YeQ7 b0 e0 q(s:state 64 F)args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->YN q(strlit "bn_divmnu")args ->extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->exists m n,vm=ValWord m/\vn=ValWord n/\w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,vq=ValWord p ->w2n p+8*w2n m<=H) /\(forall p,vr=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,vun=ValWord p ->w2n p+8*w2n m+8<=H) /\(forall p,vvn=ValWord p ->w2n p+8*w2n n<=H).
Proof.
intros A Here Av;destruct(YeQ4 b0 e0 q s _ args _ A Here Av)as(Pr&Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv&Pv&B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1&Pv1&B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2&Pv2&B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3&Pw&Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3&Pw&Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3&Pw&Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3&Pw&Bp);pvs Pw;lia.
Qed.
End Closed7.
End QEg.
Module QSm.
Import Base Classical.
Import words.
Import list.
Import panLang.
Import panSem.
Import Qj6 QqR SiteTracker Qpx QcT.
Open Scope N_scope.
  Fixpoint ev_stores_fit(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_fit se a&&ev_stores_fit se b|While _ b=>ev_stores_fit se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_fit((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_fit(srem key se)b|Store dst value=>match YjY dst with|None=>true|Some offset=>match vsize se value with|Some count=>w2n offset+8*count<=?280|None=>false end end|_=>true end.
Local Lemma YeQ8 {F} p(s:state 64 F)q u se:ev_stores_fit se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_fit se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_fit]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFB _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGa(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGa(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Ydh2 se s _ key Shape);intros x Apart.
rewrite Yg7 by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFB se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma YeQ9 {F} root(start s:state 64 F)se p:ev_stores_fit se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_fit se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YeQ8 a u b t se' Ok Exact Edge).
Qed.
Theorem YeQA {F} root(start s:state 64 F)se dst value offset v:ev_stores_fit se root=true ->sok se start ->lreach root start(Store dst value)s ->YjY dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=280.
Proof.
intros Check Shape At Offset Value.
destruct(YeQ9 root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_fit]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydgv se' s value v count Exact Value Size).
apply N.leb_le;exact Test.
Qed.
End QSm.
Module Qyn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbz Qco QuV QaU QJ Qaq SiteTracker QT.
Open Scope N_scope.
Local Opaque evaluate.
  Definition resumable(r:option(result 64)):Prop:=match r with None|Some panSem.Break|Some panSem.Continue=>True|_=>Yah r end.
Definition YeQB(p:prog 64):bool:=match p with|Call(Some(_,Some(tag,_)))_ _=>bool_decide(tag=strlit "EvmErr") |_=>true end.
Definition local_store_frame {F}(a:word 64)(p:prog 64)(s:state 64 F):Prop:=match p with|Store e v=>forall dst value,eval s e=Some(ValWord dst) ->eval s v=Some value ->misses_words a dst(flatten value) |StoreByte e _=>forall dst,eval s e=Some(ValWord dst) ->a<>byte_align dst|_=>True end.
Local Lemma word_store_cell {F}(s t:state 64 F)e v r a:local_store_frame a(Store e v)s ->evaluate(Store e v,s)=(r,t) ->memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as<- <-;reflexivity].
destruct(eval s v)as[value|]eqn:Val;[|injection Run as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Store;injection Run as<- <-;[|reflexivity].
exact(YDs _ _ _ _ _ _(Frame dst value Dst Val)Store).
Qed.
Local Lemma byte_store_cell {F}(s t:state 64 F)e v r a:local_store_frame a(StoreByte e v)s ->evaluate(StoreByte e v,s)=(r,t) ->memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as<- <-;reflexivity].
destruct(eval s v)as[[[w]| | ]|];try solve[injection Run as<- <-;reflexivity].
pose proof(Frame dst Dst)as Apart.
unfold mem_store_byte in Run;destruct(memory s _)as[old];destruct(classical_dec _)in Run;injection Run as<- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition YeQC {F} a p(s:state 64 F):Prop:=forall r t,evaluate(p,s)=(r,t) ->resumable r ->memory t a=memory s a.
Definition Yo8 {F} a(s:state 64 F)body ls:Prop:=forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->memory t a=memory s a.
Theorem YeQD {F} a p(s:state 64 F):Yqk p=true ->YeQB p=true ->local_store_frame a p s -> (forall q u,lchild p s q u ->YeQC a q u) -> (forall f args body ls rt,YN p f args ->QJ.entry_call s f args body ls rt ->Yo8 a s body ls) ->YeQC a p s.
Proof.
intros Checked Handler Stores Lexical Invoke r t E Flow.
destruct p;try solve[exact(f_equal(fun m=>m a)(Yae8 _ _ _ _ _ _ E))|exact(f_equal(fun m=>m a)(Yaws _ _ _ _ _ _ _ E))|exact(word_store_cell s t _ _ _ a Stores E)|exact(byte_store_cell s t _ _ _ a Stores E)|discriminate Checked].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Checked;apply bool_decide_spec in Checked;subst;exact(f_equal(fun m=>m a)(Yae9 _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];injection E as<- <-;destruct v;reflexivity].
- destruct(eval s e)as[val|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as<- <-.
exact(Lexical _ _(l_dec _ _ _ _ _ _ V S)_ _ Run Flow).
- destruct(evaluate(p1,s))as[[o|]u]eqn:Left.
+injection E as<- <-;exact(Lexical _ _(l_seql _ _ _)_ _ Left Flow).
+rewrite(Lexical _ _(l_seqr _ _ _ _ Left)_ _ E Flow).
exact(Lexical _ _(l_seql _ _ _)_ _ Left Logic.I).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(Lexical _ _(l_branch _ _ _ _ _ G))as Branch.
destruct(negb _);exact(Branch _ _ E Flow).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[o u]eqn:Run.
pose proof(Lexical _ _(l_wbody _ _ _ _ G Nz C)_ _ Run)as Body.
destruct o as[[]|];try solve[injection E as<- <-;exact(Body Flow)|injection E as<- <-;exact(Body Logic.I)].
all:rewrite(Lexical _ _(l_wnext _ _ _ _ _ _ G Nz C Run ltac:(auto))_ _ E Flow);exact(Body Logic.I).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as<- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];try solve[injection E as<- <-;contradiction].
+destruct(negb _)in E;[injection E as<- <-;contradiction|].
destruct o as[[[[kind key]|]caught]|];try solve[injection E as<- <-;exact(Body Logic.I)].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-; [destruct kind;exact(Body Logic.I)|contradiction].
+destruct o as[[dst[[label[key handler]]|]]|];try solve[injection E as<- <-;exact(Body Flow)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(Body Flow)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:OK in E;[|injection E as<- <-;contradiction].
cbn[YeQB]in Handler;apply bool_decide_spec in Handler.
apply andb_true_iff in OK as[T V];apply bool_decide_spec in T.
exact(eq_trans(Lexical _ _(l_handler _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh T V)_ _ E Flow) (Body Handler)).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as<- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Body Flow)].
destruct(_&&_)%bool eqn:OK in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in OK as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(eq_trans(Lexical _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)_ _ Tail Flow)(Body Logic.I)).
Qed.
End Qyn.
Module QJg.
Import Base Classical.
Import words.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qyn Qj6 Qbz Qrl Qch Qo0 QN QT Qav SiteTracker QJ Qaf Qaq.
Open Scope N_scope.
Local Opaque evaluate.
Section ActivationFrame.
Context {F:Type}(summary:funname->bool)(root:prog 64)(start:state 64 F)(a:word 64).
Hypothesis code_fixed:code start=Yi.
Hypothesis checked:Yqk root=true.
Hypothesis handlers:forall p s,reached root start p s ->YeQB p=true.
Hypothesis stores:forall b en p s,act summary root start b en p s ->local_store_frame a p s.
Hypothesis calls:forall b en p s f args body ls rt,act summary root start b en p s ->YN p f args ->summary f=true ->QJ.entry_call s f args body ls rt ->Yo8 a s body ls.
Local Lemma YeQE(x:prog 64*state 64 F):forall b en,act summary root start b en(fst x)(snd x) ->YeQC a(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros b en At.
pose proof(YkE summary _ _ _ _ _ _ At)as Visit.
refine(YeQD a p s(Y37 _ _ _ _ code_fixed checked Visit) (handlers p s Visit)(stores b en p s At)_ _).
- intros q t Step.
exact(IH(q,t)(YN0 _ _ _ _(Yur _ _ _ _ Step))b en(act_step summary _ _ _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
destruct(summary f)eqn:Kind;[exact(calls b en p s f args body ls rt At Here Kind Entry)|].
set(entry:=set_locals ls(dec_clock s)).
assert(Callee:act summary root start body entry body entry).
{ exact(act1 summary root start b en p s f args body ls rt body entry At Here Kind Entry(lr0 _ _)). }
pose proof(call_child p s f args body ls rt Here Entry)as Step.
pose proof(IH(body,entry)(YN0 _ _ _ _ Step)body entry Callee)as Post.
intros r t Run Flow;apply(Post r t Run).
destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Theorem YeQF:YeQC a root start.
Proof. exact(YeQE(root,start)root start(act0 _ _ _ _ _(lr0 _ _))). Qed.
End ActivationFrame.
  Local Fixpoint precompile_closure(fuel:nat)(seen pending:list funname):list funname:=match fuel,pending with|S rest,f::tail=>if memb f seen then precompile_closure rest seen tail else precompile_closure rest(f::seen) (callees(Qch.bodyof f)++tail) |_,_=>seen end.
Definition Y1W:=let names:=precompile_closure 5000[]YeOD in fun f=>memb f names.
Local Definition YeQG p:=negb(YeQB p).
Local Example precompile_sites_checked:forallb(YaG YeQG Y1W)(functions guestAst)=true/\ forallb Y1W YeOD=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Strategy opaque[Y1W].
Local Opaque Yi.
Lemma YeQH f:YpI f=true ->Y1W f=true.
Proof.
intro Name;unfold YpI in Name;apply existsb_exists in Name as(g&In&Same).
apply bool_decide_spec in Same;subst g.
exact(proj1(forallb_forall _ _)(proj2 precompile_sites_checked)f In).
Qed.
Theorem YeQI {F}(s:state 64 F)f args body ls rt:code s=Yi ->YpI f=true ->QJ.entry_call s f args body ls rt ->forall p u g actual,reached body(set_locals ls(dec_clock s))p u ->YN p g actual ->Y1W g=true.
Proof.
intros Code Name Entry p u g actual Visit Here.
pose proof(proj1 precompile_sites_checked)as Closed.
pose proof(YeQH f Name)as Allowed.
assert(Ce:code(set_locals ls(dec_clock s))=Yi)by exact Code.
assert(Safe:excludes_site YeQG Y1W p=true).
{ clear Here;induction Visit.
- exact(YeL _ _ Closed _ _ _ _ _ _ Code Entry Allowed).
- exact(YBS _ _ Closed _ _ _ _(YJ _ _ Ce _ _ Visit)H IHVisit). }
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
all:cbn[excludes_site]in Safe;apply andb_true_iff in Safe as[_ Safe].
- destruct o as[[dst[[tag[key handler]]|]]|];try exact Safe;apply andb_true_iff in Safe;tauto.
- apply andb_true_iff in Safe;tauto.
Qed.
Theorem YeQJ {F}(s:state 64 F)f args body ls rt:code s=Yi ->YpI f=true ->QJ.entry_call s f args body ls rt ->forall p u,reached body(set_locals ls(dec_clock s))p u ->YeQB p=true.
Proof.
intros Code Name Entry p u Visit.
destruct precompile_sites_checked as(Closed&Known).
assert(Allowed:Y1W f=true).
{ unfold YpI in Name;apply existsb_exists in Name as(g&In&Same).
apply bool_decide_spec in Same;subst g;exact(proj1(forallb_forall _ _)Known f In). }
pose proof(YeL _ _ Closed _ _ _ _ _ _ Code Entry Allowed)as Checked.
apply Bool.negb_false_iff.
exact(YaS _ _ Closed body(set_locals ls(dec_clock s))p u Code Checked Visit).
Qed.
End QJg.
Module QEL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QSm QJg Qrl Qcl Qag Qao Qpx QdX QJ Qaf QN QT Qj6 Qyv SiteTracker Qco Qro Qq7 Qyn Qbz Qaq.
Open Scope N_scope.
Local Example precompile_field_table:forallb(fun item=>negb(Y1W(fst item)) ||ev_stores_fit(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example precompile_active_table:forallb Ynd YeOD=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y1W].
Local Lemma YeQK {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y1W f=true ->QJ.entry_call s f args body ls rt ->ev_stores_fit(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_field_table _(Qro.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Theorem YDx {F}(caller:state 64 F)f args body ls rt ev:code caller=Yi ->YpI f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->forall p u,reached body(set_locals ls(dec_clock caller))p u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Name Entry Active p u Visit.
assert(Allowed:Ynd f=true).
{ unfold YpI in Name;apply existsb_exists in Name as(g&In&Same).
apply bool_decide_spec in Same;subst g;exact(proj1(forallb_forall _ _)precompile_active_table f In). }
pose proof(proj1 active_writer_table)as Closed.
pose proof(YBk _ _ Closed _ _ _ _ _ _ Code Entry Allowed)as Keep.
pose proof(proj2(Yaj _ _ Closed body(set_locals ls(dec_clock caller))p u Code Keep Visit))as Same.
rewrite Same;exact Active.
Qed.
Theorem YeQL {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->YpI f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(w2n a<w2n ev \/w2n ev+280<=w2n a) ->YjY e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YDx caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd8s u e offset ev dst Offset At Address).
apply(YcLy ev a(w2n offset)(flatten v)Record);[|exact Outside].
rewrite<-LENGTH_length.
destruct(YOX body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YeQA body(set_locals ls(dec_clock caller))u(params f)e value offset v(YeQK caller f args body ls rt Code(YeQH f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YJ body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeQI caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(YeQA b(set_locals als(dec_clock s))u(params g)e value offset v(YeQK s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value).
Qed.
Theorem YeQM {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->YpI f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a -> (w2n a<w2n ev \/w2n ev+280<=w2n a) ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->YjY dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Yo8 a s pc ls0) ->Yo8 a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeQF summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeQJ caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(YjY e)as[offset|]eqn:Place.
*exact(YeQL caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(YkE _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YZN.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QEL.
Module Qayf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaa QqR QcT QJg Qrl Qao Qpx QJ Qaf QN QT Qj6 Qyv SiteTracker Qco Qro Qq7.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_handles(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles se a&&ev_stores_avoid_handles se b|While _ b=>ev_stores_avoid_handles se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles(srem key se)b|Store dst value=>match YjY dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((24<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma YeQN {F} p(s:state 64 F)q u se:ev_stores_avoid_handles se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFB _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGa(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGa(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Ydh2 se s _ key Shape);intros x Apart.
rewrite Yg7 by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFB se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma YeQO {F} root(start s:state 64 F)se p:ev_stores_avoid_handles se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YeQN a u b t se' Ok Exact Edge).
Qed.
Theorem YeQP {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles se root=true ->sok se start ->lreach root start(Store dst value)s ->YjY dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YeQO root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydgv se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table:forallb(fun item=>negb(Y1W(fst item)) ||ev_stores_avoid_handles(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y1W].
Local Lemma YeQQ {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y1W f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table _(Qro.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QEL Q8o.
Theorem YeQR {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->YpI f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->((off=168 \/off=176) \/off=8 \/off=16 \/off=232) ->YjY e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YDx caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd8s u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YOX body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YeQP body(set_locals ls(dec_clock caller))u(params f)e value offset v(YeQQ caller f args body ls rt Code(YeQH f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YJ body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeQI caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(YeQP b(set_locals als(dec_clock s))u(params g)e value offset v(YeQQ s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdHV;rewrite !Yo by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End Qayf.
Module QFL.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN Qco Qbz Qak QT Qjo Q1y QaU.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeQS f:bool:=List.existsb(fun n=>bool_decide(f=strlit n)) ["alloc";"heap_mark";"heap_release";"trap_with"].
Local Definition YeQT(p:prog 64):bool:=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Local Example heap_helper_store_check:forallb(YaG YeQT YeQS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YeQU {F}(s:state 64 F)f args body ls rt:code s=Yi ->YeQS f=true ->QJ.entry_call s f args body ls rt ->forall a,Yfs body(set_locals ls(dec_clock s))a.
Proof.
intros Code Helper Entry a.
pose proof(YeL _ _ heap_helper_store_check _ _ _ _ _ _ Code Entry Helper)as Safe.
split.
- intros e value u dst v Visit _ _.
pose proof(YaS _ _ heap_helper_store_check body(set_locals ls(dec_clock s))_ _ Code Safe Visit)as NotStore.
discriminate NotStore.
- intros e value u dst Visit _.
pose proof(YaS _ _ heap_helper_store_check body(set_locals ls(dec_clock s))_ _ Code Safe Visit)as NotByte.
discriminate NotByte.
Qed.
Theorem YeQV {F}(s t:state 64 F)f args body ls rt r:code s=Yi ->YeQS f=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->forall a,memory t a=memory s a.
Proof.
intros Code Helper Entry Run a.
exact(YhB body(set_locals ls(dec_clock s))a Code(YeQU s f args body ls rt Code Helper Entry a) (body,set_locals ls(dec_clock s))(reached_root _ _) (checked_callee _ _ _ _ _ _ Code Entry)r t Run).
Qed.
Theorem YeQW {F}(s t:state 64 F)args body ls rt r ev:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call s(strlit "charge_gas")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory t a=memory s a.
Proof.
intros Code Active(vs&Args&Lookup&Tick)Run Flow a Gas Used.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One))).
{ vm_compute;reflexivity. }
pose proof(Yak _ _ _ _ _ _ _ _ _ Code Decl Lookup)as ->.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
- exact(proj2(YIX(set_locals ls(dec_clock s))t ev ret Active Run)a Gas Used).
- exact(f_equal(fun x=>fst x a) (YbND(set_locals ls(dec_clock s))t tag payload Code Run)).
Qed.
End QFL.
Module Qayg.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qgp QAw Qj6 QJ Qav QN QT Qo0 SiteEm Qco Qpx Qch.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeQX:=map strlit["st_be32";"st_be64";"u256_to_be32"].
Local Definition YeQY:=strlit "bswap64"::YeQX.
Local Definition YeQZ f:=memb f YeQY.
Local Definition YeQa f:list(nat*N):=if bool_decide(f=strlit "st_be32")then[(0%nat,4)]else if bool_decide(f=strlit "st_be64")then[(0%nat,8)]else if bool_decide(f=strlit "u256_to_be32")then[(1%nat,32)]else[].
Local Definition YeQb(_:funname):bool:=false.
Local Definition YeQc(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Local Definition YeQd(p:prog 64):bool:=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") |Store dst _=>match YjY dst with Some _=>true|None=>false end|_=>false end.
Local Example scalar_check:forallb(fcheck YeQb YeQc YeQa YeQZ[])YeQY=true/\ forallb(YaG YeQd YeQZ)(functions guestAst)=true/\ forallb(fun f=>excludes_site YeQd YeQZ(Qgp.bodyof f))YeQY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Lemma YeQe f args rs:In f YeQX ->wreq1 f args=Some rs ->forall j size e,In(j,size)(YeQa f) ->nth_error args j=Some e ->In(e,size)rs.
Proof.
cbn[YeQX map In];intros[<-|[<-|[<-|[]]]]Need j size e Item Operand.
all:destruct args as[|a[|b[|extra more]]];try discriminate Need.
- change(Some[(a,4)]=Some rs)in Need;injection Need as<-.
change((0%nat,4)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as<-;left;reflexivity.
- change(Some[(a,8)]=Some rs)in Need;injection Need as<-.
change((0%nat,8)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as<-;left;reflexivity.
- change(Some[(b,32)]=Some rs)in Need;injection Need as<-.
change((1%nat,32)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as<-;left;reflexivity.
Qed.
Theorem YeQf {F}(s:state 64 F)f args body ls rt H rs:In f YeQX ->code s=Yi ->entry_call s f args body ls rt ->wreq1 f args=Some rs -> (forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->scratchStart<=H ->H<dimword 64 ->forall a,H<=w2n a ->Yfs body(set_locals ls(dec_clock s))a.
Proof.
intros Writer Code Enter Need Fits Scratch Word a Above.
set(en:=set_locals ls(dec_clock s)).
assert(CodeEn:code en=Yi)by exact Code.
assert(Member:In f YeQY)by(right;exact Writer).
destruct scalar_check as(Checked&Closure&Roots).
assert(Contracts:forall g,YeQZ g=true ->fcheck YeQb YeQc YeQa YeQZ[]g=true).
{ intros g Allowed;apply(proj1(forallb_forall _ _)Checked).
exact(Ysh _ _ Allowed). }
pose proof(proj1(forallb_forall _ _)Checked f Member)as Fn.
assert(Span:forall j k e addr,In(j,k)(YeQa f) ->nth_error args j=Some e ->eval s e=Some(ValWord addr) ->w2n addr+k<=H).
{ intros j k e addr Item Arg Read;exact(Fits e k addr(YeQe f args rs Writer Need j k e Item Arg)Read). }
destruct(Qj6.entry_ok YeQb YeQc YeQa YeQZ[]H s f args body ls rt Word Code Enter Fn Span)as(CheckedBody&Room&Shape).
pose proof(Qch.entry_body s f args body ls rt Code Enter)as ExactBody;subst body.
pose proof(proj1(forallb_forall _ _)Roots f Member)as Exclusion.
assert(NoSpecial:forall p u,reached(Qgp.bodyof f)en p u ->YeQd p=false).
{ intros p u At;exact(YaS _ _ Closure _ _ _ _ CodeEn Exclusion At). }
assert(NoAllocation:forall y sh arguments tail u,reached(Qgp.bodyof f)en(DecCall y sh(strlit "alloc")arguments tail)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh arguments tail u At.
pose proof(NoSpecial _ _ At)as Excluded.
cbn[YeQd]in Excluded;discriminate Excluded. }
assert(NoStatics:forall p u,reached(Qgp.bodyof f)en p u ->okG H[]u).
{ intros p u _ key k addr Item;contradiction. }
assert(Ordinary:forall p u,reached(Qgp.bodyof f)en p u ->exists b entry,act YeQb(Qgp.bodyof f)en b entry p u).
{ intros p u At.
destruct(reached_split YeQb _ _ _ _ At)as[Plain|(b&entry&q&x&g&actual&bd&ls0&sh&_&_&No&_)]; [exact Plain|discriminate No]. }
split.
- intros de dv u dst v At Address Value.
destruct(Ordinary _ _ At)as(b&entry&Active).
assert(Raw:YjY de=None).
{ pose proof(NoSpecial _ _ At)as Excluded;cbn[YeQd]in Excluded.
destruct(YjY de);[discriminate Excluded|reflexivity]. }
pose proof(YdhI YeQb YeQc YeQa YeQZ[]H(Qgp.bodyof f)en(params f)(env0 YeQa f)CodeEn Word Scratch NoAllocation CheckedBody NoStatics Room Shape Contracts b entry de dv u dst v Active Raw Address Value)as Bound.
apply YZN;lia.
- intros de dv u dst At Address.
destruct(Ordinary _ _ At)as(b&entry&Active).
pose proof(YdhJ YeQb YeQc YeQa YeQZ[]H(Qgp.bodyof f)en(params f)(env0 YeQa f)CodeEn Word Scratch NoAllocation CheckedBody NoStatics Room Shape Contracts b entry de dv u dst Active Address)as Bound.
intro Same;apply(f_equal w2n)in Same;unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same;lia.
Qed.
End Qayg.
Module QKl.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qyn QFL QAw Qayg Qp6 QdH QfH Qea Qao Qbz Qco Qo0 SiteEm QJ QN QT.
Open Scope N_scope.
Lemma YGs {F}(s:state 64 F)f args body ls rt a:code s=Yi ->QJ.entry_call s f args body ls rt ->Yfs body(set_locals ls(dec_clock s))a ->Yo8 a s body ls.
Proof.
intros Code Entry Writes r t Run _.
exact(YhB body(set_locals ls(dec_clock s))a Code Writes(body,set_locals ls(dec_clock s))(reached_root _ _) (checked_callee _ _ _ _ _ _ Code Entry)r t Run).
Qed.
Definition Yzt f:bool:=YeQS f||memb f YeQX||memb f(map strlit["memzero";"memcpy";"buffer_read";"charge_gas"]).
Local Example buffer_read_quiet:YeV(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YeQg {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->Yzt f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a -> (w2n a<w2n ev \/w2n ev+280<=w2n a) ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->Yo8 a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
unfold Yzt in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeQV s t f args body ls rt r Code Heap Entry Run a).
- apply(YGs s f args body ls rt a Code Entry).
exact(YeQf s f args body ls rt scratchStart rs(Ysh _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Ysh in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YGs s _ args body ls rt a Code Entry).
exact(Ydi6 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YGs s _ args body ls rt a Code Entry).
exact(Ydi7 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(Ydi9 s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeQW s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite YwE in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QKl.
